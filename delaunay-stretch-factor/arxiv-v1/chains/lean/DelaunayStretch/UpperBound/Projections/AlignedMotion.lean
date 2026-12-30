module

public import DelaunayStretch.UpperBound.Projections.JointMotion
public import DelaunayStretch.UpperBound.Projections.QueryAlignment

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts Real Side Ladder Filter
open scoped Topology

variable {n : ℕ} {A : DiskChain n} {c : Fin (n + 1)} {p : ℝ × ℝ}

namespace JointMotion

variable (m : JointMotion A c)

def alignedDisk (p : ℝ × ℝ) (i : Fin (n + 1)) : Disk :=
  QueryAlignment.disk (m.pos .source p) (m.pos .sink p) (m.shape i p).disk

def alignedPos (p : ℝ × ℝ) (v : Tag n) : Pt :=
  QueryAlignment.align (m.pos .source p) (m.pos .sink p) (m.pos v p)

def alignedDir (p : ℝ × ℝ) (j : Fin (n + 2)) : ℝ :=
  m.direction j p + QueryAlignment.angle (m.pos .source p) (m.pos .sink p)

def contact (p : ℝ × ℝ) : Fin (n + 2) → Pt :=
  Fin.cases (visit (m.alignedDisk p 0) (m.shape 0 p).a (m.alignedDir p 0))
    (fun i => visit (m.alignedDisk p i) (m.shape i p).b (m.alignedDir p i.succ))

theorem contact_zero (p : ℝ × ℝ) :
    m.contact p 0 = visit (m.alignedDisk p 0) (m.shape 0 p).a (m.alignedDir p 0) := rfl

theorem contact_succ (p : ℝ × ℝ) (i : Fin (n + 1)) :
    m.contact p i.succ = visit (m.alignedDisk p i) (m.shape i p).b (m.alignedDir p i.succ) :=
  Fin.cases_succ i

private theorem x_base : x (m.pos .source (base A c)) < x (m.pos .sink (base A c)) := by
  simpa only [pos_base] using A.x_lt

private theorem source_axis : y (m.pos .source (base A c)) = 0 := by
  rw [pos_base, ← A.start, A.axis]

private theorem sink_axis : y (m.pos .sink (base A c)) = 0 := by
  rw [pos_base, ← A.finish, A.axis]

theorem contact_base (j : Fin (n + 2)) :
    m.contact (base A c) j = A.contact j - A.pos .source := by
  cases j using Fin.cases with
  | zero =>
    rw [contact_zero, alignedDisk, alignedDir, QueryAlignment.visit_base m.source_axis m.sink_axis,
      shape_base, direction_base, pos_base]
    exact congrArg (· - A.pos .source) (m.outer.gates 0).entrance.visit_eq
  | succ i =>
    rw [contact_succ, alignedDisk, alignedDir, QueryAlignment.visit_base m.source_axis m.sink_axis,
      shape_base, direction_base, pos_base]
    exact congrArg (· - A.pos .source) (m.outer.gates i).exit.visit_eq

def Lift (p : ℝ × ℝ) (i : Fin (n + 1)) (j : Fin (n + 2)) (θ : ℝ) : Prop :=
  Gate (m.alignedDisk p i) θ (m.alignedDir p j) ∧ |m.alignedDir p j| < π / 2

theorem entrance_near (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) (i : Fin (n + 1)) :
    ContinuousAt (fun p => visit (m.alignedDisk p i) (m.shape i p).a (m.alignedDir p i.castSucc))
      (base A c) ∧ ∀ᶠ p in 𝓝 (base A c), m.Lift p i i.castSucc (m.shape i p).a := by
  have g := (h.self_of_nhds.disk i).1
  refine QueryAlignment.gate_near (D := fun p => (m.shape i p).disk)
    (m.smooth_pos .source).continuousAt (m.smooth_pos .sink).continuousAt m.x_base
    m.source_axis m.sink_axis (m.smooth_shape i).2.2.1.continuousAt
    (m.smooth_direction i.castSucc).continuousAt (fun s => (m.smooth_tips h i s).1.continuousAt)
    g.entrance ?_ (fun he => ((g.lt.trans_le g.exit.angle.2).ne he).elim)
  intro ha
  cases i using Fin.cases with
  | zero => exact h.mono fun _ hp => ⟨hp.point_gates.1, hp.point_gates.2.1 upper⟩
  | succ j =>
    have hi := (m.outer.gates j.succ).entrance
    rw [Fin.castSucc_succ] at hi
    rw [shape_base] at ha
    exact (hi.proper_angle.1.ne' ha).elim

theorem exit_near (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) (i : Fin (n + 1)) :
    ContinuousAt (fun p => visit (m.alignedDisk p i) (m.shape i p).b (m.alignedDir p i.succ))
      (base A c) ∧ ∀ᶠ p in 𝓝 (base A c), m.Lift p i i.succ (m.shape i p).b := by
  have g := (h.self_of_nhds.disk i).1
  refine QueryAlignment.gate_near (D := fun p => (m.shape i p).disk)
    (m.smooth_pos .source).continuousAt (m.smooth_pos .sink).continuousAt m.x_base
    m.source_axis m.sink_axis (m.smooth_shape i).2.2.2.continuousAt
    (m.smooth_direction i.succ).continuousAt (fun s => (m.smooth_tips h i s).2.continuousAt)
    g.exit (fun he => ((g.entrance.angle.1.trans_lt g.lt).ne' he).elim) ?_
  intro hb
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last]
    exact h.mono fun _ hp => ⟨hp.point_gates.2.2.1, hp.point_gates.2.2.2 upper⟩
  | cast j =>
    rw [shape_base] at hb
    exact ((m.outer.gates j.castSucc).exit.proper_angle.2.ne hb).elim

theorem continuousAt_contact (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) (j : Fin (n + 2)) :
    ContinuousAt (fun p => m.contact p j) (base A c) := by
  cases j using Fin.cases with
  | zero => exact (m.entrance_near h 0).1
  | succ i =>
    simp only [contact_succ]
    exact (m.exit_near h i).1

theorem centers_near :
    ∀ᶠ p in 𝓝 (base A c), StrictMono fun i => x (m.alignedDisk p i).center := by
  simp only [Fin.strictMono_iff_lt_succ]
  apply eventually_all.mpr
  intro j
  apply QueryAlignment.order_near (m.smooth_pos .source).continuousAt
    (m.smooth_pos .sink).continuousAt m.x_base (m.source_axis.trans m.sink_axis.symm)
    (m.smooth_shape j.castSucc).1.continuousAt (m.smooth_shape j.succ).1.continuousAt
  rw [shape_base, shape_base]
  exact A.centers j.castSucc_lt_succ

theorem contacts_near (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) :
    ∀ᶠ p in 𝓝 (base A c), StrictMono fun j => x (m.contact p j) := by
  have hc (j : Fin (n + 2)) : ContinuousAt (fun p => x (m.contact p j)) (base A c) :=
    (PiLp.continuous_apply _ _ _).continuousAt.comp (m.continuousAt_contact h j)
  simp only [Fin.strictMono_iff_lt_succ]
  apply eventually_all.mpr
  intro i
  apply (hc i.castSucc).eventually_lt (hc i.succ)
  rw [contact_base, contact_base]
  exact sub_lt_sub_right (A.contacts i.castSucc_lt_succ) _

structure Aligned (p : ℝ × ℝ) : Prop where
  valid : m.Valid p
  entrance : ∀ i, m.Lift p i i.castSucc (m.shape i p).a
  exit : ∀ i, m.Lift p i i.succ (m.shape i p).b
  centers : StrictMono fun i => x (m.alignedDisk p i).center
  contacts : StrictMono fun j => x (m.contact p j)

theorem aligned_near (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) :
    ∀ᶠ p in 𝓝 (base A c), m.Aligned p := by
  filter_upwards [h, eventually_all.mpr fun i => (m.entrance_near h i).2,
    eventually_all.mpr fun i => (m.exit_near h i).2, m.centers_near, m.contacts_near h]
    with p hp hi ho hc hv
  exact ⟨hp, hi, ho, hc, hv⟩

variable {m : JointMotion A c}

theorem Valid.aligned_tips (h : m.Valid p) (i : Fin (n + 1)) (s : Side) :
    let D := m.alignedDisk p i
    tip D (m.shape i p).a (m.alignedDir p i.castSucc) s = m.alignedPos p (tag i.castSucc s) ∧
    tip D (m.shape i p).b (m.alignedDir p i.succ) s = m.alignedPos p (tag i.succ s) := by
  simp only [alignedDisk, alignedDir, alignedPos, QueryAlignment.disk_tip,
    ((h.disk i).2 s).1, ((h.disk i).2 s).2, and_self]

namespace Aligned

variable (h : m.Aligned p)
include h

theorem ordered_rails (i : Fin (n + 1)) :
    let f := m.shape i p
    let D := m.alignedDisk p i
    let χ := m.alignedDir p i.castSucc
    let η := m.alignedDir p i.succ
    η - χ = fractions A c p.1 i.castSucc * sin f.a - fractions A c p.1 i.succ * sin f.b ∧
    |η - χ| ≤ f.b - f.a ∧
    ∀ s, let α := D.arcPos s (m.alignedPos p (tag i.castSucc s))
         let β := D.arcPos s (m.alignedPos p (tag i.succ s))
         α ≤ β ∧ D.radius * (β - α) = m.rail p i s := by
  have g := (h.valid.disk i).1
  have hi := MovingGate.of_gate (h.entrance i).1 (h.entrance i).2
  have ho := MovingGate.of_gate (h.exit i).1 (h.exit i).2
  obtain ⟨ht, hr⟩ := QueryAlignment.ordered_rails (U := m.pos .source p) (V := m.pos .sink p)
    g.entrance g.exit hi ho g.turn g.bound
  refine ⟨ht, ?_, fun s => ?_⟩
  · dsimp only [alignedDir]
    rw [add_sub_add_right_eq_sub]
    exact g.bound
  · simpa only [rail, gateRail, alignedDisk, alignedPos, QueryAlignment.disk_tip,
      ((h.valid.disk i).2 s).1, ((h.valid.disk i).2 s).2] using hr s

theorem on_circle (i : Fin (n + 1)) (s : Side) :
    m.alignedPos p (tag i.castSucc s) ∈ (m.alignedDisk p i).circle ∧
    m.alignedPos p (tag i.succ s) ∈ (m.alignedDisk p i).circle := by
  rw [← (h.valid.aligned_tips i s).1, ← (h.valid.aligned_tips i s).2]
  exact ⟨tip_mem_circle .., tip_mem_circle ..⟩

theorem internal (j : Fin n) :
    (0 < y (m.alignedPos p (.gate j upper)) ∧ y (m.alignedPos p (.gate j lower)) < 0) ∧
    m.contact p j.castSucc.succ ∈
      openSegment ℝ (m.alignedPos p (.gate j upper)) (m.alignedPos p (.gate j lower)) := by
  have hw : 0 < halfWidth (m.alignedDisk p j.castSucc) (m.shape j.castSucc p).b :=
    (half_pos (A.g_pos j)).trans_eq (h.valid.disk j.castSucc).1.outWidth.symm
  rcases (h.exit j.castSucc).1 with ⟨_, hs⟩ | ⟨ha, _, _⟩
  · have hc := ((hs.contact_iff _).mpr rfl).1
    have he (s : Side) := (h.valid.aligned_tips j.castSucc s).2
    simp only [Straddles, he, tag_gate] at hs hc
    rw [contact_succ]
    exact ⟨hs, hc⟩
  · rcases ha with ha | ha <;> simp [halfWidth, ha] at hw

theorem crossing (j : Fin n) :
    (m.alignedDisk p j.castSucc).circle ∩ (m.alignedDisk p j.succ).circle =
      {m.alignedPos p (.gate j upper), m.alignedPos p (.gate j lower)} := by
  have hm (s : Side) : m.alignedPos p (.gate j s) ∈
      (m.alignedDisk p j.castSucc).circle ∩ (m.alignedDisk p j.succ).circle := by
    constructor
    · simpa only [tag_gate] using (h.on_circle j.castSucc s).2
    · simpa only [Fin.castSucc_succ, tag_gate] using (h.on_circle j.succ s).1
  obtain ⟨hu, hl⟩ := (h.internal j).1
  exact Disk.circle_inter_circle_of_two
    (fun he => (h.centers j.castSucc_lt_succ).ne (congrArg (fun D => x D.center) he))
    (fun he => (hl.trans hu).ne (congrArg y he.symm)) (hm upper) (hm lower)

def chain : DiskChain n where
  disk := m.alignedDisk p
  pos := m.alignedPos p
  contact := m.contact p
  start := by
    rw [contact_zero, ← tip_eq_visit_of_point _ _ upper (.inl h.valid.point_gates.1)]
    exact (h.valid.aligned_tips 0 upper).1
  finish := by
    rw [← Fin.succ_last, contact_succ,
      ← tip_eq_visit_of_point _ _ upper (.inr h.valid.point_gates.2.2.1)]
    simpa only [Fin.succ_last, tag_last] using (h.valid.aligned_tips (Fin.last n) upper).2
  axis := by
    intro j
    cases j using Fin.cases with
    | zero => exact (h.entrance 0).1.y_visit
    | succ i => rw [contact_succ]; exact (h.exit i).1.y_visit
  source_on := (h.on_circle 0 upper).1
  sink_on := by simpa only [Fin.succ_last, tag_last] using (h.on_circle (Fin.last n) upper).2
  crossing := h.crossing
  straddle := fun j => (h.internal j).1
  contact_mem := fun j => (h.internal j).2
  centers := h.centers
  contacts := h.contacts
  ordered := fun i s => ((h.ordered_rails i).2.2 s).1

theorem gates (i : Fin (n + 1)) :
    DiskGates h.chain i (m.shape i p).a (m.alignedDir p i.castSucc)
      (m.shape i p).b (m.alignedDir p i.succ) :=
  ⟨⟨(h.entrance i).1, (h.entrance i).2, fun s => (h.valid.aligned_tips i s).1⟩,
   ⟨(h.exit i).1, (h.exit i).2, fun s => (h.valid.aligned_tips i s).2⟩⟩

theorem rail_eq (i : Fin (n + 1)) (s : Side) : h.chain.rail i s = m.rail p i s :=
  ((h.ordered_rails i).2.2 s).2

theorem fractionTurns : FractionTurns h.chain (fractions A c p.1) := by
  intro i a φ b ψ g
  obtain ⟨rfl, rfl⟩ := g.entrance.unique (h.gates i).entrance
  obtain ⟨rfl, rfl⟩ := g.exit.unique (h.gates i).exit
  exact (h.ordered_rails i).1

theorem realizes :
    Realizes A c m.outer.left.r m.outer.right.r (m.outer.left.slope + m.outer.right.slope)
      p h.chain := by
  have hd : m.alignedDir p c.succ = m.alignedDir p c.castSucc := by
    obtain ⟨_, _, hi, ho⟩ := m.outer.marked m.eligible p.1 upper
    rw [alignedDir, alignedDir, direction, direction, hi, ho]
  have g := h.gates c
  rw [hd] at g
  simp only [shape, ite_true] at g
  obtain ⟨he, hw, hℓ, _⟩ := MarkedDisk.recover m.eligible g (by
    change (m.shape c p).disk.radius = _
    simp only [shape, ite_true])
  refine ⟨he, hw, hℓ, h.fractionTurns, ?_, ?_⟩
  · simpa only [outsideMean, h.rail_eq] using h.valid.exterior
  · change dist (m.alignedPos p .source) (m.alignedPos p .sink) = _
    rw [alignedPos, alignedPos, QueryAlignment.length_eq, h.valid.terminal]

end Aligned

end JointMotion

theorem hasVariation (he : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0) :
    HasVariation A c := by
  obtain ⟨m, hm⟩ := JointMotion.variation he hend
  refine ⟨m.outer.left.r, m.outer.right.r, m.outer.left.slope + m.outer.right.slope,
    m.outer.left.smooth, m.outer.right.smooth,
    add_pos m.outer.left.curvature m.outer.right.curvature, ?_⟩
  exact (m.aligned_near hm).mono fun _ hp => ⟨hp.chain, hp.realizes⟩

theorem isSigned_of_budget {k : ℕ} {marks : Finset (Fin (n + 1))}
    (ha : A.Admissible k marks) (hc : marks.card ≤ 1)
    (hmax : A.P / A.L = B_m k) (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hs : ∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
      |A.d j.castSucc.succ| = A.g j.castSucc.succ) :
    A.IsSigned :=
  isSigned_of_variations ha hc hmax hend hg hs fun i hi _ => hasVariation (ha.eligible i hi) hend

end DelaunayStretch.MarkReduction
