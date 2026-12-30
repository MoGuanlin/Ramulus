module

public import DelaunayStretch.UpperBound.Projections.Exteriors
public import DelaunayStretch.UpperBound.Projections.MarkedDisk
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts IncidentDisk Real Side Ladder Filter
open scoped ContDiff Topology

variable {n : ℕ} {A : DiskChain n} {c i : Fin (n + 1)} {p : ℝ × ℝ}

def translateDisk (z : Pt) (O : Disk) : Disk := ⟨O.center + z, O.radius, O.radius_pos⟩

@[simp] theorem translateDisk_zero (O : Disk) : translateDisk 0 O = O := by
  simp [translateDisk]

theorem translateDisk_tip (z : Pt) (O : Disk) (θ φ : ℝ) (s : Side) :
    tip (translateDisk z O) θ φ s = tip O θ φ s + z := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint, halfWidth, translateDisk, x, y] <;> ring

theorem translateDisk_arcPos (z : Pt) (O : Disk) (s : Side) (P : Pt) :
    (translateDisk z O).arcPos s (P + z) = O.arcPos s P := by
  unfold Disk.arcPos
  congr 1
  cases s <;> simp [Disk.radial, translateDisk, x, y]

theorem translateDisk_rail (z : Pt) (O : Disk) (a φ b ψ : ℝ) (s : Side) :
    gateRail (translateDisk z O) a φ b ψ s = gateRail O a φ b ψ s := by
  rw [gateRail, translateDisk_tip, translateDisk_tip, translateDisk_arcPos, translateDisk_arcPos]
  rfl

private theorem IncidentDisk.Step.translate {O : Disk} {a φ b ψ μ ν d : ℝ}
    (h : Step A i O a φ b ψ μ ν d) (z : Pt)
    (hi : a ∈ Set.Ioo 0 π → Straddles (translateDisk z O) a φ)
    (ho : b ∈ Set.Ioo 0 π → Straddles (translateDisk z O) b ψ) :
    Step A i (translateDisk z O) a φ b ψ μ ν d := by
  refine ⟨⟨h.entrance.angle, h.entrance.forward, hi⟩, ⟨h.exit.angle, h.exit.forward, ho⟩,
    h.lt, h.turn, h.bound, h.inWidth, h.outWidth, ?_, fun s => ?_⟩
  · rw [translateDisk_rail, translateDisk_rail]
    exact h.mean
  · rw [translateDisk_tip, translateDisk_tip, add_left_inj, translateDisk_rail]
    exact h.rails s

structure JointMotion (A : DiskChain n) (c : Fin (n + 1)) where
  outer : Exteriors A c
  eligible : A.Eligible c

namespace JointMotion

def base (A : DiskChain n) (c : Fin (n + 1)) : ℝ × ℝ :=
  (levelSign A c.castSucc, midpointDistance A c)

def offset (A : DiskChain n) (c : Fin (n + 1)) (j : Fin (n + 2)) (ℓ : ℝ) : Pt :=
  if c.succ ≤ j then MarkedDisk.translation A c ℓ else 0

theorem offset_exit (hi : i ≠ c) (ℓ : ℝ) :
    offset A c i.succ ℓ = offset A c i.castSucc ℓ := by
  simp [offset, lt_iff_le_and_ne, hi.symm]

variable (m : JointMotion A c)

def pos (v : Tag n) (p : ℝ × ℝ) : Pt :=
  m.outer.pos v p.1 + offset A c (Exteriors.level v) p.2

def direction (j : Fin (n + 2)) (p : ℝ × ℝ) : ℝ := m.outer.direction j p.1

def shape (i : Fin (n + 1)) (p : ℝ × ℝ) : Exteriors.Shape :=
  if i = c then
    let h := A.h c.castSucc
    ⟨MarkedDisk.disk m.eligible p.2, MarkedDisk.inAngle h p.2, MarkedDisk.outAngle h p.2⟩
  else
    let f := m.outer.shape i p.1
    ⟨translateDisk (offset A c i.castSucc p.2) f.disk, f.a, f.b⟩

def rail (p : ℝ × ℝ) (i : Fin (n + 1)) (s : Side) : ℝ :=
  let f := m.shape i p
  gateRail f.disk f.a (m.direction i.castSucc p) f.b (m.direction i.succ p) s

theorem exterior_rail (hi : i ≠ c) (p : ℝ × ℝ) (s : Side) :
    m.rail p i s = m.outer.rail p.1 i s := by
  simp only [rail, shape, ite_eq_right hi, direction, translateDisk_rail, Exteriors.rail]

@[simp] theorem pos_base (v : Tag n) : m.pos v (base A c) = A.pos v := by
  simp [pos, base, offset]

@[simp] theorem direction_base (j : Fin (n + 2)) :
    m.direction j (base A c) = m.outer.φ j := by
  simp [direction, base]

@[simp] theorem shape_base (i : Fin (n + 1)) :
    m.shape i (base A c) = ⟨A.disk i, m.outer.a i, m.outer.b i⟩ := by
  by_cases hi : i = c
  · subst i
    obtain ⟨hd, ha, hb, _⟩ := MarkedDisk.base (m.outer.gates c) m.eligible
    simp [shape, base, hd, ha, hb]
  simp [shape, hi, base, offset]

private theorem smooth_offset (j : Fin (n + 2)) : ContDiff ℝ ω (offset A c j) := by
  unfold offset
  split
  · exact MarkedDisk.contDiff_translation A c
  · exact contDiff_const

theorem smooth_pos (v : Tag n) : ContDiffAt ℝ ω (m.pos v) (base A c) :=
  (m.outer.smooth_pos v).fst'.add (smooth_offset _).contDiffAt.snd'

theorem smooth_direction (j : Fin (n + 2)) :
    ContDiffAt ℝ ω (m.direction j) (base A c) := (m.outer.smooth_direction j).fst'

theorem smooth_shape (i : Fin (n + 1)) :
    ContDiffAt ℝ ω (fun p => (m.shape i p).disk.center) (base A c) ∧
    ContDiffAt ℝ ω (fun p => (m.shape i p).disk.radius) (base A c) ∧
    ContDiffAt ℝ ω (fun p => (m.shape i p).a) (base A c) ∧
    ContDiffAt ℝ ω (fun p => (m.shape i p).b) (base A c) := by
  by_cases hi : i = c
  · simp only [shape, ite_eq_left hi]
    obtain ⟨hc, hr, ha, hb⟩ := MarkedDisk.smooth m.eligible
    exact ⟨hc.contDiffAt.snd', hr.contDiffAt.snd', ha.contDiffAt.snd', hb.contDiffAt.snd'⟩
  simp only [shape, ite_eq_right hi, translateDisk]
  obtain ⟨hc, hr, ha, hb⟩ := m.outer.smooth_shape i
  exact ⟨hc.fst'.add (smooth_offset _).contDiffAt.snd', hr.fst', ha.fst', hb.fst'⟩

theorem crossings_near :
    ∀ᶠ p in 𝓝 (base A c), ∀ j, 0 < A.h j →
      0 < y (m.pos (tag j upper) p) ∧ y (m.pos (tag j lower) p) < 0 := by
  apply eventually_all.mpr
  intro j
  by_cases hp : 0 < A.h j
  · have hs : 0 < y (A.pos (tag j upper)) ∧ y (A.pos (tag j lower)) < 0 := by
      cases j using Fin.cases with
      | zero => simp [DiskChain.h] at hp
      | succ k =>
        cases k using Fin.lastCases with
        | last => simp [DiskChain.h] at hp
        | cast l => simpa only [tag_gate] using A.straddle l
    have hy (s : Side) : ContinuousAt (fun p => y (m.pos (tag j s) p)) (base A c) :=
      (PiLp.continuous_apply _ _ _).continuousAt.comp (m.smooth_pos _).continuousAt
    filter_upwards [continuousAt_const.eventually_lt (hy upper) (by simpa using hs.1),
      (hy lower).eventually_lt continuousAt_const (by simpa using hs.2)] with p hu hl _
    exact ⟨hu, hl⟩
  exact Eventually.of_forall fun _ h => (hp h).elim

def meanChange (i : Fin (n + 1)) (p : ℝ × ℝ) : ℝ :=
  if i = c then
    parallelRail (A.h c.castSucc) p.2 - parallelRail (A.h c.castSucc) (midpointDistance A c)
  else m.outer.slope i * (p.1 - levelSign A c.castSucc)

def ValidDisk (p : ℝ × ℝ) (i : Fin (n + 1)) : Prop :=
  let f := m.shape i p
  let χ := m.direction i.castSucc p
  let η := m.direction i.succ p
  Step A i f.disk f.a χ f.b η (fractions A c p.1 i.castSucc) (fractions A c p.1 i.succ)
      (m.meanChange i p) ∧
    ∀ s, tip f.disk f.a χ s = m.pos (tag i.castSucc s) p ∧
      tip f.disk f.b η s = m.pos (tag i.succ s) p

private theorem exterior_valid (hi : i ≠ c) (h : m.outer.Valid p.1 i)
    (hc : ∀ j, 0 < A.h j →
      0 < y (m.pos (tag j upper) p) ∧ y (m.pos (tag j lower) p) < 0) :
    m.ValidDisk p i := by
  let f := m.outer.shape i p.1
  let D := translateDisk (offset A c i.castSucc p.2) f.disk
  have ht (s : Side) :
      tip D f.a (m.outer.direction i.castSucc p.1) s = m.pos (tag i.castSucc s) p ∧
      tip D f.b (m.outer.direction i.succ p.1) s = m.pos (tag i.succ s) p := by
    simp only [D, f, translateDisk_tip, (h.2.1 s).1, (h.2.1 s).2, pos, Exteriors.level_tag,
      offset_exit hi, and_self]
  simp only [ValidDisk, shape, meanChange, ite_eq_right hi, direction]
  refine ⟨h.1.translate _ ?_ ?_, ht⟩
  · intro ha
    rw [Straddles, (ht upper).1, (ht lower).1]
    exact hc _ ((mul_pos f.disk.radius_pos (sin_pos_of_mem_Ioo ha)).trans_eq h.1.inWidth)
  · intro hb
    rw [Straddles, (ht upper).2, (ht lower).2]
    exact hc _ ((mul_pos f.disk.radius_pos (sin_pos_of_mem_Ioo hb)).trans_eq h.1.outWidth)

private theorem parallelRail_pos {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) :
    0 < parallelRail h ℓ := by
  dsimp only [parallelRail]
  exact mul_pos (by positivity) (arctan_pos.mpr (by positivity))

private theorem marked_near :
    ∀ᶠ p in 𝓝 (base A c), 0 < p.2 ∧ m.ValidDisk p c ∧
      ∀ s, m.rail p c s = parallelRail (A.h c.castSucc) p.2 := by
  have he := m.eligible
  have g := m.outer.gates c
  have hw := MarkedDisk.width_pos he
  filter_upwards [MarkedDisk.variation g he] with p hp
  obtain ⟨hℓ, hi, ho, wi, wo, ht, hb, hs⟩ := hp
  obtain ⟨_, _, hin, hout⟩ := m.outer.marked he p.1 upper
  simp only [ValidDisk, rail, shape, meanChange, ite_true, direction, hin, hout]
  refine ⟨hℓ, ⟨⟨hi, ho, (MarkedDisk.angles hw hℓ).2.2, ht, hb.le, wi,
    wo.trans he.2.2.1, ?_, fun s => .inr ⟨?_, ?_⟩⟩, fun s => ?_⟩, fun s => (hs s).2.2⟩
  · rw [(hs upper).2.2, (hs lower).2.2, g.eligible_rail he, g.eligible_rail he,
      add_self_div_two, add_self_div_two, add_sub_cancel]
  · rw [g.eligible_rail he]
    exact parallelRail_pos hw (midpointDistance_pos_of_width_eq he.2.2.1)
  · rw [(hs s).2.2]
    exact parallelRail_pos hw hℓ
  · obtain ⟨hl, hr, _⟩ := m.outer.marked he p.1 s
    simp [pos, offset, hl, hr, (hs s).1, (hs s).2.1]

theorem exterior_mean (h : ∀ i, i ≠ c → m.outer.Valid p.1 i) :
    (∑ i ∈ Finset.univ.erase c, (m.rail p i upper + m.rail p i lower) / 2) =
      exteriorMeans (outsideMean A c) (m.outer.left.slope + m.outer.right.slope)
        (levelSign A c.castSucc) p.1 := by
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (m.outer.sum_means m.eligible h)
  rw [m.exterior_rail (Finset.mem_erase.mp hi).1, m.exterior_rail (Finset.mem_erase.mp hi).1]

theorem terminal_vector
    (ht : ∀ t, m.outer.pos .source t = A.pos .source - m.outer.left.r.shift
        (levelSign A c.castSucc) t ∧
      m.outer.pos .sink t = A.pos .sink + m.outer.right.r.shift (levelSign A c.castSucc) t)
    (p : ℝ × ℝ) :
    m.pos .sink p - m.pos .source p =
      exteriorVector m.outer.left.r m.outer.right.r (outsideVector A c)
        (levelSign A c.castSucc) p.1 + p.2 • A.normal c.castSucc := by
  simp only [pos, (ht p.1).1, (ht p.1).2, offset, Exteriors.level, Fin.le_last,
    (Fin.succ_pos c).not_ge, ite_true, ite_false, add_zero]
  exact MarkedDisk.terminal_vector m.eligible _ _ _ _

structure Valid (p : ℝ × ℝ) : Prop where
  length_pos : 0 < p.2
  disk : ∀ i, m.ValidDisk p i
  mark : ∀ s, m.rail p c s = parallelRail (A.h c.castSucc) p.2
  exterior : (∑ i ∈ Finset.univ.erase c, (m.rail p i upper + m.rail p i lower) / 2) =
    exteriorMeans (outsideMean A c) (m.outer.left.slope + m.outer.right.slope)
      (levelSign A c.castSucc) p.1
  terminal : m.pos .sink p - m.pos .source p =
    exteriorVector m.outer.left.r m.outer.right.r (outsideVector A c)
      (levelSign A c.castSucc) p.1 + p.2 • A.normal c.castSucc

theorem variation (he : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0) :
    ∃ m : JointMotion A c, ∀ᶠ p in 𝓝 (base A c), m.Valid p := by
  obtain ⟨outer, ht, ho⟩ := Exteriors.variation he hend
  let m : JointMotion A c := ⟨outer, he⟩
  refine ⟨m, ?_⟩
  filter_upwards [(continuous_fst.tendsto (base A c)).eventually ho, m.crossings_near,
    m.marked_near] with p hp hc hm
  refine ⟨hm.1, fun i => ?_, hm.2.2, m.exterior_mean hp, m.terminal_vector ht p⟩
  by_cases hi : i = c
  · exact hi.symm ▸ hm.2.1
  exact m.exterior_valid hi (hp i hi) hc

theorem smooth_tips (h : ∀ᶠ p in 𝓝 (base A c), m.Valid p) (i : Fin (n + 1)) (s : Side) :
    ContDiffAt ℝ ω (fun p => tip (m.shape i p).disk (m.shape i p).a
      (m.direction i.castSucc p) s) (base A c) ∧
    ContDiffAt ℝ ω (fun p => tip (m.shape i p).disk (m.shape i p).b
      (m.direction i.succ p) s) (base A c) :=
  ⟨(m.smooth_pos (tag i.castSucc s)).congr_of_eventuallyEq (h.mono fun _ hp => ((hp.disk i).2 s).1),
   (m.smooth_pos (tag i.succ s)).congr_of_eventuallyEq (h.mono fun _ hp => ((hp.disk i).2 s).2)⟩

theorem Valid.point_gates {m : JointMotion A c} (h : m.Valid p) :
    let L := m.shape 0 p
    let R := m.shape (Fin.last n) p
    L.a = 0 ∧ (∀ s, tip L.disk 0 (m.direction 0 p) s = m.pos .source p) ∧
    R.b = π ∧ ∀ s, tip R.disk π (m.direction (Fin.last (n + 1)) p) s = m.pos .sink p := by
  obtain ⟨ha, hu, _⟩ := (h.disk 0).1.source rfl (fun _ => m.pos .source p)
    (fun s => ((h.disk 0).2 s).1)
  obtain ⟨hb, hv, _⟩ := (h.disk (Fin.last n)).1.sink rfl (fun _ => m.pos .sink p)
    (fun s => by simpa only [Fin.succ_last, tag_last] using ((h.disk (Fin.last n)).2 s).2)
  rw [Fin.succ_last] at hv
  exact ⟨ha, hu, hb, hv⟩

end JointMotion

end DelaunayStretch.MarkReduction
