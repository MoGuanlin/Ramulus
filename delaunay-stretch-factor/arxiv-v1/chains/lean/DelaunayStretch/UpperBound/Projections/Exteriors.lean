module

public import DelaunayStretch.UpperBound.Projections.IncidentDisk
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts IncidentDisk Real Side Ladder Filter
open scoped ContDiff Topology

variable {n : ℕ} {A : DiskChain n} {c i : Fin (n + 1)} {e t : ℝ}

private theorem tied_positions {s : Side} (hz : A.rail i s = 0) :
    A.pos (tag i.castSucc s) = A.pos (tag i.succ s) :=
  dist_le_zero.mp ((A.dist_le_weight (.rail i s)).trans_eq hz)

private theorem rigid_steps {O : Disk} {α β : ℝ} (m : Motion O α β e)
    (hend : A.d (Fin.last (n + 1)) = 0) :
    ∀ᶠ t in 𝓝 e, ∀ i a φ b ψ, DiskGates A i a φ b ψ →
      let D := rotateDisk m.pivot (m.δ t) (A.disk i)
      Step A i D a (φ + m.δ t) b (ψ + m.δ t)
          (levelSign A i.castSucc) (levelSign A i.succ) 0 ∧
        (∀ s, tip D a (φ + m.δ t) s = m.carry t (A.pos (tag i.castSucc s)) ∧
          tip D b (ψ + m.δ t) s = m.carry t (A.pos (tag i.succ s))) ∧
        ∀ s, gateRail D a (φ + m.δ t) b (ψ + m.δ t) s = A.rail i s := by
  filter_upwards [m.tendsto_rotation.eventually (rigid_transport m.pivot hend)]
    with t ht i a φ b ψ g
  obtain ⟨hi, ho, hu, hs⟩ := ht i a φ b ψ g
  refine ⟨⟨hi, ho, g.lt, hu, ?_, g.entrance.width_eq, g.exit.width_eq, ?_, fun s => ?_⟩,
    fun s => ⟨(hs s).1, (hs s).2.1⟩, fun s => (hs s).2.2⟩
  · rw [add_sub_add_right_eq_sub]
    exact g.turn_bound
  · rw [(hs upper).2.2, (hs lower).2.2, add_zero]
  · rw [(hs s).2.2]
    rcases (show 0 ≤ A.rail i s from A.weight_nonneg (.rail i s)).eq_or_lt with hz | hp
    · refine .inl ⟨hz.symm, ?_, hz.symm⟩
      rw [(hs s).1, (hs s).2.1, tied_positions hz.symm]
    · exact .inr ⟨hp, hp⟩

private theorem shared_lifts (A : DiskChain n) :
    ∃ (a b : Fin (n + 1) → ℝ) (φ : Fin (n + 2) → ℝ),
      ∀ i, DiskGates A i (a i) (φ i.castSucc) (b i) (φ i.succ) := by
  choose a χ b ψ g using exists_diskGates A
  let φ : Fin (n + 2) → ℝ := Fin.cases (χ 0) ψ
  refine ⟨a, b, φ, fun i => ⟨?_, by simpa only [φ, Fin.cases_succ] using (g i).exit⟩⟩
  cases i using Fin.cases with
  | zero => exact (g 0).entrance
  | succ j =>
    have hi := (g j.succ).entrance
    rw [Fin.castSucc_succ] at hi ⊢
    rw [hi.direction_eq (g j.castSucc).exit] at hi
    simpa only [φ, Fin.cases_succ] using hi

structure Exteriors (A : DiskChain n) (c : Fin (n + 1)) where
  a : Fin (n + 1) → ℝ
  b : Fin (n + 1) → ℝ
  φ : Fin (n + 2) → ℝ
  gates : ∀ i, DiskGates A i (a i) (φ i.castSucc) (b i) (φ i.succ)
  left : Motion (A.disk (Order.pred c)) (a (Order.pred c)) (b (Order.pred c))
    (levelSign A c.castSucc)
  right : Motion (A.disk (Order.succ c)) (a (Order.succ c)) (b (Order.succ c))
    (levelSign A c.castSucc)

namespace Exteriors

def level : Tag n → Fin (n + 2)
  | .source => 0
  | .gate j _ => j.castSucc.succ
  | .sink => Fin.last (n + 1)

@[simp] theorem level_tag (j : Fin (n + 2)) (s : Side) : level (tag j s) = j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast k => rw [tag_gate]; rfl

structure Shape where
  disk : Disk
  a : ℝ
  b : ℝ

variable (m : Exteriors A c)

def pos (v : Tag n) (t : ℝ) : Pt :=
  if level v < c.castSucc then m.left.carry t (A.pos v)
  else if c.succ < level v then m.right.carry t (A.pos v)
  else A.pos v

def direction (j : Fin (n + 2)) (t : ℝ) : ℝ :=
  if j < c.castSucc then m.φ j + m.left.δ t
  else if c.succ < j then m.φ j + m.right.δ t
  else m.φ j

def shape (i : Fin (n + 1)) (t : ℝ) : Shape :=
  if i = Order.pred c then ⟨m.left.D t, m.left.α t, m.left.β t⟩
  else if i = Order.succ c then ⟨m.right.D t, m.right.α t, m.right.β t⟩
  else
    let D := if i < c then rotateDisk m.left.pivot (m.left.δ t) (A.disk i)
      else if c < i then rotateDisk m.right.pivot (m.right.δ t) (A.disk i)
      else A.disk i
    ⟨D, m.a i, m.b i⟩

def slope (i : Fin (n + 1)) : ℝ :=
  if i = Order.pred c then m.left.slope else if i = Order.succ c then m.right.slope else 0

def rail (t : ℝ) (i : Fin (n + 1)) (s : Side) : ℝ :=
  let f := m.shape i t
  gateRail f.disk f.a (m.direction i.castSucc t) f.b (m.direction i.succ t) s

def Valid (t : ℝ) (i : Fin (n + 1)) : Prop :=
  let f := m.shape i t
  let χ := m.direction i.castSucc t
  let η := m.direction i.succ t
  Step A i f.disk f.a χ f.b η (fractions A c t i.castSucc) (fractions A c t i.succ)
      (m.slope i * (t - levelSign A c.castSucc)) ∧
    (∀ s, tip f.disk f.a χ s = m.pos (tag i.castSucc s) t ∧
      tip f.disk f.b η s = m.pos (tag i.succ s) t) ∧
    (i ≠ Order.pred c → i ≠ Order.succ c →
      ∀ s, gateRail f.disk f.a χ f.b η s = A.rail i s)

theorem marked (he : A.Eligible c) (t : ℝ) (s : Side) :
    m.pos (tag c.castSucc s) t = A.pos (tag c.castSucc s) ∧
    m.pos (tag c.succ s) t = A.pos (tag c.succ s) ∧
    m.direction c.castSucc t = m.φ c.castSucc ∧ m.direction c.succ t = m.φ c.castSucc := by
  simp [pos, direction, c.castSucc_lt_succ.not_gt, ((m.gates c).eligible_iff.mp he).2.2]

@[simp] theorem pos_base (v : Tag n) : m.pos v (levelSign A c.castSucc) = A.pos v := by
  simp [pos]

@[simp] theorem direction_base (j : Fin (n + 2)) :
    m.direction j (levelSign A c.castSucc) = m.φ j := by
  simp [direction, m.left.base.2.2.2, m.right.base.2.2.2]

@[simp] theorem shape_base (i : Fin (n + 1)) :
    m.shape i (levelSign A c.castSucc) = ⟨A.disk i, m.a i, m.b i⟩ := by
  by_cases hl : i = Order.pred c
  · subst i
    simp [shape, m.left.base.1, m.left.base.2.1, m.left.base.2.2.1]
  by_cases hr : i = Order.succ c
  · subst i
    simp [shape, hl, m.right.base.1, m.right.base.2.1, m.right.base.2.2.1]
  simp [shape, hl, hr, m.left.base.2.2.2, m.right.base.2.2.2]

theorem smooth_pos (v : Tag n) : ContDiffAt ℝ ω (m.pos v) (levelSign A c.castSucc) := by
  unfold pos
  split_ifs
  · exact m.left.contDiffAt_carry _
  · exact m.right.contDiffAt_carry _
  · exact contDiffAt_const

theorem smooth_direction (j : Fin (n + 2)) :
    ContDiffAt ℝ ω (m.direction j) (levelSign A c.castSucc) := by
  unfold direction
  split_ifs
  · exact contDiffAt_const.add m.left.rotation
  · exact contDiffAt_const.add m.right.rotation
  · exact contDiffAt_const

theorem smooth_shape (i : Fin (n + 1)) :
    let e := levelSign A c.castSucc
    ContDiffAt ℝ ω (fun t => (m.shape i t).disk.center) e ∧
    ContDiffAt ℝ ω (fun t => (m.shape i t).disk.radius) e ∧
    ContDiffAt ℝ ω (fun t => (m.shape i t).a) e ∧
    ContDiffAt ℝ ω (fun t => (m.shape i t).b) e := by
  by_cases hl : i = Order.pred c
  · simp only [shape, ite_eq_left hl]
    exact ⟨m.left.center, m.left.radius, m.left.inAngle, m.left.outAngle⟩
  by_cases hr : i = Order.succ c
  · simp only [shape, ite_eq_right hl, ite_eq_left hr]
    exact ⟨m.right.center, m.right.radius, m.right.inAngle, m.right.outAngle⟩
  simp only [shape, ite_eq_right hl, ite_eq_right hr]
  rcases lt_trichotomy i c with h | h | h
  · simp only [ite_eq_left h]
    exact ⟨m.left.contDiffAt_carry _, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
  · simp only [h, lt_self_iff_false, ite_false]
    exact ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
  · simp only [ite_eq_right h.not_gt, ite_eq_left h]
    exact ⟨m.right.contDiffAt_carry _, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩

theorem neighbors (he : A.Eligible c) :
    (Order.pred c).succ = c.castSucc ∧ (Order.succ c).castSucc = c.succ := by
  constructor
  · obtain ⟨j, rfl⟩ := c.eq_succ_of_ne_zero he.1
    simp only [Fin.orderPred_succ, Fin.castSucc_succ]
  · obtain ⟨j, rfl⟩ := c.eq_castSucc_of_ne_last he.2.1
    simp only [Fin.orderSucc_castSucc, Fin.castSucc_succ]

theorem incident_lt (he : A.Eligible c) : Order.pred c < c ∧ c < Order.succ c := by
  obtain ⟨hl, hr⟩ := neighbors he
  exact ⟨Fin.succ_le_castSucc_iff.mp hl.le, Fin.succ_le_castSucc_iff.mp hr.ge⟩

private theorem before {j : Fin (n + 2)} (hj : j < c.castSucc) (t : ℝ) :
    m.direction j t = m.φ j + m.left.δ t ∧ fractions A c t j = levelSign A j ∧
      ∀ s, m.pos (tag j s) t = m.left.carry t (A.pos (tag j s)) := by
  simp [direction, pos, fractions, hj, hj.ne, (hj.trans c.castSucc_lt_succ).ne]

private theorem after {j : Fin (n + 2)} (hj : c.succ < j) (t : ℝ) :
    m.direction j t = m.φ j + m.right.δ t ∧ fractions A c t j = levelSign A j ∧
      ∀ s, m.pos (tag j s) t = m.right.carry t (A.pos (tag j s)) := by
  have h := c.castSucc_lt_succ.trans hj
  simp [direction, pos, fractions, hj, hj.ne', h.not_gt, h.ne']

private theorem farther (he : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0) :
    ∀ᶠ t in 𝓝 (levelSign A c.castSucc), ∀ i, i ≠ c →
      i ≠ Order.pred c → i ≠ Order.succ c → m.Valid t i := by
  obtain ⟨hl, hr⟩ := neighbors he
  filter_upwards [rigid_steps m.left hend, rigid_steps m.right hend] with t hL hR i hi hp hq
  simp only [Valid, shape, slope, ite_eq_right hp, ite_eq_right hq, zero_mul]
  rcases lt_or_gt_of_ne hi with h | h
  · have hout : i.succ < c.castSucc := (Fin.succ_le_castSucc_iff.mpr h).lt_of_ne
      fun heq => hp (Fin.succ_injective _ (heq.trans hl.symm))
    obtain ⟨di, fi, pi⟩ := m.before (i.castSucc_lt_succ.trans hout) t
    obtain ⟨du, fu, pu⟩ := m.before hout t
    simp only [ite_eq_left h, di, fi, pi, du, fu, pu]
    obtain ⟨hs, ht, hw⟩ := hL i _ _ _ _ (m.gates i)
    exact ⟨hs, ht, fun _ _ => hw⟩
  · have hin : c.succ < i.castSucc := (Fin.succ_le_castSucc_iff.mpr h).lt_of_ne
      fun heq => hq (Fin.castSucc_injective _ (heq.symm.trans hr.symm))
    obtain ⟨di, fi, pi⟩ := m.after hin t
    obtain ⟨du, fu, pu⟩ := m.after (hin.trans i.castSucc_lt_succ) t
    simp only [ite_eq_right h.not_gt, ite_eq_left h, di, fi, pi, du, fu, pu]
    obtain ⟨hs, ht, hw⟩ := hR i _ _ _ _ (m.gates i)
    exact ⟨hs, ht, fun _ _ => hw⟩

theorem variation (he : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0) :
    let e := levelSign A c.castSucc
    ∃ m : Exteriors A c,
      (∀ t, m.pos .source t = A.pos .source - m.left.r.shift e t ∧
        m.pos .sink t = A.pos .sink + m.right.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, ∀ i, i ≠ c → m.Valid t i := by
  intro e
  obtain ⟨a, b, φ, g⟩ := shared_lifts A
  obtain ⟨hl, hr⟩ := neighbors he
  obtain ⟨hp', hq'⟩ := incident_lt he
  have hL := IncidentDisk.left (g (Order.pred c)) (hp'.trans_le (Fin.le_last _)).ne hend
  have hR := IncidentDisk.right (g (Order.succ c)) ((Fin.zero_le _).trans_lt hq').ne' hend
  rw [hl] at hL
  rw [hr, levelSign_eq_of_eligible he] at hR
  obtain ⟨l, hsrc, hL⟩ := hL
  obtain ⟨r, hsink, hR⟩ := hR
  let M : Exteriors A c := ⟨a, b, φ, g, l, r⟩
  refine ⟨M, fun t => ?_, ?_⟩
  · have h₀ : (0 : Fin (n + 2)) < c.castSucc := hl ▸ Fin.succ_pos (Order.pred c)
    have h₁ : c.succ < Fin.last (n + 1) := hr ▸ Fin.castSucc_lt_last (Order.succ c)
    have hu := (M.before h₀ t).2.2 upper
    have hv := (M.after h₁ t).2.2 upper
    rw [tag_zero] at hu
    rw [tag_last] at hv
    exact ⟨hu.trans (hsrc t), hv.trans (hsink t)⟩
  filter_upwards [hL, hR, M.farther he hend] with t hleft hright hfar i hi
  by_cases hp : i = Order.pred c
  · subst i
    obtain ⟨hd, hf, ht⟩ := M.before (Fin.castSucc_lt_castSucc_iff.mpr hp') t
    have hmark : fractions A c t c.castSucc = t := by simp [fractions]
    simp only [Valid, shape, slope, ite_true, hl, hd, hf, ht, hmark,
      (M.marked he t upper).2.2.1, fun s => (M.marked he t s).1]
    exact ⟨hleft.1, hleft.2, fun h => (h rfl).elim⟩
  by_cases hq : i = Order.succ c
  · subst i
    obtain ⟨hd, hf, ht⟩ := M.after (Fin.succ_lt_succ_iff.mpr hq') t
    have hmark : fractions A c t c.succ = t := by simp [fractions]
    have hdir : M.direction c.succ t = M.φ c.succ := by
      simp [direction, c.castSucc_lt_succ.not_gt]
    simp only [Valid, shape, slope, ite_eq_right hp, ite_true, hr, hd, hf, ht, hmark, hdir,
      fun s => (M.marked he t s).2.1]
    exact ⟨hright.1, hright.2, fun _ h => (h rfl).elim⟩
  exact hfar i hi hp hq

theorem sum_slope (he : A.Eligible c) :
    ∑ i ∈ Finset.univ.erase c, m.slope i = m.left.slope + m.right.slope := by
  obtain ⟨hl, hr⟩ := incident_lt he
  have hs (i : Fin (n + 1)) : m.slope i =
      (if i = Order.pred c then m.left.slope else 0) +
      (if i = Order.succ c then m.right.slope else 0) := by
    by_cases hi : i = Order.pred c
    · subst i
      simp [slope, (hl.trans hr).ne]
    simp [slope, hi]
  simp_rw [hs]
  simp [Finset.sum_add_distrib, hl.ne, hr.ne']

theorem sum_means (he : A.Eligible c) (h : ∀ i, i ≠ c → m.Valid t i) :
    (∑ i ∈ Finset.univ.erase c, (m.rail t i upper + m.rail t i lower) / 2) =
      exteriorMeans (outsideMean A c) (m.left.slope + m.right.slope) (levelSign A c.castSucc) t := by
  rw [exteriorMeans, outsideMean, ← m.sum_slope he, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => (h i (Finset.mem_erase.mp hi).1).1.mean

end Exteriors

end DelaunayStretch.MarkReduction
