module

public import DelaunayStretch.UpperBound.SignedCircleCosts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts Filter Real Side
open scoped Topology

structure Rotation where
  X : ℝ
  T : ℝ
  reflected : Bool
  angle : ℝ → ℝ

namespace Rotation

variable (r : Rotation) {e : ℝ}

def shift (e t : ℝ) : Pt :=
  let θ := r.angle t - r.angle e
  let dy := projectedRotation (-r.T) r.X θ + r.T
  !₂[projectedRotation r.X r.T θ - r.X, (if r.reflected then -1 else 1) * dy]

@[simp] theorem shift_self (e : ℝ) : r.shift e e = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shift]

theorem contDiffAt_shift (h : ContDiffAt ℝ 2 r.angle e) :
    ContDiffAt ℝ 2 (r.shift e) e := by
  have hp (a b : ℝ) :
      ContDiffAt ℝ 2 (fun t => projectedRotation a b (r.angle t - r.angle e)) e := by
    have hd := h.sub (contDiffAt_const (c := r.angle e))
    exact (contDiffAt_const.mul hd.cos).add (contDiffAt_const.mul hd.sin)
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact (hp r.X r.T).sub contDiffAt_const
  · have hv := (hp (-r.T) r.X).add (contDiffAt_const (c := r.T))
    exact contDiffAt_const.mul hv

def curvature (e : ℝ) : ℝ :=
  r.X * deriv r.angle e ^ 2 - r.T * deriv (deriv r.angle) e

private theorem horizontal_velocity {t : ℝ} (hd : DifferentiableAt ℝ r.angle t) (e : ℝ) :
    HasDerivAt (fun s => x (r.shift e s))
      (projectedRotation r.T (-r.X) (r.angle t - r.angle e) * deriv r.angle t) t :=
  (hasDerivAt_projectedRotation (hd.hasDerivAt.sub_const (r.angle e)) r.X r.T).sub_const _

theorem horizontal_acceleration (h : ContDiffAt ℝ 2 r.angle e) :
    HasDerivAt (deriv (fun s => x (r.shift e s))) (-r.curvature e) e := by
  have hθ := (h.differentiableAt (by norm_num)).hasDerivAt.sub_const (r.angle e)
  have hv := (h.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hd := (hasDerivAt_projectedRotation hθ r.T (-r.X)).fun_mul hv
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [sub_self, projectedRotation_zero, curvature]
    ring
  · filter_upwards [h.eventually (by norm_num)] with t ht
    exact (r.horizontal_velocity (ht.differentiableAt (by norm_num)) e).deriv

def twoRails (X T a : ℝ) : Rotation := ⟨X, T, false, fun t => t * sin a⟩

theorem twoRails_curvature {X a : ℝ} (hX : 0 < X) (ha : a ∈ Set.Ioo 0 π) (T e : ℝ) :
    ContDiffAt ℝ 2 (twoRails X T a).angle e ∧
    (twoRails X T a).curvature e = X * sin a ^ 2 ∧ 0 < (twoRails X T a).curvature e := by
  have hd : deriv (fun t => t * sin a) = fun _ => sin a := by
    funext t
    simp
  refine ⟨contDiffAt_id.mul contDiffAt_const, ?_⟩
  simp only [curvature, twoRails, hd, deriv_const, mul_zero, sub_zero, true_and]
  exact mul_pos hX (sq_pos_of_pos (sin_pos_of_mem_Ioo ha))

theorem wedge_factor_pos {R α γ φ w κ : ℝ} (hR : 0 < R)
    (h₁ : |γ - φ| < π - α) (h₂ : |γ + φ| < α) (hw : w ∈ Set.Ioo 0 α)
    (hX : R * (cos γ - cos (φ + α)) ≤ r.X)
    (hT : r.T = R * (sin γ + sin (φ + α))) (ht : 0 < r.T)
    (hk : 0 < κ) (hb : α < π / 2 → cos α * cos (α - w) / sin w < κ) :
    0 < r.X + κ * r.T := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h₁
  obtain ⟨hl', hu'⟩ := abs_lt.mp h₂
  have ha := hw.1.trans hw.2
  have hap : α < π := by linarith only [hl, hu]
  have hs := sin_pos_of_pos_of_lt_pi ha hap
  have hn : 0 < sin (α + γ) + sin φ := by
    rw [sin_add_sin]
    exact mul_pos (mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi
      (by linarith only [hl']) (by linarith only [hu', hap])))
      (cos_pos_of_mem_Ioo ⟨by linarith only [hl, ha], by linarith only [hu]⟩)
  have hproj : 0 < r.X * sin α + r.T * cos α := by
    have he := sin_sub (φ + α) α
    rw [add_sub_cancel_right] at he
    rw [sin_add α γ] at hn
    rw [hT]
    linarith only [mul_le_mul_of_nonneg_right hX hs.le, mul_pos hR hn,
      congrArg (R * ·) he]
  have hcoef : cos α < κ * sin α := by
    rcases le_or_gt (π / 2) α with h | h
    · exact (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])).trans_lt (mul_pos hk hs)
    have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ha, h⟩
    have hsw := sin_pos_of_pos_of_lt_pi hw.1 (hw.2.trans hap)
    have hid := sin_sub α (α - w)
    rw [sub_sub_cancel] at hid
    have hgap : sin w < sin α * cos (α - w) := by
      linarith only [hid, mul_pos hc (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw.2)
        ((sub_lt_self _ hw.1).trans hap))]
    apply lt_of_mul_lt_mul_right _ hsw.le
    linarith only [mul_lt_mul_of_pos_left hgap hc,
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hsw).mp (hb h)) hs]
  apply pos_of_mul_pos_left _ hs.le
  linarith only [hproj, mul_lt_mul_of_pos_left hcoef ht]

theorem wedge_curvature {F : ℝ → ℝ} {C d : ℝ} (hw : ContDiffAt ℝ 2 r.angle e)
    (hF : ContDiffAt ℝ 2 F (r.angle e)) (hp : 0 < deriv F (r.angle e)) (hd : d ≠ 0)
    (he : ∀ᶠ t in 𝓝 e, F (r.angle t) = C + d * t)
    (hx : 0 < r.X + deriv (deriv F) (r.angle e) / deriv F (r.angle e) * r.T) :
    let κ := deriv (deriv F) (r.angle e) / deriv F (r.angle e)
    deriv r.angle e ≠ 0 ∧ deriv (deriv r.angle) e = -κ * deriv r.angle e ^ 2 ∧
    r.curvature e = (r.X + κ * r.T) * deriv r.angle e ^ 2 ∧ 0 < r.curvature e := by
  intro κ
  have heq : F ∘ r.angle =ᶠ[𝓝 e] fun t => C + d * t := he
  have hv : (fun t => deriv F (r.angle t) * deriv r.angle t) =ᶠ[𝓝 e] fun _ => d := by
    filter_upwards [heq.deriv, hw.eventually (by norm_num),
      hw.continuousAt.tendsto.eventually (hF.eventually (by norm_num))] with t ht ht₁ ht₂
    have h := (ht₂.differentiableAt (by norm_num)).hasDerivAt.comp t
      (ht₁.differentiableAt (by norm_num)).hasDerivAt
    rw [h.deriv, (((hasDerivAt_id' t).const_mul d).const_add C).deriv, mul_one] at ht
    exact ht
  have hne := right_ne_zero_of_mul (hv.eq_of_nhds.trans_ne hd)
  have h₁ := (hF.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have h₂ := (hw.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hprod := (h₁.comp e (hw.differentiableAt (by norm_num)).hasDerivAt).fun_mul h₂
  have hzero := hprod.unique ((hasDerivAt_const e d).congr_of_eventuallyEq hv)
  have hacc : deriv (deriv r.angle) e = -κ * deriv r.angle e ^ 2 := by
    simp only [Function.comp_apply] at hzero
    unfold κ
    field_simp
    linarith only [hzero]
  have hq : r.curvature e = (r.X + κ * r.T) * deriv r.angle e ^ 2 := by
    rw [curvature, hacc]
    ring
  exact ⟨hne, hacc, hq, hq.symm ▸ mul_pos hx (sq_pos_of_ne_zero hne)⟩

end Rotation

def exteriorMeans (M d e t : ℝ) : ℝ := M + d * (t - e)

def exteriorVector (l r : Rotation) (Z : Pt) (e t : ℝ) : Pt :=
  Z + l.shift e t + r.shift e t

variable {l r : Rotation} {e h ℓ k L : ℝ} {Z E : Pt}

theorem exterior_curvature (hl : ContDiffAt ℝ 2 l.angle e) (hr : ContDiffAt ℝ 2 r.angle e)
    (M d k : ℝ) (Z : Pt) :
    deriv (deriv (sideExcess k (exteriorMeans M d e) (exteriorVector l r Z e))) e =
      l.curvature e + r.curvature e := by
  let X := fun (s : Rotation) (t : ℝ) => x (s.shift e t)
  have heq : sideExcess k (exteriorMeans M d e) (exteriorVector l r Z e) =
      fun t => k * (M + d * (t - e)) - x Z - X l t - X r t := by
    funext t
    simp only [sideExcess, exteriorMeans, exteriorVector, X, x, PiLp.add_apply]
    ring
  have hd : deriv (sideExcess k (exteriorMeans M d e) (exteriorVector l r Z e)) =ᶠ[𝓝 e]
      fun t => k * d - deriv (X l) t - deriv (X r) t := by
    rw [heq]
    filter_upwards [hl.eventually (by norm_num), hr.eventually (by norm_num)] with t ht hu
    have hm := ((((hasDerivAt_id' t).sub_const e).const_mul d).const_add M).const_mul k
    have dl := (l.horizontal_velocity (ht.differentiableAt (by norm_num)) e).differentiableAt
    have dr := (r.horizontal_velocity (hu.differentiableAt (by norm_num)) e).differentiableAt
    simpa only [mul_one] using
      (((hm.sub_const (x Z)).fun_sub dl.hasDerivAt).fun_sub dr.hasDerivAt).deriv
  have da := ((l.horizontal_acceleration hl).const_sub (k * d)).fun_sub
    (r.horizontal_acceleration hr)
  rw [hd.deriv_eq, da.deriv]
  ring

theorem not_localMax (hl : ContDiffAt ℝ 2 l.angle e) (hr : ContDiffAt ℝ 2 r.angle e)
    (hq : 0 < l.curvature e + r.curvature e)
    (hh : 0 < h) (hℓ : 0 < ℓ) (hk : 0 < k) (hz : Z + ℓ • E = !₂[L, 0])
    (hL : 0 < L) (M d : ℝ) :
    ¬ IsLocalMax (jointExcess k (exteriorMeans M d e) (parallelRail h)
      (exteriorVector l r Z e) (fun t => t • E)) (e, ℓ) := by
  intro hm
  have h₁ : ContDiffAt ℝ 2 (exteriorMeans M d e) e :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have h₂ : ContDiffAt ℝ 2 (parallelRail h) ℓ := (contDiff_parallelRail h).contDiffAt.of_le (by simp)
  have z₁ : ContDiffAt ℝ 2 (exteriorVector l r Z e) e :=
    (contDiffAt_const.add (l.contDiffAt_shift hl)).add (r.contDiffAt_shift hr)
  have z₂ : ContDiffAt ℝ 2 (fun t : ℝ => t • E) ℓ := contDiffAt_id.smul contDiffAt_const
  have hbase : exteriorVector l r Z e e + ℓ • E = !₂[L, 0] := by simp [exteriorVector, hz]
  rcases (independent_variations h₁ h₂ z₁ z₂ hbase hL hm).2.2 with hleft | hright
  · rw [exterior_curvature hl hr] at hleft
    exact hq.not_ge hleft
  · have hd : ∀ᶠ t in 𝓝 ℓ, x (t • E) = x (ℓ • E) + (t - ℓ) * x E := by
      filter_upwards with t
      change t * x E = ℓ * x E + _
      ring
    exact (mark_curvature (H := parallelRail h) (Z := fun t => t • E) hh hℓ hk
      (by filter_upwards with t; ring) hd).2.not_ge hright

variable {n m : ℕ} {A B : DiskChain n} {c : Fin (n + 1)} {marks : Finset (Fin (n + 1))}

theorem exists_fractional_center (ha : A.Admissible m marks) (hc : marks.card ≤ 1)
    (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hs : ∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
      |A.d j.castSucc.succ| = A.g j.castSucc.succ) (hn : ¬ A.IsSigned) :
    ∃ c, marks = {c} ∧ A.Eligible c ∧ |levelSign A c.castSucc| < 1 ∧
      levelSign A c.succ = levelSign A c.castSucc := by
  have hslack : ¬ ∀ j : Fin n, |A.d j.castSucc.succ| = A.g j.castSucc.succ :=
    fun h => hn ⟨hend, h⟩
  obtain ⟨j, hj⟩ := not_forall.mp hslack
  have hlt := ((abs_levelSign_le_one_iff A j).mpr (hg j)).lt_of_ne
    (fun h => hj ((abs_levelSign_eq_one_iff (half_pos (A.g_pos j))).mp h))
  have hinc : ∃ c ∈ marks, j.castSucc.succ = c.castSucc ∨ j.castSucc.succ = c.succ := by
    by_cases h : j.castSucc ∈ marks
    · exact ⟨j.castSucc, h, .inr rfl⟩
    · exact ⟨j.succ, by_contra fun h' => hj (hs j h h'), .inl (Fin.castSucc_succ j).symm⟩
  obtain ⟨c, hm, he⟩ := hinc
  have hel := ha.eligible c hm
  have heq := levelSign_eq_of_eligible hel
  refine ⟨c, Finset.eq_singleton_iff_unique_mem.mpr ⟨hm,
    fun _ hi => Finset.card_le_one_iff.mp hc hi hm⟩, hel, ?_, heq⟩
  rcases he with he | he
  · rwa [he] at hlt
  · rwa [he, heq] at hlt

def fractions (A : DiskChain n) (c : Fin (n + 1)) (t : ℝ) (i : Fin (n + 2)) : ℝ :=
  if i = c.castSucc ∨ i = c.succ then t else levelSign A i

def outsideMean (A : DiskChain n) (c : Fin (n + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.erase c, (A.rail i upper + A.rail i lower) / 2

theorem P_eq_outside_add_rail (hc : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ) :
    A.P = outsideMean A c + parallelRail (A.h c.castSucc) (midpointDistance A c) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  rw [A.P_eq_mean hend hg, ← Finset.sum_erase_add _ _ (Finset.mem_univ c),
    g.eligible_rail hc, g.eligible_rail hc, add_self_div_two]
  rfl

def outsideVector (A : DiskChain n) (c : Fin (n + 1)) : Pt :=
  (levelMidpoint A c.castSucc - A.pos .source) + (A.pos .sink - levelMidpoint A c.succ)

theorem outsideVector_add_mark (hc : A.Eligible c) :
    outsideVector A c + midpointDistance A c • A.normal c.castSucc = !₂[A.L, 0] := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  rw [outsideVector, add_right_comm, g.entrance.normal_eq_of_width_pos (g.eligible_iff.mp hc).1,
    ← g.eligible_terminal_vector hc]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  refine ⟨A.L_eq.symm, ?_⟩
  change y (A.pos .sink) - y (A.pos .source) = 0
  rw [← A.start, ← A.finish, A.axis, A.axis, sub_self]

def Realizes (A : DiskChain n) (c : Fin (n + 1)) (l r : Rotation) (d : ℝ)
    (p : ℝ × ℝ) (B : DiskChain n) : Prop :=
  let e := levelSign A c.castSucc
  B.Eligible c ∧ B.h c.castSucc = A.h c.castSucc ∧ midpointDistance B c = p.2 ∧
  FractionTurns B (fractions A c p.1) ∧
  outsideMean B c = exteriorMeans (outsideMean A c) d e p.1 ∧
  B.L = ‖exteriorVector l r (outsideVector A c) e p.1 + p.2 • A.normal c.castSucc‖

variable {p : ℝ × ℝ} {d : ℝ}

theorem realizes_self (hc : A.Eligible c) (hend : A.d (Fin.last (n + 1)) = 0)
    (l r : Rotation) (d : ℝ) :
    Realizes A c l r d (levelSign A c.castSucc, midpointDistance A c) A := by
  have hf : fractions A c (levelSign A c.castSucc) = levelSign A := by
    funext i
    unfold fractions
    split
    · next hi => rcases hi with rfl | rfl <;> simp [levelSign_eq_of_eligible hc]
    · rfl
  refine ⟨hc, rfl, rfl, ?_, by simp [exteriorMeans], ?_⟩
  · rw [hf]
    exact fun _ _ _ _ _ g => g.turn hend
  · simp [exteriorVector, outsideVector_add_mark hc, norm_horizontal A.L_pos.le]

theorem Realizes.excess_eq (hb : Realizes A c l r d p B)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hp : |p.1| ≤ 1) (k : ℝ) :
    jointExcess k (exteriorMeans (outsideMean A c) d (levelSign A c.castSucc))
      (parallelRail (A.h c.castSucc)) (exteriorVector l r (outsideVector A c)
        (levelSign A c.castSucc)) (fun t => t • A.normal c.castSucc) p = k * B.P - B.L := by
  obtain ⟨hc, hw, hℓ, ht, hm, hL⟩ := hb
  have hgb (j : Fin n) : |B.d j.castSucc.succ| ≤ B.g j.castSucc.succ := by
    rw [ht.gate_bound_iff, fractions]
    split
    · exact hp
    · exact (abs_levelSign_le_one_iff A j).mpr (hg j)
  rw [P_eq_outside_add_rail hc ht.terminal hgb, hw, hℓ, hm, hL]
  rfl

def HasVariation (A : DiskChain n) (c : Fin (n + 1)) : Prop :=
  let e := levelSign A c.castSucc
  ∃ (l r : Rotation) (d : ℝ), ContDiffAt ℝ 2 l.angle e ∧ ContDiffAt ℝ 2 r.angle e ∧
    0 < l.curvature e + r.curvature e ∧
    ∀ᶠ p in 𝓝 (e, midpointDistance A c), ∃ B, Realizes A c l r d p B

theorem ne_budget_of_variation (ha : A.Admissible m {c})
    (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hf : |levelSign A c.castSucc| < 1) (hv : HasVariation A c) :
    A.P / A.L ≠ B_m m := by
  intro hmax
  have hρ : 0 < B_m m := (div_pos (A.L_pos.trans_le A.L_le_P) A.L_pos).trans_eq hmax
  have hb : BddAbove (budgetRatios m) := by
    by_contra hn
    exact hρ.ne' (Real.sSup_of_not_bddAbove hn)
  have hc := ha.eligible c (Finset.mem_singleton_self c)
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  obtain ⟨l, r, d, hl, hr, hq, hreal⟩ := hv
  have hℓ := midpointDistance_pos_of_width_eq hc.2.2.1
  apply not_localMax hl hr hq (g.eligible_iff.mp hc).1 hℓ (inv_pos.mpr hρ)
    (outsideVector_add_mark hc) A.L_pos (outsideMean A c) d
  have hnear : ∀ᶠ p in 𝓝 (levelSign A c.castSucc, midpointDistance A c), |p.1| < 1 :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const hf
  filter_upwards [hreal, hnear] with p hp hu
  obtain ⟨B, hB⟩ := hp
  have hadm : B.Admissible m {c} :=
    ⟨by simpa only [Finset.mem_singleton, forall_eq] using hB.1, ha.ordinary, ha.marked⟩
  have hmem : B.P / B.L ∈ budgetRatios m := ⟨n, B, {c}, hadm, rfl⟩
  have hle : B.P / B.L ≤ B_m m := le_csSup hb hmem
  rw [hB.excess_eq hg hu.le, (realizes_self hc hend l r d).excess_eq hg hf.le,
    (div_eq_iff A.L_pos.ne').mp hmax, inv_mul_cancel_left₀ hρ.ne', sub_self,
    sub_nonpos, inv_mul_le_iff₀ hρ]
  exact (div_le_iff₀ B.L_pos).mp hle

theorem isSigned_of_variations (ha : A.Admissible m marks) (hc : marks.card ≤ 1)
    (hmax : A.P / A.L = B_m m) (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hs : ∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
      |A.d j.castSucc.succ| = A.g j.castSucc.succ)
    (hv : ∀ c ∈ marks, |levelSign A c.castSucc| < 1 → HasVariation A c) :
    A.IsSigned := by
  by_contra hn
  obtain ⟨c, rfl, _, hf, _⟩ := exists_fractional_center ha hc hend hg hs hn
  exact ne_budget_of_variation ha hend hg hf (hv c (Finset.mem_singleton_self _) hf) hmax

end DelaunayStretch.MarkReduction
