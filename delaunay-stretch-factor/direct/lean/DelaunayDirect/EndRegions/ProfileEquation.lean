import DelaunayDirect.EndRegions.ProfileDerivatives
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology
open scoped ContDiff

variable {a c r z : ℝ} {I J : Set ℝ} {V : ℝ → ℝ} {U : ℝ → ℝ → ℝ}

def profileVpp (c r v : ℝ) :=
  profileHr c r (odeP c r v) + profileHv (odeP c r v) * odeRHS c r v

lemma profile_slope_hasDerivWithinAt (hd : HasDerivWithinAt V (odeRHS c r (V r)) J r)
    (hv : 0 < V r) (hb : 1 < c * sin r) :
    HasDerivWithinAt (fun x => odeRHS c x (V x)) (profileVpp c r (V r)) J r := by
  simpa [profileVpp, add_comm] using odeRHS_hasDerivWithinAt_along
    (hasDerivWithinAt_const r J c) (hasDerivWithinAt_id r J) hd hv hb

theorem profile_second_within (hV : ∀ x ∈ J, HasDerivWithinAt V (odeRHS c x (V x)) J x)
    (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J) (hv : 0 < V r) (hb : 1 < c * sin r) :
    HasDerivWithinAt (derivWithin V J) (profileVpp c r (V r)) J r :=
  (profile_slope_hasDerivWithinAt (hV r hr) hv hb).congr_of_mem
    (fun x hx => (hV x hx).derivWithin (hJ x hx)) hr

lemma regularODE_slope_hasDerivWithinAt (hV : IsRegularODE a c J V) (hr : r ∈ J)
    (hb : 1 < c * sin r) :
    HasDerivWithinAt (fun x => odeRHS c x (V x)) (profileVpp c r (V r)) J r :=
  profile_slope_hasDerivWithinAt (hV.2 r hr).2 (hV.2 r hr).1 hb

theorem regularODE_second_within (hV : IsRegularODE a c J V) (hJ : UniqueDiffOn ℝ J)
    (hr : r ∈ J) (hb : 1 < c * sin r) :
    HasDerivWithinAt (derivWithin V J) (profileVpp c r (V r)) J r :=
  profile_second_within (fun x hx => (hV.2 x hx).2) hJ hr (hV.2 r hr).1 hb

theorem regularODE_second (hV : IsRegularODE a c J V) (hr : J ∈ 𝓝 r) (hb : 1 < c * sin r) :
    HasDerivAt (deriv V) (profileVpp c r (V r)) r := by
  have h := regularODE_slope_hasDerivWithinAt hV (mem_of_mem_nhds hr) hb
  apply (h.hasDerivAt hr).congr_of_eventuallyEq
  filter_upwards [eventually_mem_nhds_iff.mpr hr] with x hx
  exact ((hV.2 x (mem_of_mem_nhds hx)).2.hasDerivAt hx).deriv

def profileZp (c r v z : ℝ) :=
  profileHv (odeP c r v) * z + profileHc r (odeP c r v)

lemma regularODE_initial_level (hU : ∀ d ∈ I, IsRegularODE a d J (U d)) (hc : c ∈ I) :
    HasDerivWithinAt (fun d => U d (r0_of a)) (cos (r0_of a)) I c := by
  have h := ((hasDerivWithinAt_id c I).mul_const (cos (r0_of a))).sub_const 1
  exact (h.congr_deriv (one_mul _)).congr_of_mem (fun d hd => (hU d hd).1) hc

lemma odeRHS_hasDerivWithinAt_level (hZ : HasDerivWithinAt (fun d => U d r) z I c)
    (hv : 0 < U c r) (hb : 1 < c * sin r) :
    HasDerivWithinAt (fun d => odeRHS d r (U d r)) (profileZp c r (U c r) z) I c := by
  simpa [profileZp] using odeRHS_hasDerivWithinAt_along
    (hasDerivWithinAt_id c I) (hasDerivWithinAt_const c I r) hZ hv hb

theorem regularODE_slope_level (hU : ∀ d ∈ I, IsRegularODE a d J (U d))
    (hc : c ∈ I) (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J) (hb : 1 < c * sin r)
    (hZ : HasDerivWithinAt (fun d => U d r) z I c) :
    HasDerivWithinAt (fun d => derivWithin (U d) J r) (profileZp c r (U c r) z) I c :=
  (odeRHS_hasDerivWithinAt_level hZ ((hU c hc).2 r hr).1 hb).congr_of_mem
    (fun d hd => ((hU d hd).2 r hr).2.derivWithin (hJ r hr)) hc

theorem profile_contDiffOn_of_ode
    (hV : ∀ x ∈ J, 0 < V x ∧ HasDerivWithinAt V (odeRHS c x (V x)) J x)
    (hJ : UniqueDiffOn ℝ J)
    (hb : ∀ x ∈ J, 1 < c * sin x) : ContDiffOn ℝ ∞ V J := by
  have hd : DifferentiableOn ℝ V J := fun x hx => (hV x hx).2.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hJ]
    refine ⟨hd, by simp, ?_⟩
    have hs : ContDiffOn ℝ n (fun x => odeRHS c x (V x)) J := by
      intro x hx
      have h := (odeRHS_contDiffAt (hV x hx).1 (hb x hx)).of_le (m := n) (by simp)
      have hg : ContDiffWithinAt ℝ n (fun y => (c, y, V y)) J x :=
        contDiffWithinAt_const.prodMk (contDiffWithinAt_id.prodMk (ih x hx))
      exact h.comp_contDiffWithinAt (f := fun y => (c, y, V y)) x hg
    exact hs.congr fun x hx => (hV x hx).2.derivWithin (hJ x hx)

theorem regularODE_contDiffOn (hV : IsRegularODE a c J V) (hJ : UniqueDiffOn ℝ J)
    (hb : ∀ x ∈ J, 1 < c * sin x) : ContDiffOn ℝ ∞ V J :=
  profile_contDiffOn_of_ode hV.2 hJ hb

theorem regularODE_angle_contDiffOn (hV : IsRegularODE a c J V) (hJ : UniqueDiffOn ℝ J)
    (hb : ∀ x ∈ J, 1 < c * sin x) :
    ContDiffOn ℝ ∞ (fun x => odeAngle c x (V x)) J := by
  have hs := regularODE_contDiffOn hV hJ hb
  intro x hx
  have hg : ContDiffWithinAt ℝ ∞ (fun y => (c, y, V y)) J x :=
    contDiffWithinAt_const.prodMk (contDiffWithinAt_id.prodMk (hs x hx))
  exact (odeAngle_contDiffAt (hV.2 x hx).1 (hb x hx)).comp_contDiffWithinAt
    (f := fun y => (c, y, V y)) x hg

lemma profile_b_lower (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (hr : r ∈ Icc (r0_of a) (204 / 100 + 1 / 1024)) : 1.1 < c * sin r := by
  have hl : -(π / 2) ≤ π / 2 - a := by linarith [ha.2.1, pi_gt_three]
  have hs : a ≤ sin r := by
    have he : sin (π / 2 - a) = a := (sin_pi_div_two_sub a).trans ha.2.2
    rw [← he]
    rcases le_total r (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two hl h hr.1
    rw [← sin_pi_sub r]
    exact sin_le_sin_of_le_of_le_pi_div_two hl (by linarith)
      (by linarith [hr.2, ha.1, pi_gt_three])
  have hsin := ha.1.trans_le hs
  have hcl : 1.59 < c := by linarith [hc.1]
  exact lt_trans (by linarith only [hsin])
    (mul_lt_mul_of_pos_right hcl (by linarith only [hsin] : 0 < sin r))

theorem regularODE_domExt_smooth (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (hV : IsRegularODE a c (domExt a) V) :
    ContDiffOn ℝ ∞ V (domExt a) ∧
    ContDiffOn ℝ ∞ (fun x => odeAngle c x (V x)) (domExt a) ∧
    ∀ x ∈ domExt a, ∀ j, j ∈ Ioo 0 P_pi2 ∧ IsMinOn (odeObj c x (V x)) (Ioo 0 P_pi2) j ↔
      j = odeAngle c x (V x) := by
  have hJ : UniqueDiffOn ℝ (domExt a) := by
    apply uniqueDiffOn_Icc
    unfold P_pi2
    linarith [pi_lt_four, ha.1]
  have hb (x : ℝ) (hx : x ∈ domExt a) : 1 < c * sin x :=
    lt_trans (by norm_num : (1 : ℝ) < 1.1)
      (profile_b_lower ha hc ⟨hx.1, hx.2.trans (by norm_num)⟩)
  refine ⟨regularODE_contDiffOn hV hJ hb, regularODE_angle_contDiffOn hV hJ hb, ?_⟩
  intro x hx j
  have hv := (hV.2 x hx).1
  have hm := odeAngle_spec hv (hb x hx)
  exact ⟨fun h => (odeObj_existsUnique_min hv (hb x hx)).unique h hm, fun he => he.symm ▸ hm⟩

theorem regularODE_core_differentiable (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (hV : IsRegularODE a c (domExt a) V) :
    DifferentiableOn ℝ V (Ioo (r0_of a) (135 / 100)) ∧
    DifferentiableOn ℝ (deriv V) (Ioo (r0_of a) (135 / 100)) := by
  have hs : Ioo (r0_of a) (135 / 100) ⊆ domExt a :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))
  have hd := (regularODE_domExt_smooth ha hc hV).1.mono hs
  exact ⟨hd.differentiableOn (by simp),
    (hd.deriv_of_isOpen isOpen_Ioo (m := ∞) le_rfl).differentiableOn (by simp)⟩

end DelaunayDirect.EndRegions
