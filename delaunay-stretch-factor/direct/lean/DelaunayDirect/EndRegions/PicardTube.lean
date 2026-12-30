module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Dynamics.FixedPoints.Topology

@[expose] public section

noncomputable section
namespace DelaunayDirect.EndRegions

open Function Metric ODE Set Topology
open scoped NNReal

structure IsPicardTube (f : ℝ → ℝ → ℝ) (a b m R B K : ℝ) : Prop where
  ordered : a ≤ b
  bound_nonneg : 0 ≤ B
  lip_nonneg : 0 ≤ K
  continuous : ContinuousOn (uncurry f) (Icc a b ×ˢ closedBall m R)
  bound : ∀ r ∈ Icc a b, ∀ v ∈ closedBall m R, |f r v| ≤ B
  lip : ∀ r ∈ Icc a b, ∀ v ∈ closedBall m R, ∀ w ∈ closedBall m R,
    dist (f r v) (f r w) ≤ K * dist v w
  short : K * (b - a) < 1

namespace IsPicardTube

variable {f : ℝ → ℝ → ℝ} {a b m R B K x r : ℝ} {U V : ℝ → ℝ}
  (h : IsPicardTube f a b m R B K)

include h

lemma entry_mem (hx : dist x m + B * (b - a) < R) : x ∈ closedBall m R :=
  mem_closedBall.mpr
    ((le_add_of_nonneg_right (mul_nonneg h.bound_nonneg (sub_nonneg.mpr h.ordered))).trans hx.le)

lemma picard_displacement (hr : r ∈ Icc a b) (hU : MapsTo U (Icc a r) (closedBall m R)) :
    dist (picard f a x U r) x ≤ B * (r - a) := by
  rw [picard_apply, dist_eq_norm, add_sub_cancel_left, ← abs_of_nonneg (sub_nonneg.mpr hr.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' : t ∈ Icc a r := by
    simpa only [uIcc_of_le hr.1] using uIoc_subset_uIcc ht
  exact (Real.norm_eq_abs _).trans_le (h.bound t ⟨ht'.1, ht'.2.trans hr.2⟩ _ (hU ht'))

lemma picard_mem (hx : dist x m + B * (b - a) < R)
    (hr : r ∈ Icc a b) (hU : MapsTo U (Icc a r) (closedBall m R)) :
    picard f a x U r ∈ ball m R := by
  have hd := h.picard_displacement (x := x) hr hU
  apply (dist_triangle (picard f a x U r) x m).trans_lt
  rw [add_comm]
  exact lt_of_le_of_lt (add_le_add le_rfl (hd.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) h.bound_nonneg))) hx

lemma picard_dist_le {D : ℝ} (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU : MapsTo U (Icc a b) (closedBall m R)) (hV : MapsTo V (Icc a b) (closedBall m R))
    (hD : ∀ t ∈ Icc a b, dist (U t) (V t) ≤ D) (hr : r ∈ Icc a b) :
    dist (picard f a x U r) (picard f a x V r) ≤ K * (b - a) * D := by
  have hs := uIcc_subset_Icc (left_mem_Icc.mpr h.ordered) hr
  have hu := (continuousOn_comp h.continuous hUc hU).mono hs
  have hv := (continuousOn_comp h.continuous hVc hV).mono hs
  rw [picard_apply, picard_apply, dist_eq_norm, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hu.intervalIntegrable hv.intervalIntegrable]
  have hD₀ := dist_nonneg.trans (hD r hr)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * D) ?_).trans ?_
  · intro t ht
    have ht' := hs (uIoc_subset_uIcc ht)
    rw [← dist_eq_norm]
    exact (h.lip t ht' _ (hU ht') _ (hV ht')).trans
      (mul_le_mul_of_nonneg_left (hD t ht') h.lip_nonneg)
  rw [abs_of_nonneg (sub_nonneg.mpr hr.1), mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) h.lip_nonneg) hD₀

variable (u : C(Icc a b, closedBall m R))

def path (t : ℝ) : ℝ := u (projIcc a b h.ordered t)

lemma path_continuous : Continuous (h.path u) :=
  continuous_subtypeVal.comp (u.continuous.comp continuous_projIcc)

lemma path_mem : MapsTo (h.path u) (Icc a b) (closedBall m R) :=
  fun _ _ => (u _).property

lemma picard_deriv (x : ℝ) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (picard f a x (h.path u)) (f r (h.path u r)) (Icc a b) r :=
  hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr h.ordered) h.continuous
    (h.path_continuous u).continuousOn (fun _ ht => h.path_mem u ht) x hr

def next (hx : dist x m + B * (b - a) < R) (u : C(Icc a b, closedBall m R)) :
    C(Icc a b, closedBall m R) := by
  have hc : ContinuousOn (picard f a x (h.path u)) (Icc a b) :=
    fun _ ht => (h.picard_deriv u x ht).continuousWithinAt
  have hm (t : Icc a b) : picard f a x (h.path u) t ∈ closedBall m R :=
    ball_subset_closedBall (h.picard_mem hx t.property
      ((h.path_mem u).mono_left (Icc_subset_Icc le_rfl t.property.2)))
  exact ⟨_, hc.domRestrict.subtype_mk hm⟩

theorem contracting (hx : dist x m + B * (b - a) < R) :
    ContractingWith (⟨K * (b - a), mul_nonneg h.lip_nonneg (sub_nonneg.mpr h.ordered)⟩ : ℝ≥0)
      (h.next hx) := by
  refine ⟨h.short, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  refine (ContinuousMap.dist_le (mul_nonneg
    (mul_nonneg h.lip_nonneg (sub_nonneg.mpr h.ordered)) dist_nonneg)).mpr ?_
  intro t
  exact h.picard_dist_le (h.path_continuous u).continuousOn (h.path_continuous v).continuousOn
    (h.path_mem u) (h.path_mem v) (fun s _ => ContinuousMap.dist_apply_le_dist
      (f := u) (g := v) (projIcc a b h.ordered s)) t.property

lemma summable_successive (hx : dist x m + B * (b - a) < R) :
    Summable (fun n : ℕ => dist ((h.next hx)^[n] u) ((h.next hx)^[n + 1] u)) := by
  have hs := summable_geometric_of_lt_one
    (mul_nonneg h.lip_nonneg (sub_nonneg.mpr h.ordered)) h.short
  exact (hs.mul_left (dist u (h.next hx u))).of_nonneg_of_le (fun _ => dist_nonneg)
    ((h.contracting hx).toLipschitzWith.dist_iterate_succ_le_geometric u)

theorem exists_solution (hx : dist x m + B * (b - a) < R) :
    ∃ V : ℝ → ℝ, V a = x ∧ IsIntegralCurveOn V f (Icc a b) ∧
      EqOn V (picard f a x V) (Icc a b) := by
  let u₀ : C(Icc a b, closedBall m R) := ContinuousMap.const _ ⟨x, h.entry_mem hx⟩
  obtain ⟨u, hlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun n => (h.next hx)^[n] u₀) (h.summable_successive u₀ hx))
  have hu := isFixedPt_of_tendsto_iterate hlim
    (h.contracting hx).toLipschitzWith.continuous.continuousAt
  have he : EqOn (h.path u) (picard f a x (h.path u)) (Icc a b) := by
    intro t ht
    unfold path
    rw [projIcc_of_mem h.ordered ht]
    exact congrArg (fun v : C(Icc a b, closedBall m R) => (v ⟨t, ht⟩ : ℝ)) hu.eq.symm
  refine ⟨h.path u, (he (left_mem_Icc.mpr h.ordered)).trans picard_apply₀, ?_, he⟩
  exact fun _ ht => (h.picard_deriv u x ht).congr_of_mem (fun _ hs => he hs) ht

lemma eq_picard (hV : IsIntegralCurveOn V f (Icc a b)) (hr : r ∈ Icc a b)
    (hm : MapsTo V (Icc a r) (closedBall m R)) :
    V r = picard f a (V a) V r := by
  have hs := uIcc_subset_Icc (left_mem_Icc.mpr h.ordered) hr
  exact (picard_eq_of_hasDerivAt (h.continuous.mono (prod_subset_prod_left hs))
    (hV.mono hs) (by rwa [uIcc_of_le hr.1])).symm

theorem solution_mem (hV : IsIntegralCurveOn V f (Icc a b))
    (hx : dist (V a) m + B * (b - a) < R) : MapsTo V (Icc a b) (ball m R) := by
  have inside (t : ℝ) (ht : t ∈ Icc a b) (hm : MapsTo V (Icc a t) (closedBall m R)) :
      V t ∈ ball m R := by
    rw [h.eq_picard hV ht hm]
    exact h.picard_mem hx ht hm
  have hclosed : IsClosed (V ⁻¹' closedBall m R ∩ Icc a b) := by
    rw [inter_comm]
    exact hV.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hm : Icc a b ⊆ V ⁻¹' closedBall m R := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (h.entry_mem hx)
    intro t ht hsub
    have ht' := Ico_subset_Icc_self ht
    exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht)
      (hV.continuousWithinAt ht' (closedBall_mem_nhds_of_mem (inside t ht' hsub)))
  exact fun t ht => inside t ht (fun _ hs => hm ⟨hs.1, hs.2.trans ht.2⟩)

theorem solution_displacement (hV : IsIntegralCurveOn V f (Icc a b))
    (hx : dist (V a) m + B * (b - a) < R) (hr : r ∈ Icc a b) :
    dist (V r) (V a) ≤ B * (r - a) := by
  have hm : MapsTo V (Icc a r) (closedBall m R) :=
    fun _ hs => ball_subset_closedBall (h.solution_mem hV hx ⟨hs.1, hs.2.trans hr.2⟩)
  rw [h.eq_picard hV hr hm]
  exact h.picard_displacement hr hm

theorem solution_dist_le {ε : ℝ} (hU : IsIntegralCurveOn U f (Icc a b))
    (hx : dist (U a) m + B * (b - a) < R) (hc : ContinuousOn V (Icc a b))
    (hm : MapsTo V (Icc a b) (closedBall m R))
    (he : ∀ t ∈ Icc a b, dist (picard f a (U a) V t) (V t) ≤ ε)
    (hr : r ∈ Icc a b) : dist (U r) (V r) ≤ ε / (1 - K * (b - a)) := by
  have hdcont : ContinuousOn (fun t => dist (U t) (V t)) (Icc a b) :=
    continuous_dist.comp_continuousOn (hU.continuousOn.prodMk hc)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hdcont
  have hu := (h.solution_mem hU hx).mono_right ball_subset_closedBall
  have hp := h.picard_dist_le (x := U a) hU.continuousOn hc hu hm
    (fun _ hs => hmax hs) ht
  rw [← h.eq_picard hU ht (hu.mono_left (Icc_subset_Icc le_rfl ht.2))] at hp
  have hd := (dist_triangle (U t) (picard f a (U a) V t) (V t)).trans (add_le_add hp (he t ht))
  refine (hmax hr).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr h.short)]
  linarith only [hd]

theorem unique (hU : IsIntegralCurveOn U f (Icc a b)) (hV : IsIntegralCurveOn V f (Icc a b))
    (hx : dist (U a) m + B * (b - a) < R) (he : U a = V a) : EqOn U V (Icc a b) := by
  have hm := (h.solution_mem hV (he ▸ hx)).mono_right ball_subset_closedBall
  intro r hr
  have hd := h.solution_dist_le (ε := 0) hU hx hV.continuousOn hm (fun t ht => by
    rw [he, ← h.eq_picard hV ht (hm.mono_left (Icc_subset_Icc le_rfl ht.2)), dist_self]) hr
  simpa using hd

end IsPicardTube
end DelaunayDirect.EndRegions
