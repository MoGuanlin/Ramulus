module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped InnerProductSpace NNReal Topology

structure RegularArc where
  a : ℝ
  b : ℝ
  point : ℝ → Pt
  velocity : ℝ → Pt
  hasDeriv : ∀ u ∈ Icc a b, HasDerivWithinAt point (velocity u) (Icc a b) u
  continuous_velocity : ContinuousOn velocity (Icc a b)
  regular : ∀ u ∈ Icc a b, velocity u ≠ 0

namespace RegularArc

variable (A : RegularArc) {F Fe : Pt → ℝ} {s t : ℝ} {ξ : ℝ≥0}

def points : Set Pt := A.point '' Icc A.a A.b

theorem compact_points : IsCompact A.points :=
  isCompact_Icc.image_of_continuousOn (HasDerivWithinAt.continuousOn A.hasDeriv)

def LabelBound (F : Pt → ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → Icc s t ⊆ Icc A.a A.b →
    |F (A.point t) - F (A.point s)| ≤ ∫ u in s..t, ‖A.velocity u‖

private theorem integral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f v : ℝ → E}
    (hd : ∀ u ∈ Icc A.a A.b, HasDerivWithinAt f (v u) (Icc A.a A.b) u)
    (hc : ContinuousOn v (Icc A.a A.b)) (hst : s ≤ t) (hsub : Icc s t ⊆ Icc A.a A.b) :
    (∫ u in s..t, v u) = f t - f s := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((HasDerivWithinAt.continuousOn hd).mono hsub) ?_ ((hc.mono hsub).intervalIntegrable_of_Icc hst)
  intro u hu
  exact (hd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hu.1 hu.2) hsub)

theorem labelBound_of_speed {v : ℝ → ℝ}
    (hd : ∀ u ∈ Icc A.a A.b, HasDerivWithinAt (F ∘ A.point) (v u) (Icc A.a A.b) u)
    (hc : ContinuousOn v (Icc A.a A.b)) (hv : ∀ u ∈ Icc A.a A.b, |v u| ≤ ‖A.velocity u‖) :
    A.LabelBound F := by
  intro s t hst hsub
  calc
    |F (A.point t) - F (A.point s)| = |∫ u in s..t, v u| := by
      rw [A.integral_deriv hd hc hst hsub, Function.comp_apply, Function.comp_apply]
    _ ≤ ∫ u in s..t, |v u| := intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ u in s..t, ‖A.velocity u‖ := intervalIntegral.integral_mono_on hst
      ((hc.mono hsub).abs.intervalIntegrable_of_Icc hst)
      ((A.continuous_velocity.mono hsub).norm.intervalIntegrable_of_Icc hst)
      (fun u hu => hv u (hsub hu))

theorem LabelBound.congr {A : RegularArc} (h : A.LabelBound F) (he : EqOn Fe F A.points) :
    A.LabelBound Fe := by
  intro s t hst hsub
  rw [he (mem_image_of_mem _ (hsub (right_mem_Icc.mpr hst))),
    he (mem_image_of_mem _ (hsub (left_mem_Icc.mpr hst)))]
  exact h hst hsub

def tangent (u : ℝ) : Pt := NormedSpace.normalize (A.velocity u)

theorem norm_tangent (ht : t ∈ Icc A.a A.b) : ‖A.tangent t‖ = 1 :=
  NormedSpace.norm_normalize (A.regular t ht)

theorem continuous_tangent : ContinuousOn A.tangent (Icc A.a A.b) :=
  (A.continuous_velocity.norm.inv₀ fun u hu => norm_ne_zero_iff.mpr (A.regular u hu)).smul
    A.continuous_velocity

theorem exists_projection_interval (hξ : 0 < ξ) (ht : t ∈ Icc A.a A.b) :
    ∃ I ∈ 𝓝[Icc A.a A.b] t, (∃ r s, I = Icc r s) ∧ I ⊆ Icc A.a A.b ∧
      ∀ u ∈ I, 1 / (1 + (ξ : ℝ)) ≤ ⟪A.tangent t, A.tangent u⟫_ℝ := by
  have hlt : 1 / (1 + (ξ : ℝ)) < ⟪A.tangent t, A.tangent t⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, A.norm_tangent ht, one_pow]
    exact (div_lt_one (add_pos_of_pos_of_nonneg one_pos ξ.coe_nonneg)).mpr
      (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hξ))
  have hc : ContinuousOn (fun u => ⟪A.tangent t, A.tangent u⟫_ℝ) (Icc A.a A.b) :=
    continuousOn_const.inner A.continuous_tangent
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hc t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds hlt))
  obtain ⟨r, s, _, hJ, hJV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  refine ⟨Icc A.a A.b ∩ Icc r s, inter_mem_nhdsWithin _ hJ, ⟨_, _, Icc_inter_Icc⟩,
    inter_subset_left, fun u hu => ?_⟩
  exact le_of_lt (hsub ⟨hJV hu.2, hu.1⟩)

theorem arclength_le_chord {d : Pt} (hd : ‖d‖ = 1)
    (hst : s ≤ t) (hsub : Icc s t ⊆ Icc A.a A.b)
    (hproj : ∀ u ∈ Icc s t, 1 / (1 + (ξ : ℝ)) ≤ ⟪d, A.tangent u⟫_ℝ) :
    (∫ u in s..t, ‖A.velocity u‖) ≤ (1 + (ξ : ℝ)) * dist (A.point t) (A.point s) := by
  have hc := A.continuous_velocity.mono hsub
  have hp : ContinuousOn (fun u => ⟪d, A.velocity u⟫_ℝ) (Icc s t) :=
    continuousOn_const.inner hc
  apply (div_le_iff₀' (add_pos_of_pos_of_nonneg one_pos ξ.coe_nonneg)).mp
  rw [← one_div_mul_eq_div, ← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ u in s..t, ⟪d, A.velocity u⟫_ℝ := by
      refine intervalIntegral.integral_mono_on hst ((hc.norm.const_mul _).intervalIntegrable_of_Icc hst)
        (hp.intervalIntegrable_of_Icc hst) fun u hu => ?_
      refine (mul_le_mul_of_nonneg_right (hproj u hu) (norm_nonneg _)).trans_eq ?_
      rw [mul_comm, ← real_inner_smul_right, tangent, NormedSpace.norm_smul_normalize]
    _ = ⟪d, ∫ u in s..t, A.velocity u⟫_ℝ :=
      (innerSL ℝ d).intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc hst)
    _ = ⟪d, A.point t - A.point s⟫_ℝ := by
      rw [A.integral_deriv A.hasDeriv A.continuous_velocity hst hsub]
    _ ≤ dist (A.point t) (A.point s) := by
      simpa only [hd, one_mul, dist_eq_norm] using real_inner_le_norm d (A.point t - A.point s)

theorem lipschitzOn_subarc (hF : A.LabelBound F) {r s : ℝ} (hsub : Icc r s ⊆ Icc A.a A.b)
    {d : Pt} (hd : ‖d‖ = 1) (hproj : ∀ u ∈ Icc r s, 1 / (1 + (ξ : ℝ)) ≤ ⟪d, A.tangent u⟫_ℝ) :
    LipschitzOnWith (1 + ξ) F (A.point '' Icc r s) := by
  have bound {u v : ℝ} (hu : u ∈ Icc r s) (hv : v ∈ Icc r s) (huv : u ≤ v) :
      dist (F (A.point v)) (F (A.point u)) ≤ ↑(1 + ξ) * dist (A.point v) (A.point u) := by
    have hi : Icc u v ⊆ Icc r s := Icc_subset_Icc hu.1 hv.2
    rw [Real.dist_eq, NNReal.coe_add, NNReal.coe_one]
    exact (hF huv (hi.trans hsub)).trans
      (A.arclength_le_chord hd huv (hi.trans hsub) fun w hw => hproj w (hi hw))
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
  rcases le_total u v with h | h
  · exact bound hu hv h
  · rw [dist_comm, dist_comm (A.point v)]
    exact bound hv hu h

theorem finite_projection_cover (hξ : 0 < ξ) :
    ∃ 𝒥 : Set (Set ℝ), 𝒥.Finite ∧ Icc A.a A.b = ⋃₀ 𝒥 ∧
      ∀ I ∈ 𝒥, (∃ r s, I = Icc r s) ∧ I ⊆ Icc A.a A.b ∧
        ∃ d : Pt, ‖d‖ = 1 ∧ ∀ u ∈ I, 1 / (1 + (ξ : ℝ)) ≤ ⟪d, A.tangent u⟫_ℝ := by
  choose! I hn hcc hsub hp using fun t (ht : t ∈ Icc A.a A.b) =>
    A.exists_projection_interval hξ ht
  obtain ⟨S, hS, hcov⟩ := isCompact_Icc.elim_nhdsWithin_subcover I hn
  refine ⟨_, S.finite_toSet.image I, ?_, ?_⟩
  · apply Subset.antisymm
    · rw [sUnion_image]
      exact hcov
    · apply sUnion_subset
      rintro _ ⟨t, ht, rfl⟩
      exact hsub t (hS t ht)
  · rintro _ ⟨t, ht, rfl⟩
    have h := hS t ht
    exact ⟨hcc t h, hsub t h, A.tangent t, A.norm_tangent h, hp t h⟩

theorem finite_subarc_cover (hF : A.LabelBound F) (hξ : 0 < ξ) :
    ∃ 𝒰 : Set (Set Pt), 𝒰.Finite ∧ A.points = ⋃₀ 𝒰 ∧
      ∀ U ∈ 𝒰, (∃ r s, Icc r s ⊆ Icc A.a A.b ∧ U = A.point '' Icc r s) ∧
        LipschitzOnWith (1 + ξ) F U := by
  obtain ⟨𝒥, hf, hcov, hI⟩ := A.finite_projection_cover hξ
  refine ⟨_, hf.image (image A.point), ?_, ?_⟩
  · rw [points, hcov, image_sUnion]
  · rintro _ ⟨I, hi, rfl⟩
    obtain ⟨⟨r, s, rfl⟩, hsub, d, hd, hp⟩ := hI I hi
    exact ⟨⟨r, s, hsub, rfl⟩, A.lipschitzOn_subarc hF hsub hd hp⟩

end RegularArc

end DelaunayChains.MeshLimit
