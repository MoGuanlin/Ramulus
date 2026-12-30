module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension.LocalSweep

open Filter Set Topology
open scoped InnerProductSpace

def ProjectsInside (a b X : Pt) : Prop :=
  0 < ⟪X - a, b - a⟫_ℝ ∧ 0 < ⟪b - X, b - a⟫_ℝ

variable {a b X z : Pt} {γ : ℝ}

theorem projectsInside_combo (hne : a ≠ b) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hz : z = (1 - γ) • a + γ • b) : ProjectsInside a b z := by
  have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [ProjectsInside, hz, show (1 - γ) • a + γ • b - a = γ • (b - a) by module,
    show b - ((1 - γ) • a + γ • b) = (1 - γ) • (b - a) by module,
    real_inner_smul_left, real_inner_smul_left]
  exact ⟨mul_pos hγ.1 hpos, mul_pos (sub_pos.mpr hγ.2) hpos⟩

theorem ProjectsInside.mem_openSegment {n : Pt} (hp : ProjectsInside a b X) (hn : ‖n‖ = 1)
    (ho : ⟪n, b - a⟫_ℝ = 0) (hzero : ⟪n, X - ((1 - γ) • a + γ • b)⟫_ℝ = 0) :
    X ∈ openSegment ℝ a b := by
  have : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hn' : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨ha, hb⟩ := hp
  have hba : b - a ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at ha
    exact lt_irrefl _ ha
  have hx : ⟪n, X - a⟫_ℝ = 0 := by
    rw [show X - a = X - ((1 - γ) • a + γ • b) + γ • (b - a) by module,
      inner_add_right, hzero, real_inner_smul_right, ho, mul_zero, add_zero]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn' hba hx ho)
  have hpos := real_inner_self_pos.mpr hba
  rw [← ht, real_inner_smul_left, mul_pos_iff_of_pos_right hpos] at ha
  have hbt : b - X = (1 - t) • (b - a) := by
    rw [sub_smul, one_smul, ht, sub_sub_sub_cancel_right]
  rw [hbt, real_inner_smul_left, mul_pos_iff_of_pos_right hpos, sub_pos] at hb
  rw [openSegment_eq_image']
  exact ⟨t, ⟨ha, hb⟩, (sub_eq_iff_eq_add'.mp ht.symm).symm⟩

structure Family (A B n : ℝ → Pt) (S : Set ℝ) : Prop where
  first : ContinuousOn A S
  second : ContinuousOn B S
  normal : ContinuousOn n S
  unit : ∀ s ∈ S, ‖n s‖ = 1
  orthogonal : ∀ s ∈ S, ⟪n s, B s - A s⟫_ℝ = 0

def signedDistance (A B n : ℝ → Pt) (γ : ℝ) (X : Pt) (s : ℝ) : ℝ :=
  ⟪n s, X - ((1 - γ) • A s + γ • B s)⟫_ℝ

variable {A B n : ℝ → Pt} {S : Set ℝ} {s : ℝ}

theorem hasDerivWithinAt_signedDistance {v w : Pt} (hA : HasDerivWithinAt A v S s)
    (hB : HasDerivWithinAt B w S s) (hn : ContinuousWithinAt n S s)
    (hz : z = (1 - γ) • A s + γ • B s) :
    HasDerivWithinAt (signedDistance A B n γ z)
      (-((1 - γ) * ⟪v, n s⟫_ℝ + γ * ⟪w, n s⟫_ℝ)) S s := by
  have hd := ((hA.fun_const_smul (1 - γ)).fun_add (hB.fun_const_smul γ)).const_sub z
  have ht := (hn.mono sdiff_subset).tendsto.inner (𝕜 := ℝ)
    (hasDerivWithinAt_iff_tendsto_slope.mp hd)
  rw [inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm v (n s), real_inner_comm w (n s)] at ht
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_module, signedDistance, ← hz, sub_self, inner_zero_right,
    sub_zero, real_inner_smul_right, smul_eq_mul]

theorem continuous_signedDistance_point (A B n : ℝ → Pt) (γ s : ℝ) :
    Continuous (fun X => signedDistance A B n γ X s) :=
  continuous_const.inner (continuous_id.sub continuous_const)

theorem signedDistance_self (hz : z = (1 - γ) • A s + γ • B s) (n : ℝ → Pt) :
    signedDistance A B n γ z s = 0 := by
  rw [signedDistance, ← hz, sub_self, inner_zero_right]

namespace Family

variable (h : Family A B n S)
include h

theorem continuousOn_signedDistance (γ : ℝ) (X : Pt) :
    ContinuousOn (signedDistance A B n γ X) S :=
  h.normal.inner (continuousOn_const.sub ((h.first.const_smul (1 - γ)).add
    (h.second.const_smul γ)))

theorem projection_neighborhood (hs : s ∈ S) (hp : ProjectsInside (A s) (B s) z) :
    ∃ U ∈ 𝓝[S] s, U ⊆ S ∧ ∀ᶠ X in 𝓝 z, ∀ t ∈ U, ProjectsInside (A t) (B t) X := by
  have hfst : ContinuousWithinAt Prod.fst (S ×ˢ univ) (s, z) :=
    continuous_fst.continuousWithinAt
  have hX : ContinuousWithinAt Prod.snd (S ×ˢ univ) (s, z) :=
    continuous_snd.continuousWithinAt
  have hA := (h.first s hs).comp hfst (fun _ hw => hw.1)
  have hB := (h.second s hs).comp hfst (fun _ hw => hw.1)
  have h₁ := ((hX.sub hA).inner (𝕜 := ℝ) (hB.sub hA)).tendsto
  have h₂ := ((hB.sub hX).inner (𝕜 := ℝ) (hB.sub hA)).tendsto
  have hm : {p : ℝ × Pt | ProjectsInside (A p.1) (B p.1) p.2} ∈ 𝓝[S ×ˢ univ] (s, z) :=
    (h₁.eventually_const_lt hp.1).and (h₂.eventually_const_lt hp.2)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhdsWithin_prod_iff.mp hm
  rw [nhdsWithin_univ] at hV
  refine ⟨U ∩ S, inter_mem hU self_mem_nhdsWithin, inter_subset_right, ?_⟩
  exact (eventually_mem_set.mpr hV).mono fun X hX t ht =>
    hUV (show (t, X) ∈ U ×ˢ V from ⟨ht.1, hX⟩)

theorem mem_sweep_of_signs {l r : ℝ} (hlr : l ≤ r) (hI : Icc l r ⊆ S)
    (hp : ∀ t ∈ Icc l r, ProjectsInside (A t) (B t) X)
    (hl : 0 ≤ signedDistance A B n γ X l) (hr : signedDistance A B n γ X r ≤ 0) :
    X ∈ ⋃ t ∈ S, openSegment ℝ (A t) (B t) := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hlr
    ((h.continuousOn_signedDistance γ X).mono hI) (show 0 ∈ Icc _ _ from ⟨hr, hl⟩)
  exact mem_iUnion₂.mpr ⟨t, hI ht,
    (hp t ht).mem_openSegment (h.unit t (hI ht)) (h.orthogonal t (hI ht)) he⟩

variable {L R : ℝ}

theorem left_sweep (hs : S ∈ 𝓝[≤] s) (hne : A s ≠ B s) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hz : z = (1 - γ) • A s + γ • B s)
    (hd : HasDerivWithinAt (signedDistance A B n γ z) L (Iic s) s) (hL : L < 0) :
    ∀ᶠ X in 𝓝 z, ⟪n s, X - z⟫_ℝ ≤ 0 → X ∈ ⋃ t ∈ S, openSegment ℝ (A t) (B t) := by
  obtain ⟨U, hU, hUS, hp⟩ := h.projection_neighborhood (mem_of_mem_nhdsWithin self_mem_Iic hs)
    (projectsInside_combo hne hγ hz)
  obtain ⟨a, ha, haU⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (nhdsWithin_le_of_mem hs hU)
  obtain ⟨l, hl, hsl⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT ha)).and
    (hd.Iio_of_Iic.limsup_slope_le' (lt_irrefl s) hL)).exists
  rw [slope_comm, slope_neg_iff_of_le hl.2.le, signedDistance_self hz n] at hsl
  have hI := (Icc_subset_Icc hl.1 le_rfl).trans haU
  filter_upwards [hp, (continuous_signedDistance_point A B n γ l).tendsto z
    |>.eventually_const_lt hsl] with X hX hpos
  intro hx
  exact h.mem_sweep_of_signs hl.2.le (hI.trans hUS) (fun t ht => hX t (hI ht)) hpos.le
    (by rwa [signedDistance, ← hz])

theorem right_sweep (hs : S ∈ 𝓝[≥] s) (hne : A s ≠ B s) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hz : z = (1 - γ) • A s + γ • B s)
    (hd : HasDerivWithinAt (signedDistance A B n γ z) R (Ici s) s) (hR : R < 0) :
    ∀ᶠ X in 𝓝 z, 0 ≤ ⟪n s, X - z⟫_ℝ → X ∈ ⋃ t ∈ S, openSegment ℝ (A t) (B t) := by
  obtain ⟨U, hU, hUS, hp⟩ := h.projection_neighborhood (mem_of_mem_nhdsWithin self_mem_Ici hs)
    (projectsInside_combo hne hγ hz)
  obtain ⟨b, hb, hbU⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_of_mem hs hU)
  obtain ⟨r, hr, hsr⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    (hd.Ioi_of_Ici.limsup_slope_le' (lt_irrefl s) hR)).exists
  rw [slope_neg_iff_of_le hr.1.le, signedDistance_self hz n] at hsr
  have hI := (Icc_subset_Icc le_rfl hr.2).trans hbU
  filter_upwards [hp, (continuous_signedDistance_point A B n γ r).tendsto z
    |>.eventually_lt_const hsr] with X hX hneg
  intro hx
  exact h.mem_sweep_of_signs hr.1.le (hI.trans hUS) (fun t ht => hX t (hI ht))
    (by rwa [signedDistance, ← hz]) hneg.le

theorem mem_nhds_of_join {C D m : ℝ → Pt} {T : Set ℝ} {t δ : ℝ} (k : Family C D m T)
    (hs : S ∈ 𝓝[≤] s) (ht : T ∈ 𝓝[≥] t) (hn : n s = m t)
    (hab : A s ≠ B s) (hcd : C t ≠ D t) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hz : z = (1 - γ) • A s + γ • B s) (hz' : z = (1 - δ) • C t + δ • D t)
    (hl : HasDerivWithinAt (signedDistance A B n γ z) L (Iic s) s) (hL : L < 0)
    (hr : HasDerivWithinAt (signedDistance C D m δ z) R (Ici t) t) (hR : R < 0) :
    (⋃ u ∈ S, openSegment ℝ (A u) (B u)) ∪ (⋃ u ∈ T, openSegment ℝ (C u) (D u)) ∈ 𝓝 z := by
  filter_upwards [h.left_sweep hs hab hγ hz hl hL, k.right_sweep ht hcd hδ hz' hr hR]
    with X hX hX'
  rcases le_total ⟪n s, X - z⟫_ℝ 0 with hx | hx
  · exact Or.inl (hX hx)
  · exact Or.inr (hX' (hn ▸ hx))

theorem mem_nhds (hs : S ∈ 𝓝 s) (hne : A s ≠ B s) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hz : z = (1 - γ) • A s + γ • B s)
    (hl : HasDerivWithinAt (signedDistance A B n γ z) L (Iic s) s) (hL : L < 0)
    (hr : HasDerivWithinAt (signedDistance A B n γ z) R (Ici s) s) (hR : R < 0) :
    (⋃ t ∈ S, openSegment ℝ (A t) (B t)) ∈ 𝓝 z := by
  simpa only [union_self] using h.mem_nhds_of_join h (mem_nhdsWithin_of_mem_nhds hs)
    (mem_nhdsWithin_of_mem_nhds hs) rfl hne hne hγ hγ hz hz hl hL hr hR

end Family

structure Motion (A B n : ℝ → Pt) (S : Set ℝ) : Prop extends Family A B n S where
  ne : ∀ s ∈ S, A s ≠ B s
  velocity : ∀ s ∈ S, ∃ v w : Pt, HasDerivWithinAt A v S s ∧ HasDerivWithinAt B w S s ∧
    ((0 < ⟪v, n s⟫_ℝ ∧ 0 ≤ ⟪w, n s⟫_ℝ) ∨ (0 ≤ ⟪v, n s⟫_ℝ ∧ 0 < ⟪w, n s⟫_ℝ))

namespace Motion

variable (h : Motion A B n S) {G : Set Pt}
include h

theorem exists_neg_deriv (hs : s ∈ S) (hz : z ∈ openSegment ℝ (A s) (B s)) :
    ∃ γ ∈ Ioo (0 : ℝ) 1, z = (1 - γ) • A s + γ • B s ∧
      ∃ d < 0, HasDerivWithinAt (signedDistance A B n γ z) d S s := by
  rw [openSegment_eq_image] at hz
  obtain ⟨γ, hγ, he⟩ := hz
  obtain ⟨v, w, hv, hw, hp⟩ := h.velocity s hs
  refine ⟨γ, hγ, he.symm, _, neg_lt_zero.mpr ?_,
    hasDerivWithinAt_signedDistance hv hw (h.normal s hs) he.symm⟩
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hγ.2) h₁) (mul_nonneg hγ.1.le h₂)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hγ.2).le h₁) (mul_pos hγ.1 h₂)

theorem openSegment_subset_interior (hs : S ∈ 𝓝 s)
    (hG : ∀ u ∈ S, openSegment ℝ (A u) (B u) ⊆ G) :
    openSegment ℝ (A s) (B s) ⊆ interior G := by
  intro z hz
  have hs' := mem_of_mem_nhds hs
  obtain ⟨γ, hγ, he, d, hd, hder⟩ := h.exists_neg_deriv hs' hz
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (h.toFamily.mem_nhds hs (h.ne s hs') hγ he
    (hder.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)) hd
    (hder.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)) hd) (iUnion₂_subset hG)

theorem openSegment_subset_interior_of_join {C D m : ℝ → Pt} {T : Set ℝ} {t : ℝ}
    (k : Motion C D m T) (hs : S ∈ 𝓝[≤] s) (ht : T ∈ 𝓝[≥] t) (hn : n s = m t)
    (he : openSegment ℝ (A s) (B s) = openSegment ℝ (C t) (D t))
    (hG : ∀ u ∈ S, openSegment ℝ (A u) (B u) ⊆ G)
    (hG' : ∀ u ∈ T, openSegment ℝ (C u) (D u) ⊆ G) :
    openSegment ℝ (A s) (B s) ⊆ interior G := by
  intro z hz
  have hs' := mem_of_mem_nhdsWithin self_mem_Iic hs
  have ht' := mem_of_mem_nhdsWithin self_mem_Ici ht
  obtain ⟨γ, hγ, hz₁, L, hL, hl⟩ := h.exists_neg_deriv hs' hz
  obtain ⟨δ, hδ, hz₂, R, hR, hr⟩ := k.exists_neg_deriv ht' (he ▸ hz)
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (h.toFamily.mem_nhds_of_join k.toFamily hs ht hn (h.ne s hs')
    (k.ne t ht') hγ hδ hz₁ hz₂ (hl.mono_of_mem_nhdsWithin hs) hL
    (hr.mono_of_mem_nhdsWithin ht) hR) (union_subset (iUnion₂_subset hG) (iUnion₂_subset hG'))

end Motion
end DelaunayChains.LabelExtension.LocalSweep
