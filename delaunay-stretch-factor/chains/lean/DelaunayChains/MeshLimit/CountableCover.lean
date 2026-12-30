module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped NNReal Topology

variable {x y a b : ℝ} {f : ℝ → ℝ} {𝒰 : Set (Set ℝ)}

theorem exists_strictMono_firstVisits (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y)) :
    ∃ τ : Ioo (f x) (f y) → ℝ, StrictMono τ ∧
      ∀ r, IsLeast (Icc x y ∩ f ⁻¹' {r.val}) (τ r) := by
  have first (r : Ioo (f x) (f y)) : ∃ t, IsLeast (Icc x y ∩ f ⁻¹' {r.val}) t := by
    have hc := hf.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := r.val))
    apply (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isLeast
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hxy hf (Ioo_subset_Icc_self r.property)
    exact ⟨t, ht, he⟩
  choose τ hτ using first
  refine ⟨τ, ?_, hτ⟩
  intro r s hrs
  have hs := (hτ s).1.1
  have hval (u) : f (τ u) = u.val := (hτ u).1.2
  have hr : r.val ∈ Icc (f x) (f (τ s)) := by
    rw [hval]
    exact ⟨r.property.1.le, hrs.le⟩
  have sub : Icc x (τ s) ⊆ Icc x y := Icc_subset_Icc le_rfl hs.2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs.1 (hf.mono sub) hr
  refine lt_of_le_of_ne (((hτ r).2 ⟨sub ht, he⟩).trans ht.2) ?_
  exact fun h => hrs.ne (Subtype.ext ((hval r).symm.trans ((congrArg f h).trans (hval s))))

theorem antitoneOn_of_countable_cover (hf : ContinuousOn f (Icc a b))
    (hc : 𝒰.Countable) (hcover : Icc a b ⊆ ⋃₀ 𝒰) (hanti : ∀ s ∈ 𝒰, AntitoneOn f s) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨τ, hmono, hτ⟩ := exists_strictMono_firstVisits hxy (hf.mono sub)
  have covered (r) : ∃ s : 𝒰, τ r ∈ s.val := by
    obtain ⟨s, hs, ht⟩ := mem_sUnion.mp (hcover (sub (hτ r).1.1))
    exact ⟨⟨s, hs⟩, ht⟩
  choose U hU using covered
  have separate {r s} (hrs : r < s) : U r ≠ U s := by
    intro he
    have h := hanti _ (U s).property (show τ r ∈ (U s).val from he ▸ hU r)
      (hU s) (hmono hrs).le
    have hval (u) : f (τ u) = u.val := (hτ u).1.2
    rw [hval, hval] at h
    exact hrs.not_ge h
  have hinj : Function.Injective U := by
    intro r s he
    exact le_antisymm (le_of_not_gt fun h => separate h he.symm)
      (le_of_not_gt fun h => separate h he)
  have := hc.to_subtype
  exact Cardinal.Real.Ioo_countable_iff.mp hinj.countable

private theorem antitoneOn_sub_linear {c : ℝ≥0} (hf : ContinuousOn f (Icc a b))
    (hc : 𝒰.Countable) (hcover : Icc a b ⊆ ⋃₀ 𝒰)
    (hlip : ∀ s ∈ 𝒰, LipschitzOnWith c f s) :
    AntitoneOn (fun t => f t - c * t) (Icc a b) := by
  apply antitoneOn_of_countable_cover
    (hf.sub (continuousOn_const.mul continuousOn_id)) hc hcover
  intro s hs x hx y hy hxy
  have h := (hlip s hs).le_add_mul hy hx
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] at h
  change f y - c * y ≤ f x - c * x
  linarith only [h]

theorem lipschitzOnWith_of_countable_cover {c : ℝ≥0} (hf : ContinuousOn f (Icc a b))
    (hc : 𝒰.Countable) (hcover : Icc a b ⊆ ⋃₀ 𝒰)
    (hlip : ∀ s ∈ 𝒰, LipschitzOnWith c f s) :
    LipschitzOnWith c f (Icc a b) := by
  have hneg (s) (hs : s ∈ 𝒰) : LipschitzOnWith c (-f) s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Pi.neg_apply, Pi.neg_apply, Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    exact (hlip s hs).dist_le_mul x hx y hy
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y hy
  rcases le_total y x with hyx | hxy
  · have h := antitoneOn_sub_linear hf hc hcover hlip hy hx hyx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx), mul_sub]
    linarith only [h]
  · have h := antitoneOn_sub_linear hf.neg hc hcover hneg hx hy hxy
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub]
    simp only [Pi.neg_apply] at h
    linarith only [h]

def HasLipschitzCovers (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ξ : ℝ≥0, 0 < ξ → ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ Icc 0 a ⊆ ⋃₀ 𝒰 ∧
    ∀ s ∈ 𝒰, LipschitzOnWith (1 + ξ) f s

theorem HasLipschitzCovers.one (h : HasLipschitzCovers f a) (hf : ContinuousOn f (Icc 0 a)) :
    LipschitzOnWith 1 f (Icc 0 a) := by
  refine LipschitzOnWith.mk_one fun x hx y hy => ?_
  have lim : Tendsto (fun ξ : ℝ => (1 + ξ) * dist x y) (𝓝[>] 0) (𝓝 (dist x y)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hcont : Continuous (fun ξ : ℝ => (1 + ξ) * dist x y) :=
      (continuous_const.add continuous_id).mul continuous_const
    simpa using hcont.tendsto 0
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  obtain ⟨𝒰, hc, hcov, hlip⟩ := h ⟨ξ, (show 0 < ξ from hξ).le⟩ hξ
  exact (lipschitzOnWith_of_countable_cover hf hc hcov hlip).dist_le_mul x hx y hy

theorem HasLipschitzCovers.endpoint_le (h : HasLipschitzCovers f a)
    (hf : ContinuousOn f (Icc 0 a)) (ha : 0 ≤ a) : |f a - f 0| ≤ a := by
  simpa [Real.dist_eq, abs_of_nonneg ha] using
    (h.one hf).dist_le_mul a (right_mem_Icc.mpr ha) 0 (left_mem_Icc.mpr ha)

end DelaunayChains.MeshLimit
