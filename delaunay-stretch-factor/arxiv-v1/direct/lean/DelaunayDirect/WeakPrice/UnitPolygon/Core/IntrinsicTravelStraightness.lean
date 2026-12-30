module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelParametrization
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon.IsMinimizingPath

open Filter Topology
open scoped unitInterval

section Interval

variable {c d : ℝ} {f : Set.Icc c d → Point} {a b : Set.Icc c d}

private theorem affine_of_dist_eq (hab : a < b)
    (he : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (f s) (f t) = |s.val - t.val|) :
    ∃ v w : Point, ‖v‖ = 1 ∧ Set.EqOn f (fun t => t.val • v + w) (Set.Icc a b) := by
  have hd {s t} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
      dist (f s) (f t) = t.val - s.val := by
    rw [he s hs t ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
  have ha := Set.left_mem_Icc.mpr hab.le
  have hb := Set.right_mem_Icc.mpr hab.le
  have hp : 0 < b.val - a.val := sub_pos.mpr hab
  let v := (b.val - a.val)⁻¹ • (f b - f a)
  refine ⟨v, f a - a.val • v, ?_, ?_⟩
  · unfold v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
      ← dist_eq_norm_sub, dist_comm, hd ha hb hab.le, inv_mul_cancel₀ hp.ne']
  · intro s hs
    have hline : f s = AffineMap.lineMap (f a) (f b) ((s.val - a.val) / (b.val - a.val)) := by
      apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
      · rw [hd ha hs hs.1, hd ha hb hab.le, div_mul_cancel₀ _ hp.ne']
      · rw [hd hs hb hs.2, hd ha hb hab.le, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
        ring
    rw [hline, AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul, sub_smul]
    change s.val • v - a.val • v + f a = _
    rw [sub_add_eq_add_sub, add_sub_assoc]

private theorem affine_unique {v w v' w' : Point} (hab : a < b)
    (h : (fun t : Set.Icc c d => t.val • v + w) =ᶠ[𝓝 a] fun t => t.val • v' + w') :
    v = v' ∧ w = w' := by
  obtain ⟨u, hau, hu⟩ := exists_Ico_subset_of_mem_nhds h ⟨b, hab⟩
  obtain ⟨s, has, hsu⟩ := exists_between hau
  have ha : a.val • v + w = a.val • v' + w' := h.eq_of_nhds
  have hs : s.val • v + w = s.val • v' + w' := hu ⟨has.le, hsu⟩
  have hd := congrArg₂ (· - ·) hs ha
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← sub_smul, ← sub_smul] at hd
  have hv := smul_right_injective Point (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr has.ne')) hd
  subst v'
  exact ⟨rfl, add_left_cancel ha⟩

private theorem affine_of_locally_dist_eq (hf : Continuous f) (hab : a < b)
    (hl : ∀ x ∈ Set.Ioo a b, ∃ U ∈ 𝓝 x, ∀ s ∈ U, ∀ t ∈ U, dist (f s) (f t) = |s.val - t.val|) :
    ∃ v w : Point, ‖v‖ = 1 ∧ Set.EqOn f (fun t => t.val • v + w) (Set.Icc a b) := by
  have hlocal (x) (hx : x ∈ Set.Ioo a b) :
      ∃ v w : Point, ‖v‖ = 1 ∧ f =ᶠ[𝓝 x] fun t => t.val • v + w := by
    obtain ⟨U, hU, he⟩ := hl x hx
    obtain ⟨p, q, ⟨hpx, hxq⟩, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨a, hx.1⟩ ⟨b, hx.2⟩).mp hU
    obtain ⟨l, hpl, hlx⟩ := exists_between hpx
    obtain ⟨r, hxr, hrq⟩ := exists_between hxq
    have hs := (Set.Icc_subset_Ioo hpl hrq).trans hsub
    obtain ⟨v, w, hv, hw⟩ := affine_of_dist_eq (f := f) (hlx.trans hxr)
      (fun s h₁ t h₂ => he s (hs h₁) t (hs h₂))
    exact ⟨v, w, hv, mem_of_superset (Icc_mem_nhds hlx hxr) fun _ ht => hw ht⟩
  let agrees (x : Set.Icc c d) (v w : Point) := f =ᶠ[𝓝 x] fun t => t.val • v + w
  let R (x y : Set.Icc c d) := ∃ v w, agrees x v w ∧ agrees y v w
  have : Fact (c ≤ d) := ⟨a.property.1.trans a.property.2⟩
  have hR {x y} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : R x y := by
    refine isPreconnected_Ioo.induction₂ R ?_ ?_ ?_ hx hy
    · intro z hz
      obtain ⟨v, w, _, hw⟩ := hlocal z hz
      filter_upwards [hw.eventually_nhds.filter_mono nhdsWithin_le_nhds] with u hu
      exact ⟨v, w, hw, hu⟩
    · rintro s t u _ ht _ ⟨v, w, hs, h₁⟩ ⟨v', w', h₂, hu⟩
      obtain ⟨rfl, rfl⟩ := affine_unique ht.2 (h₁.symm.trans h₂)
      exact ⟨v, w, hs, hu⟩
    · rintro s t _ _ ⟨v, w, hs, ht⟩
      exact ⟨v, w, ht, hs⟩
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hab
  obtain ⟨v, w, hv, hw⟩ := hlocal x hx
  have he : Set.EqOn f (fun t => t.val • v + w) (Set.Ioo a b) := by
    intro y hy
    obtain ⟨v', w', h₁, h₂⟩ := hR hx hy
    obtain ⟨rfl, rfl⟩ := affine_unique hx.2 (hw.symm.trans h₁)
    exact Filter.EventuallyEq.eq_of_nhds h₂
  rw [← closure_Ioo hab.ne]
  exact ⟨v, w, hv, he.closure hf (by fun_prop)⟩

private theorem strictMono_convexComb (hab : a < b) : StrictMono (Set.Icc.convexComb a b) := by
  intro u v huv
  rw [← Subtype.coe_lt_coe] at huv hab ⊢
  rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
  linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hab)]

end Interval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} (h : IsMinimizingPath X γ)
  (hX : P.Nondegenerate X)

local notation "J" => Set.Icc 0 (intrinsicDist X x y)

section Straightness

variable (ho : P.OppositeTips X) {a b : Set.Icc 0 (intrinsicDist X x y)}

include ho

theorem exists_affine_develop_arcPath (hab : a < b)
    (hv : Disjoint (Set.Ioo a b) (h.vertexTimes hX)) :
    ∃ v w : Point, ‖v‖ = 1 ∧ ∀ t ∈ Set.Icc a b,
      P.develop X (h.arcPath hX t) = t.val • v + w := by
  obtain ⟨v, w, hv', he⟩ := affine_of_locally_dist_eq
    (h.lipschitzWith_develop_arcPath hX).continuous hab (by
      intro t ht
      obtain ⟨r, hr, hr'⟩ :=
        h.exists_ball_dist_develop_arcPath hX ho (hv.notMem_of_mem_left ht)
      exact ⟨Metric.ball t r, Metric.ball_mem_nhds t hr, hr'⟩)
  exact ⟨v, w, hv', fun _ ht => he ht⟩

theorem develop_arcPath_convexComb (hab : a ≤ b)
    (hv : Disjoint (Set.Ioo a b) (h.vertexTimes hX)) (u : I) :
    P.develop X (h.arcPath hX (Set.Icc.convexComb a b u)) =
      AffineMap.lineMap (P.develop X (h.arcPath hX a)) (P.develop X (h.arcPath hX b)) u.val := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨v, w, _, he⟩ := h.exists_affine_develop_arcPath hX ho hlt hv
  rw [he _ ⟨Set.Icc.le_convexComb hlt.le u, Set.Icc.convexComb_le hlt.le u⟩,
    he a (Set.left_mem_Icc.mpr hlt.le), he b (Set.right_mem_Icc.mpr hlt.le),
    Set.Icc.coe_convexComb, AffineMap.lineMap_apply_module]
  module

end Straightness

def arcSubpath (a b : J) : Path (h.arcPath hX a) (h.arcPath hX b) where
  toFun := h.arcPath hX ∘ Set.Icc.convexComb a b
  continuous_toFun := (h.arcPath hX).continuous.comp (Set.Icc.continuous_convexComb a b)
  source' := by simp
  target' := by simp

@[simp] theorem arcSubpath_apply (a b : J) (u : I) :
    h.arcSubpath hX a b u = h.arcPath hX (Set.Icc.convexComb a b u) := rfl

theorem range_arcSubpath_subset (a b : J) : Set.range (h.arcSubpath hX a b) ⊆ P.realization :=
  Set.range_subset_iff.mpr fun _ => h.arcPath_mem hX _

variable {a b : Set.Icc 0 (intrinsicDist X x y)}

theorem image_arcSubpath_Ioo (hab : a < b) :
    h.arcSubpath hX a b '' Set.Ioo 0 1 = h.arcPath hX '' Set.Ioo a b := by
  change (h.arcPath hX ∘ Set.Icc.convexComb a b) '' Set.Ioo 0 1 = _
  rw [Set.image_comp, (Set.Icc.continuous_convexComb a b).image_Ioo_of_strictMono
    (strictMono_convexComb hab), Set.Icc.convexComb_zero, Set.Icc.convexComb_one]

theorem map_develop_arcSubpath (ho : P.OppositeTips X) (hab : a ≤ b)
    (hv : Disjoint (Set.Ioo a b) (h.vertexTimes hX)) :
    (h.arcSubpath hX a b).map (P.develop X).continuous =
      Path.segment (P.develop X (h.arcPath hX a)) (P.develop X (h.arcPath hX b)) :=
  Path.ext (funext (h.develop_arcPath_convexComb hX ho hab hv))

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon.IsMinimizingPath
