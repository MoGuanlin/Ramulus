module

public import DelaunayChains.IntegerCoordinates.AngleSums
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Between
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Finset

variable {S : Finset Pt} {p q c : Pt} {f g : Pt →L[ℝ] ℝ}

def Supports (S : Finset Pt) (p : Pt) (f : Pt →L[ℝ] ℝ) : Prop :=
  f ≠ 0 ∧ ∀ z ∈ convexHull ℝ (S : Set Pt), f z ≤ f p

theorem Supports.of_sites (hf : f ≠ 0) (h : ∀ z ∈ S, f z ≤ f p) : Supports S p f :=
  ⟨hf, fun _ hz => convexHull_min (s := (S : Set Pt)) (fun _ hx => h _ hx)
    (convex_halfSpace_le f.toLinearMap.isLinear (f p)) hz⟩

theorem Supports.lt_of_interior (hf : Supports S p f)
    (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) : f c < f p := by
  change f c ∈ Set.Iio (f p)
  rw [← interior_Iic]
  have hsub : f '' interior (convexHull ℝ (S : Set Pt)) ⊆ Set.Iic (f p) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hf.2 x (interior_subset hx)
  exact interior_maximal hsub (f.isOpenMap_of_ne_zero hf.1 _ isOpen_interior)
    (Set.mem_image_of_mem f hc)

theorem Supports.frontier (hf : Supports S p f) (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    p ∈ frontier (convexHull ℝ (S : Set Pt)) :=
  ⟨subset_closure hp, fun hi => (hf.lt_of_interior hi).false⟩

theorem Supports.of_eq (hf : Supports S p f) (he : f q = f p) : Supports S q f :=
  ⟨hf.1, fun z hz => (hf.2 z hz).trans_eq he.symm⟩

structure BoundaryStep (S : Finset Pt) (p q : Pt) : Prop where
  ne : p ≠ q
  clear : Disjoint (openSegment ℝ p q) (S : Set Pt)
  support : ∃ f, Supports S p f ∧ f q = f p

theorem BoundaryStep.symm (h : BoundaryStep S p q) : BoundaryStep S q p := by
  obtain ⟨f, hf, he⟩ := h.support
  exact ⟨h.ne.symm, by rw [openSegment_symm]; exact h.clear, f, hf.of_eq he, he.symm⟩

def boundaryGraph (S : Finset Pt) : SimpleGraph S where
  Adj u v := BoundaryStep S u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def boundaryEdges (S : Finset Pt) : Finset (Sym2 S) := by
  classical
  exact (boundaryGraph S).edgeFinset

@[simp] theorem mem_boundaryEdges {u v : S} :
    s(u, v) ∈ boundaryEdges S ↔ BoundaryStep S u.val v.val := by
  classical
  exact SimpleGraph.mem_edgeFinset.trans ((boundaryGraph S).mem_edgeSet)

theorem BoundaryStep.segment_subset_frontier (h : BoundaryStep S p q)
    (hp : p ∈ S) (hq : q ∈ S) : segment ℝ p q ⊆ frontier (convexHull ℝ (S : Set Pt)) := by
  obtain ⟨f, hf, he⟩ := h.support
  intro z hz
  have he' : f z = f p := (convex_hyperplane f.toLinearMap.isLinear (f p)).segment_subset
    (show f p = f p from rfl) he hz
  exact (hf.of_eq he').frontier ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) hz)

theorem region_interior_nonempty (T : Triangle) : (interior T.region).Nonempty := by
  classical
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp T.card_vertices
  have hn := T.noncollinear
  rw [Triangle.region]
  rw [he, coe_insert, coe_insert, coe_singleton] at hn ⊢
  have hi := affineIndependent_iff_not_collinear_set.mpr hn
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

theorem hull_interior_nonempty (D : DelaunayTriangulation S) :
    (interior (convexHull ℝ (S : Set Pt))).Nonempty := by
  obtain ⟨T, ht⟩ := D.nonempty
  exact (region_interior_nonempty T).mono
    (interior_mono (convexHull_mono (coe_subset.mpr (D.vertices_subset T ht))))

theorem exists_support (D : DelaunayTriangulation S)
    (hp : p ∈ frontier (convexHull ℝ (S : Set Pt))) : ∃ f, Supports S p f :=
  geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _) hp.2
    (hull_interior_nonempty D)

theorem BoundaryStep.not_collinear (h : BoundaryStep S p q)
    (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) : ¬Collinear ℝ ({p, c, q} : Set Pt) := by
  intro hcol
  obtain ⟨f, hf, he⟩ := h.support
  have hm : c ∈ line[ℝ, p, q] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.ne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  apply (hf.lt_of_interior hc).ne
  rw [← ht, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, he, sub_self,
    smul_zero, zero_add]

private theorem exists_step_pos (hf : Supports S p f)
    (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) (hg : g ≠ 0) (hgc : g c = g p) :
    ∃ q : S, BoundaryStep S p q.val ∧ g p < g q.val := by
  classical
  let A := S.filter fun x => g p < g x
  have ha : A.Nonempty := by
    by_contra hn
    have hs : Supports S p g := Supports.of_sites hg fun x hx =>
      le_of_not_gt fun h => hn ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
    exact (hs.lt_of_interior hc).ne hgc
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun x => (f p - f x) / (g x - g p)) ha
  obtain ⟨has, hag⟩ := mem_filter.mp ha
  let t := (f p - f a) / (g a - g p)
  let F := f + t • g
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hf.2 a (subset_convexHull ℝ _ has)))
    (sub_nonneg.mpr hag.le)
  have hF (x) : F x = f x + t * g x := rfl
  have hs : Supports S p F := by
    apply Supports.of_sites
    · have hlt : F c < F p := by rw [hF, hF, hgc]; exact add_lt_add_left (hf.lt_of_interior hc) _
      exact fun he => hlt.ne (by rw [he]; rfl)
    intro x hx
    rw [hF, hF]
    by_cases h : g p < g x
    · have hle : t * (g x - g p) ≤ f p - f x :=
        (le_div_iff₀ (sub_pos.mpr h)).mp (hmin x (mem_filter.mpr ⟨hx, h⟩))
      linarith only [hle]
    exact add_le_add (hf.2 _ (subset_convexHull ℝ _ hx))
      (mul_le_mul_of_nonneg_left (le_of_not_gt h) ht)
  have he : F a = F p := by
    have he : t * (g a - g p) = f p - f a := div_mul_cancel₀ _ (sub_pos.mpr hag).ne'
    rw [hF, hF]
    linarith only [he]
  obtain ⟨q, hq, hfirst⟩ := (A.filter fun x => F x = F p).exists_min_image g
    ⟨a, mem_filter.mpr ⟨ha, he⟩⟩
  obtain ⟨hq, heq⟩ := mem_filter.mp hq
  obtain ⟨hqs, hqg⟩ := mem_filter.mp hq
  refine ⟨⟨q, hqs⟩, ⟨ne_of_apply_ne g hqg.ne, Set.disjoint_left.mpr ?_, F, hs, heq⟩, hqg⟩
  intro x hx hxs
  have hfx : F x = F p := (convex_hyperplane F.toLinearMap.isLinear (F p)).openSegment_subset
    (show F p = F p from rfl) heq hx
  have hgx : g x ∈ openSegment ℝ (g p) (g q) :=
    image_openSegment ℝ g.toLinearMap.toAffineMap p q ▸ ⟨x, hx, rfl⟩
  obtain ⟨hl, hr⟩ := openSegment_subset_Ioo hqg hgx
  exact hr.not_ge (hfirst x (mem_filter.mpr ⟨mem_filter.mpr ⟨hxs, hl⟩, hfx⟩))

theorem ker_smul {v w : Pt} (hg : g ≠ 0) (hv : v ≠ 0) (hv0 : g v = 0) (hw : g w = 0) :
    ∃ t : ℝ, t • v = w := by
  have hn : g.toLinearMap ≠ 0 := fun he => hg (by ext x; exact LinearMap.congr_fun he x)
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace_fin] at hd
  have h : w ∈ LinearMap.ker g.toLinearMap := hw
  have hd' : Module.finrank ℝ (LinearMap.ker g.toLinearMap) = 1 := by omega
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hd' hv0 hv] at h
  exact Submodule.mem_span_singleton.mp h

private theorem step_pos_unique (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (hg : g ≠ 0) (hgc : g c = g p) {u v : S}
    (hu : BoundaryStep S p u.val) (hv : BoundaryStep S p v.val)
    (hgu : g p < g u.val) (hgv : g p < g v.val) : u = v := by
  obtain ⟨f, hf, hfu⟩ := hu.support
  obtain ⟨k, hk, hkv⟩ := hv.support
  have hcp := sub_ne_zero.mpr (ne_of_apply_ne f (hf.lt_of_interior hc).ne)
  have hz : g ((g v.val - g p) • (u.val - p) - (g u.val - g p) • (v.val - p)) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨t, ht⟩ := ker_smul hg hcp (by rw [map_sub, hgc, sub_self]) hz
  have ht₁ := congrArg f ht
  have ht₂ := congrArg k ht
  simp only [map_smul, map_sub, smul_eq_mul, hfu, hkv, sub_self, mul_zero, zero_sub,
    sub_zero] at ht₁ ht₂
  have hn : t ≤ 0 := nonpos_of_mul_nonneg_left (ht₁.symm ▸ neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgu.le)
      (sub_nonpos.mpr (hf.2 _ (subset_convexHull ℝ _ v.property)))))
    (sub_neg.mpr (hf.lt_of_interior hc))
  have hp : 0 ≤ t := nonneg_of_mul_nonpos_left (ht₂.symm ▸
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgv.le)
      (sub_nonpos.mpr (hk.2 _ (subset_convexHull ℝ _ u.property))))
    (sub_neg.mpr (hk.lt_of_interior hc))
  rw [hn.antisymm hp, zero_smul, eq_comm, sub_eq_zero] at ht
  have hray : SameRay ℝ (u.val -ᵥ p) (v.val -ᵥ p) :=
    Or.inr (Or.inr ⟨_, _, sub_pos.mpr hgv, sub_pos.mpr hgu, ht⟩)
  by_contra hne
  have hne' := Subtype.coe_ne_coe.mpr hne
  rcases wbtw_total_of_sameRay_vsub_left hray with h | h
  · exact Set.disjoint_left.mp hv.clear
      (mem_openSegment_of_ne_left_right hu.ne hne'.symm h.mem_segment) u.property
  exact Set.disjoint_left.mp hu.clear
    (mem_openSegment_of_ne_left_right hv.ne hne' h.mem_segment) v.property

theorem existsUnique_boundaryStep_onSide (hf : Supports S p f)
    (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) (hg : g ≠ 0) (hgc : g c = g p) :
    ∃! q : S, BoundaryStep S p q.val ∧ g p < g q.val := by
  obtain ⟨q, hq, hpos⟩ := exists_step_pos hf hc hg hgc
  exact ⟨q, ⟨hq, hpos⟩, fun _ h => step_pos_unique hc hg hgc h.1 hq h.2 hpos⟩

local instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

theorem boundarySteps_pair (D : DelaunayTriangulation S)
    (hp : p ∈ frontier (convexHull ℝ (S : Set Pt))) :
    ∃ a b : S, a ≠ b ∧ ∀ u : S, BoundaryStep S p u.val ↔ u = a ∨ u = b := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty D
  obtain ⟨f, hf⟩ := exists_support D hp
  have hcp := sub_ne_zero.mpr (ne_of_apply_ne f (hf.lt_of_interior hc).ne)
  let g := planeOrientation.areaForm' (c - p)
  have hg : g ≠ 0 := by
    intro he
    have hn := inner_self_ne_zero (𝕜 := ℝ) |>.mpr hcp
    rw [← planeOrientation.areaForm_rightAngleRotation_right] at hn
    exact hn (congrArg (fun k : Pt →L[ℝ] ℝ => k (planeOrientation.rightAngleRotation (c - p))) he)
  have hg0 : g (c - p) = 0 := planeOrientation.areaForm_apply_self _
  have hgc := sub_eq_zero.mp ((map_sub g c p).symm.trans hg0)
  have hgc' : (-g) c = (-g) p := congrArg Neg.neg hgc
  obtain ⟨a, ⟨ha, hga⟩, ua⟩ := existsUnique_boundaryStep_onSide hf hc hg hgc
  obtain ⟨b, ⟨hb, hgb⟩, ub⟩ := existsUnique_boundaryStep_onSide hf hc (neg_ne_zero.mpr hg) hgc'
  have hgb' : g b.val < g p := neg_lt_neg_iff.mp hgb
  refine ⟨a, b, fun he => (hgb'.trans hga).ne (by rw [he]), fun u => ⟨fun hu => ?_, ?_⟩⟩
  · rcases lt_trichotomy (g p) (g u.val) with h | h | h
    · exact Or.inl (ua u ⟨hu, h⟩)
    · obtain ⟨k, hk, hku⟩ := hu.support
      obtain ⟨t, ht⟩ := ker_smul hg hcp hg0 (show g (u.val - p) = 0 by rw [map_sub, h, sub_self])
      have he := congrArg k ht
      rw [map_smul, smul_eq_mul, map_sub, map_sub, hku, sub_self] at he
      have ht0 := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hk.lt_of_interior hc).ne)
      rw [ht0, zero_smul, eq_comm, sub_eq_zero] at ht
      exact (hu.ne ht.symm).elim
    exact Or.inr (ub u ⟨hu, neg_lt_neg h⟩)
  · rintro (rfl | rfl)
    exacts [ha, hb]

end DelaunayChains.IntegerCoordinates
