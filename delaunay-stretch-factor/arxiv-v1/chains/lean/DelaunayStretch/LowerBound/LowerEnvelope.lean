module

public import DelaunayStretch.LowerBound.ParabolicLift
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Set

namespace ParabolicLift

variable {S : Finset Pt} {p : Pt} {t : ℝ} {f : Pt →ᵃ[ℝ] ℝ}

theorem isCompact_hull (S : Finset Pt) : IsCompact (hull S) :=
  (S.finite_toSet.image lift).isCompact_convexHull ℝ

theorem project_hull (S : Finset Pt) :
    Prod.fst '' hull S = convexHull ℝ (S : Set Pt) := by
  rw [hull, ← AffineMap.coe_fst (k := ℝ), AffineMap.image_convexHull,
    AffineMap.coe_fst, fst_image_lift]

def heights (S : Finset Pt) (p : Pt) : Set ℝ := Prod.mk p ⁻¹' hull S

theorem isCompact_heights (S : Finset Pt) (p : Pt) : IsCompact (heights S p) := by
  have hi : Isometry (Prod.mk p : ℝ → Pt × ℝ) :=
    isometry_iff_dist_eq.mpr fun _ _ => dist_prod_same_left
  exact hi.isClosedEmbedding.isCompact_preimage (isCompact_hull S)

theorem heights_nonempty_iff :
    (heights S p).Nonempty ↔ p ∈ convexHull ℝ (S : Set Pt) := by
  rw [← project_hull]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(p, t), ht, rfl⟩
  · rintro ⟨⟨q, t⟩, ht, rfl⟩
    exact ⟨t, ht⟩

def minHeight (S : Finset Pt) (p : Pt) : ℝ := sInf (heights S p)

theorem isLeast_minHeight (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    IsLeast (heights S p) (minHeight S p) :=
  (isCompact_heights S p).isLeast_sInf (heights_nonempty_iff.mpr hp)

theorem minHeight_mem_hull (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    (p, minHeight S p) ∈ hull S :=
  (isLeast_minHeight hp).1

theorem minHeight_le (ht : (p, t) ∈ hull S) : minHeight S p ≤ t :=
  (isLeast_minHeight (heights_nonempty_iff.mp ⟨t, ht⟩)).2 ht

theorem IsBelow.le_minHeight (h : IsBelow S f) (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    f p ≤ minHeight S p :=
  h.le_on_hull (minHeight_mem_hull hp)

theorem IsBelow.mem_convexHull_contacts_iff (h : IsBelow S f) :
    p ∈ convexHull ℝ (contacts S f) ↔
      p ∈ convexHull ℝ (S : Set Pt) ∧ minHeight S p = f p := by
  rw [← h.project_cut]
  constructor
  · rintro ⟨⟨q, t⟩, ⟨ht, he⟩, rfl⟩
    have hq : q ∈ convexHull ℝ (S : Set Pt) := heights_nonempty_iff.mp ⟨t, ht⟩
    exact ⟨hq, ((minHeight_le ht).trans_eq he).antisymm (h.le_minHeight hq)⟩
  · rintro ⟨hp, he⟩
    exact ⟨(p, minHeight S p), ⟨minHeight_mem_hull hp, he⟩, rfl⟩

def tangentPlane (p : Pt) : Pt →ᵃ[ℝ] ℝ := plane p (-‖p‖ ^ 2)

theorem height_sub_tangentPlane (p q : Pt) :
    (lift q).2 - tangentPlane p q = dist q p ^ 2 := by
  rw [tangentPlane, height_sub_plane, add_neg_cancel, sub_zero]

theorem tangentPlane_self (p : Pt) : tangentPlane p p = ‖p‖ ^ 2 := by
  have h := height_sub_tangentPlane p p
  rw [dist_self, zero_pow (by decide : 2 ≠ 0), sub_eq_zero] at h
  exact h.symm

theorem isBelow_tangentPlane (S : Finset Pt) (p : Pt) : IsBelow S (tangentPlane p) := by
  intro q _
  rw [← sub_nonneg, height_sub_tangentPlane]
  exact sq_nonneg _

theorem norm_sq_le_minHeight (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    ‖p‖ ^ 2 ≤ minHeight S p := by
  rw [← tangentPlane_self]
  exact (isBelow_tangentPlane S p).le_minHeight hp

theorem minHeight_eq_norm_sq_iff (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    minHeight S p = ‖p‖ ^ 2 ↔ p ∈ S := by
  refine ⟨fun he => ?_, fun hs => (minHeight_le (lift_mem_hull hs)).antisymm
    (norm_sq_le_minHeight hp)⟩
  have hc := (isBelow_tangentPlane S p).mem_convexHull_contacts_iff.mpr
    ⟨hp, he.trans (tangentPlane_self p).symm⟩
  obtain ⟨q, hq, hcontact⟩ := convexHull_nonempty_iff.mp ⟨_, hc⟩
  have hd := height_sub_tangentPlane p q
  rw [hcontact, sub_self, eq_comm, sq_eq_zero_iff, dist_eq_zero] at hd
  exact hd ▸ hq

theorem IsBelow.mem_contacts_of_mem_site (h : IsBelow S f) (hs : p ∈ S)
    (hp : p ∈ convexHull ℝ (contacts S f)) : p ∈ contacts S f := by
  obtain ⟨hq, he⟩ := h.mem_convexHull_contacts_iff.mp hp
  exact ⟨hs, ((minHeight_eq_norm_sq_iff hq).mpr hs).symm.trans he⟩

private theorem disjoint_downward_ray (ht : IsLeast (heights S p) t) :
    Disjoint (interior (hull S)) ({p} ×ˢ Iic t) := by
  refine disjoint_left.mpr ?_
  rintro ⟨q, r⟩ hi ⟨hq, hr⟩
  change q = p at hq
  subst q
  have hc : Continuous (Prod.mk p : ℝ → Pt × ℝ) := continuous_const.prodMk continuous_id
  have hs : heights S p ⊆ Ici t := fun _ h => ht.2 h
  have h : r ∈ interior (Ici t) :=
    interior_mono hs (preimage_interior_subset_interior_preimage hc hi)
  rw [interior_Ici] at h
  exact (not_lt_of_ge hr) h

private theorem apply_pair (L : StrongDual ℝ (Pt × ℝ)) (q : Pt) (r : ℝ) :
    L (q, r) = L (q, 0) + r * L (0, 1) := by
  have he : (q, r) = (q, 0) + r • ((0, 1) : Pt × ℝ) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul]

private theorem vertical_coeff_ne_zero (hp : p ∈ interior (convexHull ℝ (S : Set Pt)))
    {L : StrongDual ℝ (Pt × ℝ)} (hne : L ≠ 0)
    (hmax : ∀ z ∈ hull S, L z ≤ L (p, t)) : L (0, 1) ≠ 0 := by
  intro he
  have hm : MapsTo L (Prod.fst ⁻¹' convexHull ℝ (S : Set Pt)) (Iic (L (p, t))) := by
    rintro ⟨q, r⟩ hq
    obtain ⟨s, hs⟩ := heights_nonempty_iff.mpr (show q ∈ convexHull ℝ (S : Set Pt) from hq)
    have heq : L (q, r) = L (q, s) := by rw [apply_pair, apply_pair L q s, he, mul_zero, mul_zero]
    exact heq.trans_le (hmax _ hs)
  have hi : (p, t) ∈ interior (Prod.fst ⁻¹' convexHull ℝ (S : Set Pt)) :=
    preimage_interior_subset_interior_preimage continuous_fst hp
  have h := (L.isOpenMap_of_ne_zero hne).mapsTo_interior hm hi
  rw [interior_Iic] at h
  exact lt_irrefl _ h

private theorem exists_separator (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ interior (convexHull ℝ (S : Set Pt))) (ht : IsLeast (heights S p) t) :
    ∃ L : StrongDual ℝ (Pt × ℝ), L (0, 1) < 0 ∧ ∀ z ∈ hull S, L z ≤ L (p, t) := by
  have hi : (interior (hull S)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have hray : Convex ℝ ({p} ×ˢ Iic t) := (convex_singleton p).prod (convex_Iic t)
  have hend : (p, t) ∈ ({p} ×ˢ Iic t) := ⟨rfl, le_rfl⟩
  obtain ⟨L, u, hne, hA, hB⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_convexHull ℝ _) hray (disjoint_downward_ray ht) hi ⟨_, hend⟩
  have hmax : ∀ z ∈ hull S, L z ≤ L (p, t) := fun z hz => (hA z hz).trans (hB _ hend)
  refine ⟨L, lt_of_le_of_ne ?_ (vertical_coeff_ne_zero hp hne hmax), hmax⟩
  have hdown : (p, t) - (0, 1) ∈ ({p} ×ˢ Iic t) :=
    ⟨sub_zero p, sub_le_self t zero_le_one⟩
  have hle := (hA (p, t) ht.1).trans (hB _ hdown)
  rwa [map_sub, le_sub_self_iff] at hle

theorem exists_isBelow_minHeight (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∃ f : Pt →ᵃ[ℝ] ℝ, IsBelow S f ∧ minHeight S p = f p := by
  obtain ⟨L, hneg, hmax⟩ := exists_separator hspan hp (isLeast_minHeight (interior_subset hp))
  let u := L (p, minHeight S p)
  let A := L.toLinearMap.comp (LinearMap.inl ℝ Pt ℝ)
  let f := (-L (0, 1))⁻¹ • (A.toAffineMap - AffineMap.const ℝ Pt u)
  have hpos := neg_pos.mpr hneg
  have hd (q : Pt) (r : ℝ) : -L (0, 1) * (f q - r) = L (q, r) - u := by
    change -L (0, 1) * ((-L (0, 1))⁻¹ * (L (q, 0) - u) - r) = _
    rw [mul_sub, mul_inv_cancel_left₀ hpos.ne', apply_pair L q r]
    ring
  refine ⟨f, fun q hq => ?_, ?_⟩
  · rw [← sub_nonpos, ← mul_le_mul_iff_of_pos_left hpos, mul_zero, hd, sub_nonpos]
    exact hmax _ (lift_mem_hull hq)
  · rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_left hpos.ne', hd]
    exact sub_self u

theorem exists_isBelow_mem_convexHull_contacts (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∃ f : Pt →ᵃ[ℝ] ℝ, IsBelow S f ∧ p ∈ convexHull ℝ (contacts S f) := by
  obtain ⟨f, hf, he⟩ := exists_isBelow_minHeight hspan hp
  exact ⟨f, hf, hf.mem_convexHull_contacts_iff.mpr ⟨interior_subset hp, he⟩⟩

end ParabolicLift

end DelaunayStretch
