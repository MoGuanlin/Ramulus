module

public import DelaunayDirect.DelaunayCompletion.SegmentSlopes
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set
open scoped InnerProductSpace

def diskPlane (O : Disk) : Pt →ᵃ[ℝ] ℝ :=
  (2 : ℝ) • (innerₗ Pt O.center).toAffineMap +
    AffineMap.const ℝ Pt (O.radius ^ 2 - ‖O.center‖ ^ 2)

theorem diskPlane_apply (O : Disk) (p : Pt) :
    diskPlane O p = 2 * ⟪O.center, p⟫_ℝ + (O.radius ^ 2 - ‖O.center‖ ^ 2) := rfl

theorem sqNorm_sub_diskPlane (O : Disk) (p : Pt) :
    ‖p‖ ^ 2 - diskPlane O p = O.power p := by
  rw [diskPlane_apply, Disk.power, dist_eq_norm, norm_sub_sq_real, real_inner_comm p O.center]
  ring

theorem diskPlane_eq_sqNorm_iff (O : Disk) (p : Pt) :
    diskPlane O p = ‖p‖ ^ 2 ↔ p ∈ O.circle := by
  rw [← O.power_eq_zero_iff, ← sqNorm_sub_diskPlane, sub_eq_zero, eq_comm]

theorem diskPlane_interpolates {O : Disk} {A B C : Pt}
    (ha : A ∈ O.circle) (hb : B ∈ O.circle) (hc : C ∈ O.circle) :
    InterpolatesSqNorm (diskPlane O) A B C :=
  ⟨(diskPlane_eq_sqNorm_iff O A).mpr ha, (diskPlane_eq_sqNorm_iff O B).mpr hb,
    (diskPlane_eq_sqNorm_iff O C).mpr hc⟩

theorem diskPlane_injective : Function.Injective diskPlane := by
  rintro ⟨c, r, hr⟩ ⟨d, s, hs⟩ eq
  have point (p : Pt) :
      2 * ⟪c, p⟫_ℝ + (r ^ 2 - ‖c‖ ^ 2) = 2 * ⟪d, p⟫_ℝ + (s ^ 2 - ‖d‖ ^ 2) :=
    congrArg (fun L : Pt →ᵃ[ℝ] ℝ => L p) eq
  have offset := point 0
  simp only [inner_zero_right, mul_zero, zero_add] at offset
  have center : c = d := by
    refine ext_inner_right ℝ fun p => ?_
    have hp := point p
    rw [offset] at hp
    exact mul_left_cancel₀ two_ne_zero (add_right_cancel hp)
  subst d
  rw [sub_left_inj, sq_eq_sq₀ hr.le hs.le] at offset
  subst s
  rfl

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {f : ι × ι × ι} {O : Disk} {i : ι}

theorem image_corners_subset_iff {S : Set Pt} :
    P '' (corners f : Set ι) ⊆ S ↔ P f.1 ∈ S ∧ P f.2.1 ∈ S ∧ P f.2.2 ∈ S := by
  simp only [corners, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
    image_singleton, insert_subset_iff, singleton_subset_iff]

namespace FaceSigns

variable (signs : FaceSigns F P)
include signs

theorem facePlane_eq_diskPlane (hf : f ∈ F) (onCircle : P '' (corners f : Set ι) ⊆ O.circle) :
    facePlane P f = diskPlane O := by
  obtain ⟨ha, hb, hc⟩ := image_corners_subset_iff.mp onCircle
  exact (signs.facePlane_interpolates hf).unique (diskPlane_interpolates ha hb hc)
    (signs.positive f hf).ne'

theorem facePlane_excess (hf : f ∈ F) (onCircle : P '' (corners f : Set ι) ⊆ O.circle)
    (p : Pt) : ‖p‖ ^ 2 - facePlane P f p = O.power p := by
  rw [signs.facePlane_eq_diskPlane hf onCircle, sqNorm_sub_diskPlane]

theorem facePlane_eq_sqNorm_iff (hf : f ∈ F) (onCircle : P '' (corners f : Set ι) ⊆ O.circle)
    (p : Pt) : facePlane P f p = ‖p‖ ^ 2 ↔ p ∈ O.circle := by
  rw [signs.facePlane_eq_diskPlane hf onCircle, diskPlane_eq_sqNorm_iff]

theorem existsUnique_faceCircumdisk (hf : f ∈ F) :
    ∃! O : Disk, P '' (corners f : Set ι) ⊆ O.circle := by
  obtain ⟨O, h⟩ := exists_circumdisk (signs.positive f hf).ne'
  have onCircle := image_corners_subset_iff.mpr h
  refine ⟨O, onCircle, fun U hu => diskPlane_injective ?_⟩
  exact (signs.facePlane_eq_diskPlane hf hu).symm.trans (signs.facePlane_eq_diskPlane hf onCircle)

def faceTriangle (f : F) : Triangle where
  vertices := (corners f.val).image P
  card_vertices := by
    have pos := (signs.positive f.val f.property).ne'
    have bc := ne_of_orient_ne_zero ((orient_cyclic _ _ _).symm.trans_ne pos)
    have ca := ne_of_orient_ne_zero ((orient_cyclic _ _ _).trans_ne pos)
    refine Finset.card_eq_three.mpr ⟨_, _, _, ne_of_orient_ne_zero pos, ca.symm, bc, ?_⟩
    simp only [corners, Finset.image_insert, Finset.image_singleton]
  circumdisk := (signs.existsUnique_faceCircumdisk f.property).exists.choose
  on_circle := by
    rw [Finset.coe_image]
    exact (signs.existsUnique_faceCircumdisk f.property).exists.choose_spec

theorem faceTriangle_vertices (f : F) :
    ((signs.faceTriangle f).vertices : Set Pt) = P '' (corners f.val : Set ι) :=
  Finset.coe_image

theorem faceTriangle_region (f : F) : (signs.faceTriangle f).region = faceRegion P f.val := by
  rw [Triangle.region, signs.faceTriangle_vertices, faceRegion_eq_convexHull]

end FaceSigns

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)

theorem circumdisk_power_nonneg (hf : f ∈ K) (onCircle : Q '' (corners f : Set ι) ⊆ O.circle)
    (hi : i ∈ vertices K) : 0 ≤ O.power (Q i) := by
  rw [← disk.signs.facePlane_excess hf onCircle, sub_nonneg]
  exact disk.facePlane_le_sqNorm hf hi

theorem empty_circumdisk (hf : f ∈ K) (onCircle : Q '' (corners f : Set ι) ⊆ O.circle)
    (hi : i ∈ vertices K) : Q i ∉ O.openDisk := by
  rw [← O.power_neg_iff]
  exact (disk.circumdisk_power_nonneg hf onCircle hi).not_gt

theorem site_mem_closedDisk_iff (hf : f ∈ K) (onCircle : Q '' (corners f : Set ι) ⊆ O.circle)
    (hi : i ∈ vertices K) : Q i ∈ O.closedDisk ↔ facePlane Q f (Q i) = ‖Q i‖ ^ 2 := by
  rw [disk.signs.facePlane_eq_sqNorm_iff hf onCircle, ← O.power_nonpos_iff, ← O.power_eq_zero_iff]
  exact ⟨fun h => h.antisymm (disk.circumdisk_power_nonneg hf onCircle hi), fun h => h.le⟩

theorem exists_empty_circumdisk (hf : f ∈ K) :
    ∃ O : Disk, Q '' (corners f : Set ι) ⊆ O.circle ∧
      Disjoint (Q '' (vertices K : Set ι)) O.openDisk := by
  obtain ⟨O, onCircle⟩ := (disk.signs.existsUnique_faceCircumdisk hf).exists
  refine ⟨O, onCircle, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact disk.empty_circumdisk hf onCircle hi

theorem faceTriangle_empty_disk (f : K) {p : Pt} (hp : p ∈ Q '' (vertices K : Set ι)) :
    p ∉ (disk.signs.faceTriangle f).circumdisk.openDisk := by
  obtain ⟨i, hi, rfl⟩ := hp
  have onCircle := (disk.signs.faceTriangle f).on_circle
  rw [disk.signs.faceTriangle_vertices] at onCircle
  exact disk.empty_circumdisk f.property onCircle hi

end SortedDisk
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
