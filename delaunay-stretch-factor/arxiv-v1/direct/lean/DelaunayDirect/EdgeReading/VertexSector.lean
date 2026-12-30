module

public import DelaunayDirect.EdgeReading.VertexSlice
import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap Set
open scoped EuclideanSpace

namespace EdgeReading

variable {V A B X : Point}

def openSector (V A B : Point) : Set Point :=
  {X | ∃ Z ∈ openSegment ℝ A B, ∃ r : ℝ, 0 < r ∧ lineMap V Z r = X}

theorem openSegment_subset_openSector (V A B : Point) :
    openSegment ℝ A B ⊆ openSector V A B :=
  fun _ h => ⟨_, h, 1, one_pos, lineMap_apply_one ..⟩

theorem lineMap_base_sub (V A B : Point) (u r : ℝ) :
    lineMap V (lineMap A B u) r - V =
      (r * (1 - u)) • (A - V) + (r * u) • (B - V) := by
  have h : lineMap A B u - V = lineMap (A - V) (B - V) u := by
    simpa only [lineMap_same_apply, vsub_eq_sub] using lineMap_vsub_lineMap A B V V u
  rw [lineMap_apply_module' V, add_sub_cancel_right, h, lineMap_apply_module,
    smul_add, smul_smul, smul_smul]

theorem mem_openSector_iff :
    X ∈ openSector V A B ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ X - V = s • (A - V) + t • (B - V) := by
  constructor
  · rintro ⟨Z, hZ, r, hr, rfl⟩
    rw [openSegment_eq_image_lineMap] at hZ
    obtain ⟨u, hu, rfl⟩ := hZ
    exact ⟨_, _, mul_pos hr (sub_pos.mpr hu.2), mul_pos hr hu.1, lineMap_base_sub ..⟩
  rintro ⟨s, t, hs, ht, he⟩
  have hsum := add_pos hs ht
  have hu : t / (s + t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht hsum, (div_lt_one hsum).mpr (lt_add_of_pos_left _ hs)⟩
  refine ⟨_, lineMap_mem_openSegment ℝ A B hu, s + t, hsum, (sub_left_inj (a := V)).mp ?_⟩
  rw [lineMap_base_sub, mul_sub, mul_one, mul_div_cancel₀ _ hsum.ne', add_sub_cancel_right, he]

theorem sub_eq_smul_add_smul_iff_side (hne : side A B V ≠ 0) {s t : ℝ} :
    X - V = s • (A - V) + t • (B - V) ↔
      side V B X / side V B A = s ∧ side V A X / side V A B = t := by
  have ha : side V B A ≠ 0 := by
    rw [← side_cycle, side_swap]
    exact neg_ne_zero.mpr hne
  have hb : side V A B ≠ 0 := by rwa [← side_cycle]
  have ratios {u r : ℝ} (h : X - V = u • (A - V) + r • (B - V)) :
      side V B X / side V B A = u ∧ side V A X / side V A B = r := by
    rw [div_eq_iff ha, div_eq_iff hb]
    simp only [side, h, map_add, map_smul, Orientation.areaForm_apply_self, smul_eq_mul,
      mul_zero, add_zero, zero_add, and_self]
  refine ⟨ratios, fun ⟨hs, ht⟩ => ?_⟩
  have hspan : vectorSpan ℝ ({V, A, B} : Set Point) = ⊤ := by
    have hn := mt side_eq_zero_iff_collinear.mpr hb
    rw [collinear_iff_finrank_le_one, not_le] at hn
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_insert V _), image_insert_eq, image_pair,
    vsub_self, Submodule.span_insert_zero] at hspan
  obtain ⟨u, r, he⟩ := Submodule.mem_span_pair.mp (hspan.ge (Submodule.mem_top (x := X - V)))
  obtain ⟨hu, hr⟩ := ratios he.symm
  rwa [← hs, ← ht, hu, hr, eq_comm]

theorem mem_openSector_iff_side (hne : side A B V ≠ 0) :
    X ∈ openSector V A B ↔ 0 < side V B X / side V B A ∧ 0 < side V A X / side V A B := by
  simp_rw [mem_openSector_iff, sub_eq_smul_add_smul_iff_side hne]
  constructor
  · rintro ⟨s, t, hs, ht, he, he'⟩
    exact ⟨hs.trans_eq he.symm, ht.trans_eq he'.symm⟩
  exact fun h => ⟨_, _, h.1, h.2, rfl, rfl⟩

theorem isOpen_openSector (hne : side A B V ≠ 0) : IsOpen (openSector V A B) := by
  have he : openSector V A B = {X | 0 < side V B X / side V B A} ∩
      {X | 0 < side V A X / side V A B} := Set.ext fun _ => mem_openSector_iff_side hne
  rw [he]
  exact (isOpen_lt continuous_const ((sideMap V B).continuous_of_finiteDimensional.div_const _)).inter
    (isOpen_lt continuous_const ((sideMap V A).continuous_of_finiteDimensional.div_const _))

end EdgeReading

end DelaunayDirect
