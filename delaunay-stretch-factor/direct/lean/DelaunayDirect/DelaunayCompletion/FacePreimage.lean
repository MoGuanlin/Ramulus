module

public import DelaunayDirect.DelaunayCompletion.TriangleCrossing

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Set

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {f : ι × ι × ι} {u : Finset ι} {w : ι → ℝ} {p : Pt}

theorem positionMap_apply_simplex (P : ι → Pt) (hu : u ⊆ vertices F) (hw : w ∈ simplex u) :
    positionMap F P w = ∑ i ∈ u, w i • P i := by
  rw [positionMap_apply]
  exact (Finset.sum_subset hu fun i _ hi => by rw [hw.2.1 i hi, zero_smul]).symm

theorem orient_positionMap (P : ι → Pt) (hu : u ⊆ vertices F) (hw : w ∈ simplex u)
    (A B : Pt) :
    orient A B (positionMap F P w) = ∑ i ∈ u, w i * orient A B (P i) := by
  simp only [positionMap_apply_simplex P hu hw, orient_eq_edgeFunctional, map_sum, map_smul,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.2, one_mul]

private theorem orient_opposite (P : ι → Pt) (hu : u ⊆ vertices F) (hw : w ∈ simplex u)
    (a b c : ι) (eq : u = {a, b, c}) :
    orient (P a) (P b) (positionMap F P w) = w c * orient (P a) (P b) (P c) := by
  rw [orient_positionMap P hu hw, Finset.sum_eq_single_of_mem c (by simp [eq])]
  intro i hi ne
  simp only [eq, Finset.mem_insert, Finset.mem_singleton, ne, or_false] at hi
  have side : P i ∈ segment ℝ (P a) (P b) := by
    rcases hi with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  rw [orient_eq_zero_of_mem_segment side, mul_zero]

section Face

variable (hf : f ∈ F) (pos : 0 < orient (P f.1) (P f.2.1) (P f.2.2))
include hf pos

theorem positionMap_face_weights (hw : w ∈ simplex (corners f)) :
    let q := positionMap F P w
    let area := orient (P f.1) (P f.2.1) (P f.2.2)
    w f.1 = orient (P f.2.1) (P f.2.2) q / area ∧
    w f.2.1 = orient (P f.2.2) (P f.1) q / area ∧
    w f.2.2 = orient (P f.1) (P f.2.1) q / area := by
  have side := orient_opposite P (corners_subset_vertices hf) hw
  refine ⟨(eq_div_iff pos.ne').mpr ?_, (eq_div_iff pos.ne').mpr ?_,
    (eq_div_iff pos.ne').mpr ?_⟩
  · rw [orient_cyclic (P f.1) (P f.2.1) (P f.2.2)]
    exact (side f.2.1 f.2.2 f.1 (by rw [corners, Finset.insert_comm, Finset.pair_comm])).symm
  · rw [← orient_cyclic (P f.2.2) (P f.1) (P f.2.1)]
    exact (side f.2.2 f.1 f.2.1 (by rw [corners, Finset.pair_comm, Finset.insert_comm])).symm
  · exact (side f.1 f.2.1 f.2.2 rfl).symm

theorem positionMap_injOn_face : InjOn (positionMap F P) (simplex (corners f)) := by
  intro w hw v hv eq
  obtain ⟨wa, wb, wc⟩ := positionMap_face_weights hf pos hw
  obtain ⟨va, vb, vc⟩ := positionMap_face_weights hf pos hv
  rw [eq] at wa wb wc
  funext i
  by_cases hi : i ∈ corners f
  · simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [wa.trans va.symm, wb.trans vb.symm, wc.trans vc.symm]
  · exact (hw.2.1 i hi).trans (hv.2.1 i hi).symm

theorem positionMap_bijOn_face :
    BijOn (positionMap F P) (simplex (corners f)) (faceRegion P f) := by
  rw [← positionMap_image_face P hf]
  exact (positionMap_injOn_face hf pos).bijOn_image

def faceHomeomorph : simplex (corners f) ≃ₜ faceRegion P f := by
  letI := isCompact_iff_compactSpace.mp (isCompact_simplex (corners f))
  let e := Equiv.ofBijective _ (positionMap_bijOn_face hf pos).bijective
  have cont : Continuous e :=
    ((positionMap F P).continuous.comp continuous_subtypeVal).subtype_mk _
  exact cont.homeoOfEquivCompactToT2

theorem faceHomeomorph_apply (v : simplex (corners f)) :
    (faceHomeomorph hf pos v).val = positionMap F P v.val := rfl

end Face

theorem positionMap_image_realization (F : Finset (ι × ι × ι)) (P : ι → Pt) :
    positionMap F P '' realization F = ⋃ f ∈ F, faceRegion P f := by
  rw [realization, image_iUnion₂]
  exact iUnion_congr fun f => iUnion_congr fun hf => positionMap_image_face P hf

theorem FaceSigns.existsUnique_preimage (signs : FaceSigns F P)
    (one : ∃! f, f ∈ F ∧ p ∈ faceRegion P f) :
    ∃! w, w ∈ realization F ∧ positionMap F P w = p := by
  obtain ⟨f, ⟨hf, hit⟩, unique⟩ := one
  have bij := positionMap_bijOn_face hf (signs.positive f hf)
  obtain ⟨w, hw, eq⟩ := bij.surjOn hit
  refine ⟨w, ⟨mem_realization.mpr ⟨f, hf, hw⟩, eq⟩, ?_⟩
  rintro v ⟨hv, eq'⟩
  obtain ⟨g, hg, hvg⟩ := mem_realization.mp hv
  have hit' : p ∈ faceRegion P g := by
    rw [← positionMap_image_face P hg]
    exact ⟨v, hvg, eq'⟩
  obtain rfl := unique g ⟨hg, hit'⟩
  exact bij.injOn hvg hw (eq'.trans eq.symm)

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
  (off : OffEdges (s.run M rs ws).faces (s.run M rs ws).P p)
include disk off

theorem preimage_count :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    (p ∈ interior H → ∃! w, w ∈ realization t.faces ∧ positionMap t.faces t.P w = p) ∧
    (p ∉ interior H → ∀ w ∈ realization t.faces, positionMap t.faces t.P w ≠ p) := by
  intro t H
  obtain ⟨one, none⟩ := disk.face_count off
  refine ⟨fun inside => disk.signs.existsUnique_preimage (one inside), ?_⟩
  intro outside w hw eq
  obtain ⟨f, hf, hwf⟩ := mem_realization.mp hw
  apply none outside f hf
  rw [← positionMap_image_face t.P hf]
  exact ⟨w, hwf, eq⟩

theorem mem_image_iff :
    let t := s.run M rs ws
    p ∈ positionMap t.faces t.P '' realization t.faces ↔
      p ∈ interior (convexHull ℝ (range (t.P ∘ t.V))) := by
  obtain ⟨one, none⟩ := disk.preimage_count off
  refine ⟨?_, fun inside => (one inside).exists⟩
  rintro ⟨w, hw, eq⟩
  exact by_contra fun outside => none outside w hw eq

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
