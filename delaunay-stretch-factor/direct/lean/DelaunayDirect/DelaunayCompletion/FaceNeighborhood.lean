module

public import DelaunayDirect.DelaunayCompletion.FacePreimage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Filter Set Topology

variable {A B C p : Pt}

theorem eventually_orient_pos (hp : 0 < orient A B p) :
    ∀ᶠ q in 𝓝 p, 0 < orient A B q := by
  have cont : Continuous (orient A B) := by
    rw [show orient A B = fun q => edgeFunctional A B A - edgeFunctional A B q from
      funext (orient_eq_edgeFunctional A B)]
    exact continuous_const.sub (edgeFunctional A B).continuous
  exact (cont.tendsto p).eventually_const_lt hp

namespace PositiveTriangle

local notation "T" => convexHull ℝ ({(A), B, C} : Set Pt)

variable (pos : 0 < orient A B C)
include pos

theorem mem_iff_orient :
    p ∈ T ↔ 0 ≤ orient A B p ∧ 0 ≤ orient B C p ∧ 0 ≤ orient C A p := by
  refine ⟨fun hp => ⟨hull_left pos 0 p hp, hull_left pos 1 p hp, hull_left pos 2 p hp⟩, ?_⟩
  rintro ⟨ab, bc, ca⟩
  let w : Fin 3 → ℝ := ![orient B C p, orient C A p, orient A B p]
  let v : Fin 3 → Pt := ![A, B, C]
  have hn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    exacts [bc, ca, ab]
  have total : orient B C p + orient C A p + orient A B p = orient A B C := by
    unfold orient
    ring
  have sum : ∑ i, w i = orient A B C := by rw [Fin.sum_univ_three]; exact total
  have gen : ∀ i ∈ Finset.univ, v i ∈ T := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [v]
  have eq : ∑ i, w i • v i = orient A B C • p := by
    rw [Fin.sum_univ_three]
    change orient B C p • A + orient C A p • B + orient A B p • C = _
    rw [← sub_sub_cancel (orient A B C • B) (orient A B C • p), ← smul_sub,
      orient_resolve, ← total, add_smul, add_smul, smul_sub, smul_sub]
    abel
  have hit := (convex_convexHull ℝ _).centerMass_mem hn (pos.trans_eq sum.symm) gen
  rwa [Finset.centerMass, sum, eq, inv_smul_smul₀ pos.ne'] at hit

theorem mem_interior_iff_orient :
    p ∈ interior T ↔ 0 < orient A B p ∧ 0 < orient B C p ∧ 0 < orient C A p := by
  refine ⟨fun hp => ⟨interior_left pos 0 p hp, interior_left pos 1 p hp,
    interior_left pos 2 p hp⟩, ?_⟩
  rintro ⟨ab, bc, ca⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_orient_pos ab, eventually_orient_pos bc,
    eventually_orient_pos ca] with q h₁ h₂ h₃
  exact (mem_iff_orient pos).mpr ⟨h₁.le, h₂.le, h₃.le⟩

theorem openSegment_strict (hp : p ∈ openSegment ℝ A B) :
    0 < orient B C p ∧ 0 < orient C A p := by
  obtain ⟨a, b, ha, hb, sum, rfl⟩ := hp
  have combo (X Y : Pt) : orient X Y (a • A + b • B) =
      a * orient X Y A + b * orient X Y B := by
    simp only [orient_eq_edgeFunctional, map_add, map_smul, smul_eq_mul,
      mul_sub, sub_add_sub_comm, ← add_mul, sum, one_mul]
  rw [combo, combo, orient_eq_zero_of_mem_segment (left_mem_segment ℝ B C),
    orient_eq_zero_of_mem_segment (right_mem_segment ℝ C A), ← orient_cyclic A B C,
    orient_cyclic C A B, mul_zero, mul_zero, add_zero, zero_add]
  exact ⟨mul_pos ha pos, mul_pos hb pos⟩

theorem nhdsWithin_openSegment (hp : p ∈ openSegment ℝ A B) :
    𝓝[T] p = 𝓝[{q | 0 ≤ orient A B q}] p := by
  obtain ⟨bc, ca⟩ := openSegment_strict pos hp
  rw [nhdsWithin_eq_iff_eventuallyEqSet, eventuallyEqSet_iff]
  filter_upwards [eventually_orient_pos bc, eventually_orient_pos ca] with q hbc hca
  rw [mem_iff_orient pos, and_iff_left (And.intro hbc.le hca.le)]

end PositiveTriangle

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {f : ι × ι × ι} {w : ι → ℝ} {U : Set (ι → ℝ)}

section Face

variable (hf : f ∈ F) (pos : 0 < orient (P f.1) (P f.2.1) (P f.2.2))
  (hw : w ∈ simplex (corners f))
include hf pos hw

theorem map_nhdsWithin_face :
    map (positionMap F P) (𝓝[simplex (corners f)] w) =
      𝓝[faceRegion P f] (positionMap F P w) := by
  let e := faceHomeomorph hf pos
  let u : simplex (corners f) := ⟨w, hw⟩
  rw [nhdsWithin_eq_map_subtypeVal hw, map_map]
  calc
    _ = map Subtype.val (map e (𝓝 u)) := by rw [map_map]; rfl
    _ = _ := by rw [e.map_nhds_eq, map_nhds_subtypeVal]; rfl

theorem image_mem_nhdsWithin_face (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝[faceRegion P f] (positionMap F P w) := by
  rw [← map_nhdsWithin_face hf pos hw]
  have sub : simplex (corners f) ⊆ realization F :=
    fun _ hv => mem_realization.mpr ⟨f, hf, hv⟩
  exact image_mem_map (nhdsWithin_mono w sub hU)

theorem positionMap_mem_interior_iff :
    positionMap F P w ∈ interior (faceRegion P f) ↔
      0 < w f.1 ∧ 0 < w f.2.1 ∧ 0 < w f.2.2 := by
  obtain ⟨ha, hb, hc⟩ := positionMap_face_weights hf pos hw
  rw [faceRegion, PositiveTriangle.mem_interior_iff_orient pos, ha, hb, hc,
    div_pos_iff_of_pos_right pos, div_pos_iff_of_pos_right pos, div_pos_iff_of_pos_right pos]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

theorem image_mem_nhds_of_face (weights : 0 < w f.1 ∧ 0 < w f.2.1 ∧ 0 < w f.2.2)
    (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝 (positionMap F P w) :=
  nhds_of_nhdsWithin_of_nhds
    (mem_interior_iff_mem_nhds.mp ((positionMap_mem_interior_iff hf pos hw).mpr weights))
    (image_mem_nhdsWithin_face hf pos hw hU)

end Face

variable {a b c d : ι}

theorem Incident.positionMap_mem_openSegment (inc : Incident F a b c) (P : ι → Pt)
    (hw : w ∈ openSegment ℝ (basisVertex a) (basisVertex b)) :
    positionMap F P w ∈ openSegment ℝ (P a) (P b) := by
  obtain ⟨r, t, hr, ht, sum, rfl⟩ := hw
  rw [map_add, map_smul, map_smul, positionMap_basisVertex P inc.mem_vertices.1,
    positionMap_basisVertex P inc.mem_vertices.2.1]
  exact ⟨r, t, hr, ht, sum, rfl⟩

omit [DecidableEq ι] in
theorem Incident.exists_reverse (inc : Incident F a b c) (unique : UniqueTraversals F)
    (hne : ¬ Exposed F a b) : ∃ d, Incident F b a d := by
  by_contra miss
  exact hne ⟨inc.unique_face unique, fun f hf he => miss (he.incident hf)⟩

namespace FaceSigns

variable (signs : FaceSigns F P)
include signs

theorem image_mem_nhdsWithin_incident (inc : Incident F a b c)
    (hw : w ∈ simplex {a, b, c}) (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝[convexHull ℝ ({P a, P b, P c} : Set Pt)] (positionMap F P w) := by
  rcases inc with hf | hf | hf
  · exact image_mem_nhdsWithin_face hf (signs.positive _ hf) hw hU
  · rw [Finset.insert_comm, Finset.pair_comm a c] at hw
    rw [Set.insert_comm, Set.pair_comm (P a) (P c)]
    exact image_mem_nhdsWithin_face hf (signs.positive _ hf) hw hU
  · rw [Finset.pair_comm b c, Finset.insert_comm] at hw
    rw [Set.pair_comm (P b) (P c), Set.insert_comm]
    exact image_mem_nhdsWithin_face hf (signs.positive _ hf) hw hU

theorem image_mem_nhdsWithin_halfPlane (inc : Incident F a b c)
    (hw : w ∈ openSegment ℝ (basisVertex a) (basisVertex b)) (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝[{q | 0 ≤ orient (P a) (P b) q}] (positionMap F P w) := by
  rw [← PositiveTriangle.nhdsWithin_openSegment (signs.incident_pos inc)
    (inc.positionMap_mem_openSegment P hw)]
  have side := openSegment_subset_segment ℝ _ _ hw
  rw [← simplex_pair] at side
  exact signs.image_mem_nhdsWithin_incident inc
    (simplex_mono (by simp [Finset.insert_subset_iff]) side) hU

theorem image_mem_nhds_of_internalEdge (ab : Incident F a b c) (ba : Incident F b a d)
    (hw : w ∈ openSegment ℝ (basisVertex a) (basisVertex b)) (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝 (positionMap F P w) := by
  have cover : univ = {q | 0 ≤ orient (P a) (P b) q} ∪ {q | 0 ≤ orient (P b) (P a) q} := by
    ext q
    simp only [mem_univ, true_iff, mem_union, mem_ofPred_eq, orient_reverse (P a) (P b), neg_nonneg]
    exact le_total _ _
  rw [nhds_eq_nhdsWithin_sup_nhdsWithin _ cover]
  exact ⟨signs.image_mem_nhdsWithin_halfPlane ab hw hU,
    signs.image_mem_nhdsWithin_halfPlane ba (by rwa [openSegment_symm]) hU⟩

theorem image_mem_nhds_of_paired (pair : Paired F a b)
    (hw : w ∈ openSegment ℝ (basisVertex a) (basisVertex b)) (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝 (positionMap F P w) := by
  obtain ⟨_, ab⟩ := exists_incident_iff.mpr pair.1.exists
  obtain ⟨_, ba⟩ := exists_incident_iff.mpr pair.2.exists
  exact signs.image_mem_nhds_of_internalEdge ab ba hw hU

theorem image_mem_nhds_of_not_vertex (hw : w ∈ realization F)
    (inside : w ∉ sideRealization (Exposed F)) (notVertex : w ∉ range basisVertex)
    (hU : U ∈ 𝓝[realization F] w) : positionMap F P '' U ∈ 𝓝 (positionMap F P w) := by
  have edge {i j k : ι} (inc : Incident F i j k)
      (side : w ∈ segment ℝ (basisVertex i) (basisVertex j)) :
      positionMap F P '' U ∈ 𝓝 (positionMap F P w) := by
    obtain ⟨_, rev⟩ := inc.exists_reverse signs.unique (fun e => inside ⟨i, j, e, side⟩)
    exact signs.image_mem_nhds_of_internalEdge inc rev
      (mem_openSegment_of_ne_left_right (fun eq => notVertex ⟨i, eq⟩)
        (fun eq => notVertex ⟨j, eq⟩) side) hU
  obtain ⟨⟨i, j, k⟩, hf, face⟩ := mem_realization.mp hw
  have inc : Incident F i j k := Or.inl hf
  obtain ⟨ij, jk, ki⟩ := triangle_side_iff (signs.incident_ne inc)
    (signs.incident_ne inc.rotate.rotate).symm (signs.incident_ne inc.rotate) face
  rcases (face.1 i).eq_or_lt with hi | hi
  · exact edge inc.rotate (jk.mpr hi.symm)
  rcases (face.1 j).eq_or_lt with hj | hj
  · exact edge inc.rotate.rotate (ki.mpr hj.symm)
  rcases (face.1 k).eq_or_lt with hk | hk
  · exact edge inc (ij.mpr hk.symm)
  exact image_mem_nhds_of_face hf (signs.positive _ hf) face ⟨hi, hj, hk⟩ hU

end FaceSigns
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
