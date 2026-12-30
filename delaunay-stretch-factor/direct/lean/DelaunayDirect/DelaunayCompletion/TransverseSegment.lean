module

public import DelaunayDirect.DelaunayCompletion.HullInterpolation

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set Topology
open AffineMap (lineMap)

theorem exists_transverse_start {U S : Set Pt} (op : IsOpen U) (hne : U.Nonempty)
    (q : Pt) (fin : S.Finite) (nz : ∀ v ∈ S, v ≠ 0) :
    ∃ p ∈ U, ∀ v ∈ S, det₂ (q - p) v ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨d, _, tr⟩ := exists_transverse_direction fin nz
  have cont : Continuous (fun t : ℝ => t • d + a) :=
    (continuous_id.smul continuous_const).add continuous_const
  have near : (fun t : ℝ => t • d + a) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (op.preimage cont).mem_nhds (by simpa using ha)
  obtain ⟨t, ht, miss⟩ := (infinite_of_mem_nhds _ near).exists_notMem_finite
    (fin.image fun v => det₂ v (q - a) / det₂ v d)
  refine ⟨t • d + a, ht, fun v hv eq => miss ⟨v, hv, ?_⟩⟩
  have ne : det₂ v d ≠ 0 := by rw [det₂_swap]; exact neg_ne_zero.mpr (tr v hv)
  rw [det₂_swap, neg_eq_zero, add_comm _ a, ← sub_sub, det₂_sub_right, det₂_smul_right,
    sub_eq_zero] at eq
  exact (div_eq_iff ne).mpr eq

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {f : ι × ι × ι} {i j : ι} {p : Pt} {e : ι × ι} {t u : ℝ}

structure TransverseSegment (F : Finset (ι × ι × ι)) (P : ι → Pt)
    (f : ι × ι × ι) (i : ι) (p : Pt) : Prop where
  face : f ∈ F
  site : i ∈ vertices F
  outside : P i ∉ faceRegion P f
  start : p ∈ interior (faceRegion P f)
  off : OffEdges F P p
  transverse : ∀ e ∈ directedSides F, det₂ (P i - p) (P e.2 - P e.1) ≠ 0
  vertex : ∀ j ∈ vertices F, j ≠ i → det₂ (P i - p) (P j - p) ≠ 0

theorem FaceSigns.exists_transverseSegment (signs : FaceSigns F P)
    (inj : InjOn P (vertices F)) (hf : f ∈ F) (hi : i ∈ vertices F)
    (outside : P i ∉ faceRegion P f) :
    ∃ p, TransverseSegment F P f i p := by
  let sides := (fun e : ι × ι => P e.2 - P e.1) '' (directedSides F : Set (ι × ι))
  let sites := (fun j => P j - P i) '' ((vertices F).erase i : Set ι)
  have fin : (sides ∪ sites).Finite :=
    ((directedSides F).finite_toSet.image _).union (((vertices F).erase i).finite_toSet.image _)
  have nz : ∀ v ∈ sides ∪ sites, v ≠ 0 := by
    rintro _ (⟨e, he, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain ⟨_, inc⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
      exact sub_ne_zero.mpr (ne_of_orient_ne_zero (signs.incident_pos inc).ne').symm
    · obtain ⟨ne, hv⟩ := Finset.mem_erase.mp hj
      exact sub_ne_zero.mpr (fun eq => ne (inj hv hi eq))
  have inside : (interior (faceRegion P f)).Nonempty :=
    PositiveTriangle.interior_nonempty (signs.positive f hf)
  obtain ⟨p, ⟨hp, off⟩, tr⟩ := exists_transverse_start
    (isOpen_interior.inter (isOpen_offEdges F P))
    ((dense_offEdges F P).inter_open_nonempty _ isOpen_interior inside) (P i) fin nz
  refine ⟨p, hf, hi, outside, hp, off, fun e he => tr _ (Or.inl ⟨e, he, rfl⟩), ?_⟩
  intro j hj ne
  have h := tr (P j - P i) (Or.inr ⟨j, Finset.mem_erase.mpr ⟨ne, hj⟩, rfl⟩)
  rwa [← sub_sub_sub_cancel_right (P j) (P i) p, det₂_sub_right, det₂_self, sub_zero] at h

theorem not_offEdges_iff :
    ¬ OffEdges F P p ↔ ∃ e ∈ directedSides F, p ∈ segment ℝ (P e.1) (P e.2) := by
  simp [OffEdges]

namespace TransverseSegment

variable (seg : TransverseSegment F P f i p)
include seg

theorem ne : p ≠ P i :=
  fun eq => seg.outside (eq ▸ interior_subset seg.start)

theorem site_iff (hj : j ∈ vertices F) :
    lineMap p (P i) t = P j ↔ t = 1 ∧ j = i := by
  constructor
  · intro eq
    by_cases same : j = i
    · subst j
      exact ⟨AffineMap.lineMap_injective ℝ seg.ne
        (eq.trans (AffineMap.lineMap_apply_one p (P i)).symm), rfl⟩
    · exact (ne_point_on_line (seg.vertex j hj same) t eq.symm).elim
  · rintro ⟨rfl, rfl⟩
    exact AffineMap.lineMap_apply_one _ _

theorem misses_vertices (ht : t < 1) :
    lineMap p (P i) t ∉ P '' (vertices F : Set ι) := by
  rintro ⟨j, hj, eq⟩
  exact ht.ne ((seg.site_iff hj).mp eq.symm).1

theorem face_exit (signs : FaceSigns F P) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      (∀ t : ℝ, 0 ≤ t → (lineMap p (P i) t ∈ faceRegion P f ↔ t ≤ r)) ∧
      (∀ t : ℝ, 0 ≤ t → (lineMap p (P i) t ∈ interior (faceRegion P f) ↔ t < r)) ∧
      ¬ OffEdges F P (lineMap p (P i) r) := by
  have start : (0 : ℝ) • (P i - p) + p ∈ interior (faceRegion P f) := by simpa using seg.start
  obtain ⟨a, r, sec⟩ := exists_lineSection (H := faceRegion P f) (convex_convexHull ℝ _)
    (PositiveTriangle.compact _ _ _) (sub_ne_zero.mpr seg.ne.symm) ⟨0, start⟩
  obtain ⟨ha, hr⟩ := (sec.interior_iff 0).mp start
  have early : r < 1 := by
    refine lt_of_not_ge fun late => seg.outside ?_
    simpa using (sec.mem_iff 1).mpr ⟨(ha.trans zero_lt_one).le, late⟩
  refine ⟨r, ⟨hr, early⟩, fun t ht => (sec.mem_iff t).trans (and_iff_right (ha.le.trans ht)),
    fun t ht => (sec.interior_iff t).trans (and_iff_right (ha.trans_le ht)), fun off => ?_⟩
  exact ((sec.frontier_iff r).mpr (Or.inr rfl)).2 ((off.mem_faceRegion_iff signs seg.face).mp
    ((sec.mem_iff r).mpr ⟨sec.lt.le, le_rfl⟩))

theorem hit_time (he : e ∈ directedSides F)
    (hit : lineMap p (P i) t ∈ segment ℝ (P e.1) (P e.2)) :
    t = orient (P e.1) (P e.2) p / det₂ (P i - p) (P e.2 - P e.1) := by
  rw [eq_div_iff (seg.transverse e he)]
  simpa only [zero_smul, zero_add, sub_zero] using
    (orient_along_hit (p := p) (d := P i - p) (t := t) hit 0).symm

theorem param_unique (he : e ∈ directedSides F)
    (ht : lineMap p (P i) t ∈ segment ℝ (P e.1) (P e.2))
    (hu : lineMap p (P i) u ∈ segment ℝ (P e.1) (P e.2)) : t = u :=
  (seg.hit_time he ht).trans (seg.hit_time he hu).symm

theorem finite_hitTimes :
    {t : ℝ | ¬ OffEdges F P (lineMap p (P i) t)}.Finite := by
  refine ((directedSides F).finite_toSet.image fun e =>
    orient (P e.1) (P e.2) p / det₂ (P i - p) (P e.2 - P e.1)).subset ?_
  intro t ht
  obtain ⟨e, he, hit⟩ := not_offEdges_iff.mp ht
  exact ⟨e, he, (seg.hit_time he hit).symm⟩

theorem side_of_hit (he : e ∈ directedSides F) (ht : t ≠ 1)
    (hit : lineMap p (P i) t ∈ segment ℝ (P e.1) (P e.2)) :
    TransverseSide p (P i - p) (P e.1) (P e.2) := by
  have miss : P i ∉ segment ℝ (P e.1) (P e.2) :=
    fun h => ht (seg.param_unique he hit (by rwa [AffineMap.lineMap_apply_one]))
  obtain ⟨_, inc⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
  obtain ⟨ha, hb, _⟩ := inc.mem_vertices
  refine ⟨seg.off e he, seg.transverse e he, seg.vertex _ ha ?_, seg.vertex _ hb ?_⟩
  · exact fun eq => miss (eq ▸ left_mem_segment ℝ (P e.1) (P e.2))
  · exact fun eq => miss (eq ▸ right_mem_segment ℝ (P e.1) (P e.2))

theorem hit_before (he : e ∈ directedSides F) (ht : t ∈ Ico 0 1)
    (hit : lineMap p (P i) t ∈ segment ℝ (P e.1) (P e.2)) :
    0 < t ∧ lineMap p (P i) t ∈ openSegment ℝ (P e.1) (P e.2) ∧
      ∃! v : ℝ, v ∈ Ioo 0 1 ∧ lineMap (P e.1) (P e.2) v = lineMap p (P i) t := by
  have side := seg.side_of_hit he ht.2.ne hit
  exact ⟨side.param_pos ht.1 hit, side.mem_open (t := t) hit, side.step_param (t := t) hit⟩

end TransverseSegment

private theorem near_side {A B C q : Pt} (pos : 0 < orient A B C)
    (hit : lineMap p q t ∈ openSegment ℝ A B) :
    ∀ᶠ u : ℝ in 𝓝 t, lineMap p q u ∈ convexHull ℝ ({A, B, C} : Set Pt) ↔
      0 ≤ (t - u) * det₂ (q - p) (B - A) := by
  obtain ⟨bc, ca⟩ := PositiveTriangle.openSegment_strict pos hit
  have cont : Continuous (lineMap p q : ℝ → Pt) := AffineMap.lineMap_continuous
  filter_upwards [(cont.tendsto t).eventually (eventually_orient_pos bc),
    (cont.tendsto t).eventually (eventually_orient_pos ca)] with u hbc hca
  have eq : orient A B (lineMap p q u) = (t - u) * det₂ (q - p) (B - A) :=
    orient_along_hit (t := t) (d := q - p) (p := p) (openSegment_subset_segment ℝ A B hit) u
  rw [PositiveTriangle.mem_iff_orient pos, and_iff_left (And.intro hbc.le hca.le), eq]

omit [DecidableEq ι] in
theorem FaceSigns.crossing_faces {x y z r : ι} {q : Pt} (signs : FaceSigns F P)
    (xy : Incident F x y z) (yx : Incident F y x r)
    (hit : lineMap p q t ∈ openSegment ℝ (P x) (P y))
    (dir : 0 < det₂ (q - p) (P y - P x)) :
    ∀ᶠ u : ℝ in 𝓝 t, (lineMap p q u ∈ faceRegion P (x, y, z) ↔ u ≤ t) ∧
      (lineMap p q u ∈ faceRegion P (y, x, r) ↔ t ≤ u) := by
  have rev : lineMap p q t ∈ openSegment ℝ (P y) (P x) := by rwa [openSegment_symm]
  have swap : det₂ (q - p) (P x - P y) = -det₂ (q - p) (P y - P x) := by
    rw [det₂_sub_right, det₂_sub_right, neg_sub]
  filter_upwards [near_side (signs.incident_pos xy) hit, near_side (signs.incident_pos yx) rev]
    with u left right
  rw [mul_nonneg_iff_of_pos_right dir, sub_nonneg] at left
  rw [swap, mul_neg, ← neg_mul, neg_sub, mul_nonneg_iff_of_pos_right dir, sub_nonneg] at right
  exact ⟨left, right⟩

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)
local notation "H" => convexHull ℝ (range (Q ∘ ExchangeState.V (ExchangeState.run s M rs ws)))

theorem exists_transverseSegment (hf : f ∈ K) (hi : i ∈ vertices K) (ne : i ∉ corners f) :
    ∃ p, TransverseSegment K Q f i p :=
  disk.signs.exists_transverseSegment disk.vertices_injOn hf hi
    (fun inside => ne ((disk.site_mem_face_iff hi hf).mp inside))

variable (seg : TransverseSegment (s.run M rs ws).faces (s.run M rs ws).P f i p)
include seg

theorem segment_subset_hull : segment ℝ p (Q i) ⊆ H :=
  (convex_convexHull ℝ _).segment_subset
    (disk.faceRegion_subset_hull seg.face (interior_subset seg.start)) (disk.site_mem_hull seg.site)

theorem segment_mem_interior (ht : t ∈ Ico 0 1) : lineMap p (Q i) t ∈ interior H := by
  rw [AffineMap.lineMap_apply_module]
  exact (convex_convexHull ℝ _).combo_interior_self_mem_interior
    (interior_mono (disk.faceRegion_subset_hull seg.face) seg.start) (disk.site_mem_hull seg.site)
    (sub_pos.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem segment_arrival_iff (he : e ∈ directedSides K) :
    {t : ℝ | lineMap p (Q i) t ∈ segment ℝ (Q e.1) (Q e.2)} = {1} ↔
      i = e.1 ∨ i = e.2 := by
  rw [eq_singleton_iff_unique_mem, mem_ofPred_eq]
  refine (and_iff_left_of_imp fun hit _ ht => seg.param_unique he ht hit).trans ?_
  rw [AffineMap.lineMap_apply_one, disk.site_mem_segment_iff seg.site he]

theorem segment_hit_paired (he : e ∈ directedSides K) (ht : t ∈ Ico 0 1)
    (hit : lineMap p (Q i) t ∈ segment ℝ (Q e.1) (Q e.2)) : Paired K e.1 e.2 := by
  obtain ⟨_, inc⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
  have inside := disk.segment_mem_interior seg ht
  obtain ⟨_, _, _, blocks⟩ := disk.directionBlocks
  rw [blocks.boundary_hull disk.lifted] at inside
  have internal : ¬ Exposed K e.1 e.2 := fun ex =>
    (blocks.exposed_interior_left disk.lifted ex inside).ne' (orient_eq_zero_of_mem_segment hit)
  obtain ⟨_, rev⟩ := inc.exists_reverse disk.signs.unique internal
  exact ⟨inc.unique_face disk.signs.unique, rev.unique_face disk.signs.unique⟩

theorem segment_crossing (ht : t ∈ Ico 0 1) (hit : ¬ OffEdges K Q (lineMap p (Q i) t)) :
    0 < t ∧ ∃ x y z r, Incident K x y z ∧ Incident K y x r ∧
      lineMap p (Q i) t ∈ openSegment ℝ (Q x) (Q y) ∧
      0 < det₂ (Q i - p) (Q y - Q x) := by
  obtain ⟨e, he, side⟩ := not_offEdges_iff.mp hit
  obtain ⟨pos, mid, _⟩ := seg.hit_before he ht side
  obtain ⟨forward, reverse⟩ := disk.segment_hit_paired seg he ht side
  obtain ⟨z, xy⟩ := exists_incident_iff.mpr forward.exists
  obtain ⟨r, yx⟩ := exists_incident_iff.mpr reverse.exists
  refine ⟨pos, ?_⟩
  rcases lt_or_gt_of_ne (seg.transverse e he) with neg | dir
  · refine ⟨_, _, r, z, yx, xy, by rwa [openSegment_symm], ?_⟩
    rw [det₂_sub_right, sub_pos]
    rwa [det₂_sub_right, sub_neg] at neg
  · exact ⟨_, _, z, r, xy, yx, mid, dir⟩

end SortedDisk
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
