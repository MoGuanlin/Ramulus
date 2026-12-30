module

public import DelaunayDirect.DelaunayCompletion.TransverseSegment
public import DelaunayDirect.DelaunayCompletion.FiniteSlopes

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces.SortedDisk

open Set Filter Topology Real
open AffineMap (lineMap)
open scoped EuclideanGeometry

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  {f g : ι × ι × ι} {i : ι} {p : Pt} {a t c : ℝ}
  (disk : SortedDisk F P b M h β s rs ws)
  (seg : TransverseSegment (s.run M rs ws).faces (s.run M rs ws).P f i p)
include disk seg

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)
local notation "γ" => lineMap p (Q i)

def segmentHeight : ℝ → ℝ :=
  IccExtend (zero_le_one : (0 : ℝ) ≤ 1) fun u =>
    disk.hullHeight ⟨γ u.val, disk.segment_subset_hull seg (lineMap_mem_segment ℝ _ _ u.property)⟩

theorem continuous_segmentHeight : Continuous (disk.segmentHeight seg) := by
  apply continuous_IccExtend_iff.mpr
  exact disk.continuous_hullHeight.comp
    ((AffineMap.lineMap_continuous.comp continuous_subtypeVal).subtype_mk _)

theorem segmentHeight_eq (ht : t ∈ Icc 0 1) :
    disk.segmentHeight seg t =
      disk.hullHeight ⟨γ t, disk.segment_subset_hull seg (lineMap_mem_segment ℝ _ _ ht)⟩ :=
  IccExtend_of_mem _ _ ht

theorem segmentHeight_face (ht : t ∈ Icc 0 1) (hg : g ∈ K) (hp : γ t ∈ faceRegion Q g) :
    disk.segmentHeight seg t = facePlane Q g (γ t) := by
  rw [disk.segmentHeight_eq seg ht]
  exact disk.hullHeight_face hg hp

theorem segmentHeight_zero : disk.segmentHeight seg 0 = facePlane Q f p := by
  have start : γ (0 : ℝ) ∈ faceRegion Q f := by
    rw [AffineMap.lineMap_apply_zero]
    exact interior_subset seg.start
  rw [disk.segmentHeight_face seg (left_mem_Icc.mpr zero_le_one) seg.face start,
    AffineMap.lineMap_apply_zero]

theorem segmentHeight_one : disk.segmentHeight seg 1 = ‖Q i‖ ^ 2 := by
  rw [disk.segmentHeight_eq seg (right_mem_Icc.mpr zero_le_one)]
  convert disk.hullHeight_site seg.site using 2
  exact Subtype.ext (AffineMap.lineMap_apply_one _ _)

theorem segment_face (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1)
    (off : ∀ u ∈ Ioo a c, OffEdges K Q (γ u)) :
    ∃! g, g ∈ K ∧ MapsTo γ (Ioo a c) (interior (faceRegion Q g)) ∧
      MapsTo γ (Icc a c) (faceRegion Q g) := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hac
  have inside := disk.segment_mem_interior seg
    (t := u) ⟨ha.trans hu.1.le, hu.2.trans_le hc⟩
  obtain ⟨g, ⟨hg, hgu⟩, unique⟩ := (disk.face_count (off u hu)).1 inside
  have cl : IsClosed (faceRegion Q g) := (PositiveTriangle.compact _ _ _).isClosed
  have cont : Continuous (γ : ℝ → Pt) := AffineMap.lineMap_continuous
  have sub : Ioo a c ⊆ γ ⁻¹' interior (faceRegion Q g) := by
    apply isPreconnected_Ioo.subset_of_closure_inter_subset (isOpen_interior.preimage cont)
      ⟨u, hu, ((off u hu).mem_faceRegion_iff disk.signs hg).mp hgu⟩
    rintro v ⟨lim, hv⟩
    exact ((off v hv).mem_faceRegion_iff disk.signs hg).mp
      (closure_minimal (preimage_mono interior_subset) (cl.preimage cont) lim)
  have maps : MapsTo γ (Ioo a c) (faceRegion Q g) := fun _ hv => interior_subset (sub hv)
  refine ⟨g, ⟨hg, sub, ?_⟩, fun j hj => unique j ⟨hj.1, hj.2.2 (Ioo_subset_Icc_self hu)⟩⟩
  rw [← closure_Ioo hac.ne]
  exact maps.closure_left cont cl

theorem segment_slope_face (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1)
    (hg : g ∈ K) (left : γ a ∈ faceRegion Q g) (right : γ c ∈ faceRegion Q g) :
    slope (disk.segmentHeight seg) a c = (facePlane Q g).linear (Q i - p) :=
  slope_eq_linear_of_endpoints (P := p) hac
    (disk.segmentHeight_face seg ⟨ha, hac.le.trans hc⟩ hg left)
    (disk.segmentHeight_face seg ⟨ha.trans hac.le, hc⟩ hg right)

theorem segmentHeight_affine (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1)
    (off : ∀ u ∈ Ioo a c, OffEdges K Q (γ u)) :
    ∃ g ∈ K, MapsTo γ (Icc a c) (faceRegion Q g) ∧
      EqOn (disk.segmentHeight seg) (facePlane Q g ∘ γ) (Icc a c) ∧
      ∀ ⦃u v : ℝ⦄, a ≤ u → u < v → v ≤ c →
        slope (disk.segmentHeight seg) u v = (facePlane Q g).linear (Q i - p) := by
  obtain ⟨g, ⟨hg, _, maps⟩, _⟩ := disk.segment_face seg ha hac hc off
  refine ⟨g, hg, maps, fun _ hu => disk.segmentHeight_face seg
    (Icc_subset_Icc ha hc hu) hg (maps hu), fun u v hu huv hv => ?_⟩
  exact disk.segment_slope_face seg (ha.trans hu) huv (hv.trans hc) hg
    (maps ⟨hu, huv.le.trans hv⟩) (maps ⟨hu.trans huv.le, hv⟩)

theorem segment_first_slope :
    ∃ t ∈ Ioo (0 : ℝ) 1, ¬ OffEdges K Q (γ t) ∧ (∀ u ∈ Ioo 0 t, OffEdges K Q (γ u)) ∧
      slope (disk.segmentHeight seg) 0 t = (facePlane Q f).linear (Q i - p) := by
  obtain ⟨r, hr, closed, _, hit⟩ := seg.face_exit disk.signs
  have fin := seg.finite_hitTimes.inter_of_right (Ioo 0 1)
  obtain ⟨t, ⟨ht, side⟩, first⟩ := fin.isCompact.exists_isLeast ⟨r, hr, hit⟩
  refine ⟨t, ht, side, fun u hu => ?_, disk.segment_slope_face seg le_rfl ht.1 ht.2.le seg.face
    ((closed 0 le_rfl).mpr hr.1.le) ((closed t ht.1.le).mpr (first ⟨hr, hit⟩))⟩
  exact not_not.mp fun bad => hu.2.not_ge (first ⟨⟨hu.1, hu.2.trans ht.2⟩, bad⟩)

variable {x y z r : ι}

theorem segmentHeight_eq_foldHeight (ht : t ∈ Ioo 0 1)
    (xy : Incident K x y z) (yx : Incident K y x r)
    (hit : γ t ∈ openSegment ℝ (Q x) (Q y)) (dir : 0 < det₂ (Q i - p) (Q y - Q x)) :
    disk.segmentHeight seg =ᶠ[𝓝 t] foldHeight (Q x) (Q y) (sqNormPlane (Q x) (Q y) (Q z))
      (sqNormPlane (Q y) (Q x) (Q r)) ∘ γ := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, disk.signs.crossing_faces xy yx hit dir]
    with u hu sides
  rw [disk.segmentHeight_eq seg (Ioo_subset_Icc_self hu)]
  apply disk.hullHeight_eq_foldHeight xy yx
  exact (le_total u t).imp sides.1.mpr sides.2.mpr

omit disk seg [DecidableEq ι] in
private theorem slope_congr {G J : ℝ → ℝ} (ha : G a = J a) (hc : G c = J c) :
    slope G a c = slope J a c := by
  rw [slope_def_field, slope_def_field, ha, hc]

theorem segment_crossing_slopes (ha : 0 ≤ a) (hat : a < t) (htc : t < c) (hc : c ≤ 1)
    (before : ∀ u ∈ Ioo a t, OffEdges K Q (γ u))
    (after : ∀ u ∈ Ioo t c, OffEdges K Q (γ u))
    (xy : Incident K x y z) (yx : Incident K y x r)
    (hit : γ t ∈ openSegment ℝ (Q x) (Q y)) (dir : 0 < det₂ (Q i - p) (Q y - Q x)) :
    slope (disk.segmentHeight seg) a t ≤ slope (disk.segmentHeight seg) t c ∧
      (slope (disk.segmentHeight seg) a t = slope (disk.segmentHeight seg) t c ↔
        ∠ (Q x) (Q z) (Q y) + ∠ (Q y) (Q r) (Q x) = π) := by
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hat, htc.trans_le hc⟩
  obtain ⟨_, _, _, _, left⟩ := disk.segmentHeight_affine seg ha hat ht.2.le before
  obtain ⟨_, _, _, _, right⟩ := disk.segmentHeight_affine seg ht.1.le htc hc after
  have near := disk.segmentHeight_eq_foldHeight seg ht xy yx hit dir
  have prev : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo a t := Ioo_mem_nhdsLT hat
  have next : ∀ᶠ v in 𝓝[>] t, v ∈ Ioo t c := Ioo_mem_nhdsGT htc
  obtain ⟨u, hu, eu⟩ := (prev.and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v, hv, ev⟩ := (next.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have pos := disk.signs.incident_pos xy
  have rev := disk.signs.incident_pos yx
  have neg : orient (Q x) (Q y) (Q r) < 0 := by rwa [orient_reverse, neg_lt_zero]
  have tr : det₂ (Q y - Q x) (Q i - p) ≠ 0 := by
    rw [det₂_swap]
    exact neg_ne_zero.mpr dir.ne'
  have test := (sqNormPlane_interpolates pos.ne').transverse_slope_iff
    (sqNormPlane_interpolates rev.ne') pos neg (P := p) (w := Q i - p) hu.2 hv.1
    (orient_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ hit)) tr
  have angle := disk.signs.fold xy yx
  rw [EuclideanGeometry.angle_comm (Q y) (Q r) (Q x)] at angle ⊢
  rw [left le_rfl hat le_rfl, ← left hu.1.le hu.2 le_rfl,
    right le_rfl htc le_rfl, ← right le_rfl hv.1 hv.2.le,
    slope_congr eu near.eq_of_nhds, slope_congr near.eq_of_nhds ev]
  exact ⟨test.1.mpr angle, test.2⟩

theorem segment_slope_mono (ha : 0 ≤ a) (hat : a < t) (htc : t < c) (hc : c ≤ 1) :
    slope (disk.segmentHeight seg) a t ≤ slope (disk.segmentHeight seg) t c := by
  refine slope_mono_of_finite_cuts seg.finite_hitTimes ?_ ha hat htc hc
  intro a t c ha hat htc hc left right
  have before : ∀ u ∈ Ioo a t, OffEdges K Q (γ u) :=
    fun _ hu => not_not.mp (fun hit => disjoint_left.mp left hu hit)
  have after : ∀ u ∈ Ioo t c, OffEdges K Q (γ u) :=
    fun _ hu => not_not.mp (fun hit => disjoint_left.mp right hu hit)
  by_cases off : OffEdges K Q (γ t)
  · have all : ∀ u ∈ Ioo a c, OffEdges K Q (γ u) := by
      intro u hu
      rcases lt_trichotomy u t with lt | rfl | gt
      · exact before u ⟨hu.1, lt⟩
      · exact off
      · exact after u ⟨gt, hu.2⟩
    obtain ⟨_, _, _, _, eq⟩ := disk.segmentHeight_affine seg ha (hat.trans htc) hc all
    rw [eq le_rfl hat htc.le, eq hat.le htc le_rfl]
  obtain ⟨_, x, y, z, r, xy, yx, hit, dir⟩ :=
    disk.segment_crossing seg ⟨ha.trans hat.le, htc.trans_le hc⟩ off
  exact (disk.segment_crossing_slopes seg ha hat htc hc before after xy yx hit dir).1

theorem convexOn_segmentHeight : ConvexOn ℝ (Icc (0 : ℝ) 1) (disk.segmentHeight seg) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc _ _) ?_
  intro a t c ha hc hat htc
  simpa only [slope_def_field] using disk.segment_slope_mono seg ha.1 hat htc hc.2

theorem segment_plane_le : facePlane Q f (Q i) ≤ ‖Q i‖ ^ 2 := by
  obtain ⟨t, ht, _, _, initial⟩ := disk.segment_first_slope seg
  have mono := disk.segment_slope_mono seg le_rfl ht.1 ht.2 le_rfl
  have le := (slope_between ht.1 ht.2 mono).1
  have diff := (facePlane Q f).linear_apply_vsub (Q i) p
  rw [vsub_eq_sub, vsub_eq_sub] at diff
  rw [initial, diff, slope_def_field, disk.segmentHeight_one seg, disk.segmentHeight_zero seg,
    sub_zero, div_one, sub_le_sub_iff_right] at le
  exact le

omit seg in
theorem facePlane_le_sqNorm (hf : f ∈ K) (hi : i ∈ vertices K) :
    facePlane Q f (Q i) ≤ ‖Q i‖ ^ 2 := by
  by_cases corner : i ∈ corners f
  · have eq := disk.hullHeight_face (p := ⟨Q i, disk.site_mem_hull hi⟩) hf
      ((disk.site_mem_face_iff hi hf).mpr corner)
    exact (eq.symm.trans (disk.hullHeight_site hi)).le
  obtain ⟨p, path⟩ := disk.exists_transverseSegment hf hi corner
  exact disk.segment_plane_le path

end DelaunayDirect.DelaunayCompletion.IndexedFaces.SortedDisk
