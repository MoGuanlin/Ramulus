module

public import DelaunayDirect.LowerGP.LiftTriple
public import DelaunayDirect.LowerGP.FaceCircle
import DelaunayDirect.LowerGP.CircleOrder
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.GDelta.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

instance Face.instFinite {α : Type*} [Finite α] : Finite (Face α) :=
  Finite.of_injective (fun G => (G.src, G.dst, G.apex)) (by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    simpa using h)

namespace LiftMinimum

variable {S : Finset Point} {G : Face S} {v : S} {x : Point}

def corners (G : Face S) : Finset S := {G.src, G.dst, G.apex}

@[simp] theorem mem_corners : v ∈ corners G ↔ v = G.src ∨ v = G.dst ∨ v = G.apex := by
  simp [corners]

theorem corners_rot (G : Face S) : corners G.rot = corners G := by
  change {G.dst, G.apex, G.src} = ({G.src, G.dst, G.apex} : Finset S)
  rw [Finset.pair_comm G.apex, Finset.insert_comm G.dst]

theorem hull_eq_convexHull_corners (G : Face S) :
    (G.map site).hull = convexHull ℝ (Subtype.val '' (corners G : Set S)) := by
  simp only [corners, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton]
  rfl

theorem hull_subset_convexHull (G : Face S) :
    (G.map site).hull ⊆ convexHull ℝ (S : Set Point) := by
  rw [hull_eq_convexHull_corners]
  exact convexHull_mono (image_subset_iff.mpr fun v _ => v.property)

structure Supported (G : Face S) : Prop where
  clockwise : (G.map site).Clockwise
  heightPlane_lt_norm_sq : ∀ ⦃v : S⦄, v ∉ corners G →
    (G.map site).heightPlane v < ‖(v : Point)‖ ^ 2

namespace Supported

variable (H : Supported G)
include H

theorem heightPlane_eq_norm_sq_iff :
    (G.map site).heightPlane v = ‖(v : Point)‖ ^ 2 ↔ v ∈ corners G := by
  refine ⟨fun he => by_contra fun hv => (H.heightPlane_lt_norm_sq hv).ne he, fun hv => ?_⟩
  rcases mem_corners.mp hv with rfl | rfl | rfl
  · exact (G.map site).heightPlane_src
  · exact (G.map site).heightPlane_dst
  · exact H.clockwise.heightPlane_apex

theorem heightPlane_le_norm_sq (v : S) : (G.map site).heightPlane v ≤ ‖(v : Point)‖ ^ 2 := by
  by_cases hv : v ∈ corners G
  · exact (H.heightPlane_eq_norm_sq_iff.mpr hv).le
  exact (H.heightPlane_lt_norm_sq hv).le

theorem mem_circumcircle_iff : (v : Point) ∈ (G.map site).circumcircle ↔ v ∈ corners G :=
  ((G.map site).mem_circumcircle_iff _).trans H.heightPlane_eq_norm_sq_iff

theorem emptyCircle : EmptyCircle S (G.map site).circumcircle :=
  fun v => ((G.map site).circumcircle_radius_le_dist_iff _).mpr (H.heightPlane_le_norm_sq v)

theorem rot : Supported G.rot := by
  refine ⟨H.clockwise.rot, fun v hv => ?_⟩
  rw [corners_rot] at hv
  rw [Face.map_rot, H.clockwise.heightPlane_rot]
  exact H.heightPlane_lt_norm_sq hv

end Supported

theorem supported_of_heightPlane_le_norm_sq (hS : GeneralPosition S)
    (hG : (G.map site).Clockwise) (hle : ∀ v : S, (G.map site).heightPlane v ≤ ‖(v : Point)‖ ^ 2) :
    Supported G := by
  refine ⟨hG, fun v hv => (hle v).lt_of_ne fun he => ?_⟩
  simp only [mem_corners, not_or] at hv
  exact hS.no_four G.src G.dst G.apex v (Subtype.coe_ne_coe.mp hG.src_point_ne_dst_point)
    (Subtype.coe_ne_coe.mp hG.rot.rot.src_point_ne_dst_point.symm) (Ne.symm hv.1)
    (Subtype.coe_ne_coe.mp hG.rot.src_point_ne_dst_point) (Ne.symm hv.2.1) (Ne.symm hv.2.2)
    ((hG.cospherical_iff_mem_circumcircle v).mpr (((G.map site).mem_circumcircle_iff v).mpr he))

theorem exists_supported_of_mem_offSegments (hS : GeneralPosition S)
    (hx : x ∈ convexHull ℝ (S : Set Point)) (hoff : x ∈ offSegments S) :
    ∃ G : Face S, Supported G ∧ positiveSites (weights hx) = corners G ∧
      x ∈ interior (G.map site).hull := by
  obtain ⟨G, hs, hG, hi, hle⟩ := exists_supporting_triangle hx hoff
  exact ⟨G, supported_of_heightPlane_le_norm_sq hS hG hle, hs, hi⟩

theorem interior_segment_eq_empty (a b : Point) : interior (segment ℝ a b) = ∅ := by
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same, interior_singleton]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hi
  obtain ⟨x, hx, hn⟩ := exists_mem_interior_orient_ne hi hab
  exact hn (orient_eq_zero_of_mem_segment (interior_subset hx))

theorem isOpen_dense_offSegments (S : Finset Point) :
    IsOpen (offSegments S) ∧ Dense (offSegments S) := by
  have he : offSegments S = (⋃ a : S, ⋃ b : S, segment ℝ (a : Point) (b : Point))ᶜ := by
    ext x
    simp only [offSegments, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  have hc (a b : Point) : IsClosed (segment ℝ a b) := by
    rw [← convexHull_pair]
    exact ((finite_singleton b).insert a).isClosed_convexHull ℝ
  rw [he, ← isClosed_isNowhereDense_iff_compl]
  exact ⟨isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => hc a b,
    IsNowhereDense.iUnion fun a => IsNowhereDense.iUnion fun b =>
      (hc a b).isNowhereDense_iff.mpr (interior_segment_eq_empty a b)⟩

theorem interior_convexHull_nonempty (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    (interior (convexHull ℝ (S : Set Point))).Nonempty := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ :=
    Fintype.two_lt_card_iff.mp (show 2 < Fintype.card S by rwa [Fintype.card_coe])
  have hn : orient a b c ≠ 0 := mt orient_eq_zero_iff_collinear.mp (hS.no_three a b c hab hac hbc)
  have hc : ∃ G : Face S, (G.map site).Clockwise := by
    rcases hn.lt_or_gt with ho | ho
    · exact ⟨⟨a, b, c⟩, ho⟩
    exact ⟨⟨b, a, c⟩, (orient_swap_left a b c).trans_lt (neg_neg_of_pos ho)⟩
  obtain ⟨G, hG⟩ := hc
  exact hG.interior_hull_nonempty.mono (interior_mono (hull_subset_convexHull G))

theorem closure_convexHull_inter_offSegments (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    closure (convexHull ℝ (S : Set Point) ∩ offSegments S) = convexHull ℝ (S : Set Point) := by
  have hc := S.finite_toSet.isClosed_convexHull ℝ
  have hi := (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    (interior_convexHull_nonempty hS hcard)
  refine Subset.antisymm (closure_minimal inter_subset_left hc) ?_
  calc
    convexHull ℝ (S : Set Point) = closure (interior (convexHull ℝ (S : Set Point))) :=
      (hi.trans hc.closure_eq).symm
    _ ⊆ _ := closure_minimal
      (((isOpen_dense_offSegments S).2.open_subset_closure_inter isOpen_interior).trans
        (closure_mono (inter_subset_inter_left _ interior_subset))) isClosed_closure

theorem convexHull_eq_iUnion_supported_hulls (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    convexHull ℝ (S : Set Point) =
      ⋃ G : {G : Face S // Supported G}, (G.val.map site).hull := by
  refine Subset.antisymm ?_ (iUnion_subset fun G => hull_subset_convexHull G.val)
  rw [← closure_convexHull_inter_offSegments hS hcard]
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => (Face.isCompact_hull _).isClosed)
  rintro x ⟨hx, hoff⟩
  obtain ⟨G, hG, -, hi⟩ := exists_supported_of_mem_offSegments hS hx hoff
  exact mem_iUnion.mpr ⟨⟨G, hG⟩, interior_subset hi⟩

theorem mem_convexHull_iff_exists_supported (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    x ∈ convexHull ℝ (S : Set Point) ↔ ∃ G : Face S, Supported G ∧ x ∈ (G.map site).hull := by
  simp only [convexHull_eq_iUnion_supported_hulls hS hcard, mem_iUnion, Subtype.exists, exists_prop]

end LiftMinimum

end DelaunayDirect.LowerGP
