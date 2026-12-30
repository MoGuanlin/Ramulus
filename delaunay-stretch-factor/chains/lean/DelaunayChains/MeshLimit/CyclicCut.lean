module

public import DelaunayChains.MeshLimit.EmptyChord
public import DelaunayChains.MeshLimit.LiftingCoverage
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

variable {O : Disk} {V : Set Pt} {a b p u v : Pt}

def chordSide (a b : Pt) : Pt →ᵃ[ℝ] ℝ where
  toFun p := (x b - x a) * (y p - y a) - (y b - y a) * (x p - x a)
  linear := (x b - x a) • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1 -
    (y b - y a) • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add]
    simp only [x, y, PiLp.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      PiLp.projₗ_apply, smul_eq_mul]
    ring

theorem chordSide_apply (a b p : Pt) :
    chordSide a b p = (x b - x a) * (y p - y a) - (y b - y a) * (x p - x a) := rfl

@[simp] theorem chordSide_left (a b : Pt) : chordSide a b a = 0 := by
  simp [chordSide_apply]

@[simp] theorem chordSide_right (a b : Pt) : chordSide a b b = 0 := by
  rw [chordSide_apply, mul_comm, sub_self]

theorem chordSide_swap (a b p : Pt) : chordSide b a p = -chordSide a b p := by
  rw [chordSide_apply, chordSide_apply]
  ring

theorem chordSide_eq_zero_iff (hab : a ≠ b) :
    chordSide a b p = 0 ↔ p ∈ line[ℝ, a, b] := by
  have hc : Collinear ℝ {q | chordSide a b q = 0} := by
    by_contra hn
    have he : chordSide a b = 0 :=
      AffineMap.ext_on ((affineSpan_eq_top_iff_not_collinear _).mpr hn) (fun _ h => h)
    have hx := congrArg (fun f : Pt →ᵃ[ℝ] ℝ => f.linear !₂[0, 1]) he
    have hy := congrArg (fun f : Pt →ᵃ[ℝ] ℝ => f.linear !₂[1, 0]) he
    change (x b - x a) * 1 - (y b - y a) * 0 = 0 at hx
    change (x b - x a) * 0 - (y b - y a) * 1 = 0 at hy
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero, sub_eq_zero] at hx hy
    exact hab (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx.symm, hy.symm⟩))
  have h : EqOn (chordSide a b) (0 : Pt →ᵃ[ℝ] ℝ) {a, b} := by
    rintro _ (rfl | rfl) <;> simp
  exact ⟨fun hp => hc.mem_affineSpan_of_mem_of_ne (chordSide_left a b)
    (chordSide_right a b) hp hab, fun hp => AffineMap.eqOn_affineSpan h hp⟩

def cutVertices (V : Set Pt) (a b : Pt) : Set Pt := {p ∈ V | chordSide a b p ≤ 0}

theorem cutVertices_subset (V : Set Pt) (a b : Pt) : cutVertices V a b ⊆ V :=
  fun _ hp => hp.1

theorem mem_cutVertices_swap :
    p ∈ cutVertices V b a ↔ p ∈ V ∧ 0 ≤ chordSide a b p := by
  simp only [cutVertices, mem_ofPred_eq, chordSide_swap a b, neg_nonpos]

theorem cutVertices_union (V : Set Pt) (a b : Pt) :
    cutVertices V a b ∪ cutVertices V b a = V := by
  refine (union_subset (cutVertices_subset ..) (cutVertices_subset ..)).antisymm ?_
  intro p hp
  exact (le_total (chordSide a b p) 0).imp (fun h => ⟨hp, h⟩)
    (fun h => mem_cutVertices_swap.mpr ⟨hp, h⟩)

theorem chordSide_nonpos_on_cut (hp : p ∈ convexHull ℝ (cutVertices V a b)) :
    chordSide a b p ≤ 0 :=
  convexHull_min (s := cutVertices V a b) (fun _ h => h.2)
    (Convex.affine_preimage (chordSide a b) (convex_Iic 0)) hp

theorem mem_of_mem_circle_hull (hV : V ⊆ O.circle) (hc : p ∈ O.circle)
    (hp : p ∈ convexHull ℝ V) : p ∈ V := by
  have hs : convexHull ℝ V ⊆ O.closedDisk :=
    convexHull_min (hV.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  exact extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hs
    ⟨hp, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ hc⟩)

structure CyclicChord (O : Disk) (V : Set Pt) (a b : Pt) : Prop where
  on_circle : V ⊆ O.circle
  left : a ∈ V
  right : b ∈ V
  ne : a ≠ b

theorem EmptyChord.cyclicChord {S : Finset Pt} (h : EmptyChord S O a b) :
    CyclicChord O (O.boundarySites S) a b :=
  ⟨inter_subset_right, h.left, h.right, h.ne⟩

namespace CyclicChord

variable (h : CyclicChord O V a b)

include h

theorem symm : CyclicChord O V b a := ⟨h.on_circle, h.right, h.left, h.ne.symm⟩

theorem cut : CyclicChord O (cutVertices V a b) a b :=
  ⟨(cutVertices_subset ..).trans h.on_circle, ⟨h.left, (chordSide_left ..).le⟩,
    ⟨h.right, (chordSide_right ..).le⟩, h.ne⟩

theorem segment_subset : segment ℝ a b ⊆ convexHull ℝ V :=
  segment_subset_convexHull h.left h.right

theorem hull_inter_line :
    convexHull ℝ V ∩ (line[ℝ, a, b] : Set Pt) = segment ℝ a b := by
  refine Set.Subset.antisymm ?_ (subset_inter h.segment_subset
    (fun _ hp => (mem_segment_iff_wbtw.mp hp).mem_affineSpan))
  rintro p ⟨hp, hl⟩
  have hd : convexHull ℝ V ⊆ O.closedDisk :=
    convexHull_min (h.on_circle.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  have hc := collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a b)
    hl (right_mem_affineSpan_pair ℝ a b)
  exact mem_segment_iff_wbtw.mpr (hc.wbtw_of_dist_eq_of_dist_le
    ((O.mem_circle a).mp (h.on_circle h.left)) ((O.mem_closedDisk p).mp (hd hp))
    ((O.mem_circle b).mp (h.on_circle h.right)) h.ne)

theorem hull_inter_zero :
    convexHull ℝ V ∩ {p | chordSide a b p = 0} = segment ℝ a b := by
  simp only [chordSide_eq_zero_iff h.ne, ← SetLike.mem_coe, ofPred_mem_eq, h.hull_inter_line]

theorem cut_inter : cutVertices V a b ∩ cutVertices V b a = {a, b} := by
  refine Set.Subset.antisymm ?_ (pair_subset ⟨h.cut.left, h.symm.cut.right⟩
    ⟨h.cut.right, h.symm.cut.left⟩)
  rintro p ⟨hp, hp'⟩
  have hs : p ∈ convexHull ℝ ({a, b} : Set Pt) := by
    rw [convexHull_pair, ← h.hull_inter_zero]
    exact ⟨subset_convexHull ℝ _ hp.1, hp.2.antisymm (mem_cutVertices_swap.mp hp').2⟩
  exact mem_of_mem_circle_hull ((pair_subset h.left h.right).trans h.on_circle)
    (h.on_circle hp.1) hs

theorem exposed_cut : IsExposed ℝ (convexHull ℝ (cutVertices V a b)) (segment ℝ a b) := by
  rw [← h.cut.hull_inter_zero]
  exact ChainReduction.isExposed_zero_of_nonpos (chordSide a b)
    (fun _ hp => chordSide_nonpos_on_cut hp)

theorem hull_inter :
    convexHull ℝ (cutVertices V a b) ∩ convexHull ℝ (cutVertices V b a) =
      segment ℝ a b := by
  refine Set.Subset.antisymm ?_ (subset_inter h.cut.segment_subset h.symm.cut.symm.segment_subset)
  rintro p ⟨hp, hp'⟩
  have hge := chordSide_nonpos_on_cut hp'
  rw [chordSide_swap a b, neg_nonpos] at hge
  exact h.cut.hull_inter_zero.subset ⟨hp, (chordSide_nonpos_on_cut hp).antisymm hge⟩

theorem hull_union :
    convexHull ℝ (cutVertices V a b) ∪ convexHull ℝ (cutVertices V b a) =
      convexHull ℝ V := by
  have hl := convexHull_mono (𝕜 := ℝ) (cutVertices_subset V a b)
  have hr := convexHull_mono (𝕜 := ℝ) (cutVertices_subset V b a)
  refine (union_subset hl hr).antisymm ?_
  intro p hp
  rw [← cutVertices_union V a b, convexHull_union ⟨a, h.cut.left⟩ ⟨b, h.symm.cut.left⟩,
    mem_convexJoin] at hp
  obtain ⟨u, hu, v, hv, hp⟩ := hp
  have hv' := chordSide_nonpos_on_cut hv
  rw [chordSide_swap a b, neg_nonpos] at hv'
  have hz : 0 ∈ chordSide a b '' segment ℝ u v := by
    rw [image_segment]
    exact Icc_subset_segment ⟨chordSide_nonpos_on_cut hu, hv'⟩
  obtain ⟨z, hz, hz₀⟩ := hz
  have hseg := h.hull_inter_zero.subset
    ⟨(convex_convexHull ℝ V).segment_subset (hl hu) (hr hv) hz, hz₀⟩
  have hzl := h.cut.segment_subset hseg
  have hzr := h.symm.cut.symm.segment_subset hseg
  have hline := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (mem_segment_iff_wbtw.mp hz).mem_affineSpan
  rw [← insert_endpoints_openSegment] at hp
  rcases hp with rfl | rfl | hp
  · exact .inl hu
  · exact .inr hv
  rcases openSegment_subset_union u v hline hp with rfl | hp | hp
  · exact .inl hzl
  · exact .inl ((convex_convexHull ℝ _).openSegment_subset hu hzl hp)
  · exact .inr ((convex_convexHull ℝ _).openSegment_subset hzr hv hp)

theorem hull_cut :
    convexHull ℝ (cutVertices V a b) = {p ∈ convexHull ℝ V | chordSide a b p ≤ 0} := by
  refine Set.Subset.antisymm (fun _ hp => ⟨convexHull_mono (cutVertices_subset ..) hp,
    chordSide_nonpos_on_cut hp⟩) ?_
  rintro p ⟨hp, hs⟩
  rcases h.hull_union.symm.subset hp with hl | hr
  · exact hl
  have hge := chordSide_nonpos_on_cut hr
  rw [chordSide_swap a b, neg_nonpos] at hge
  exact h.cut.segment_subset (h.hull_inter_zero.subset ⟨hp, hs.antisymm hge⟩)

theorem crossing (hu : u ∈ V) (hv : v ∈ V)
    (hu' : chordSide a b u < 0) (hv' : 0 < chordSide a b v) :
    (openSegment ℝ a b ∩ openSegment ℝ u v).Nonempty := by
  have hz : 0 ∈ chordSide a b '' openSegment ℝ u v := by
    rw [image_openSegment]
    exact Ioo_subset_openSegment ⟨hu', hv'⟩
  obtain ⟨z, hz, hz₀⟩ := hz
  have hseg := h.hull_inter_zero.subset
    ⟨segment_subset_convexHull hu hv (openSegment_subset_segment _ _ _ hz), hz₀⟩
  have huv : u ≠ v := fun e => (hu'.trans hv').ne (congrArg (chordSide a b) e)
  have hi : z ∈ O.openDisk := openSegment_subset_ball_of_ne
    (Metric.sphere_subset_closedBall (h.on_circle hu))
    (Metric.sphere_subset_closedBall (h.on_circle hv)) huv hz
  have hn : z ∉ O.circle := fun hc => ((O.mem_openDisk z).mp hi).ne ((O.mem_circle z).mp hc)
  exact ⟨z, mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem (h.on_circle h.left) hn)
    (ne_of_mem_of_not_mem (h.on_circle h.right) hn) hseg, hz⟩

theorem exposed_of_nonpos (hs : ∀ p ∈ V, chordSide a b p ≤ 0) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) := by
  have he : cutVertices V a b = V :=
    (cutVertices_subset ..).antisymm fun p hp => ⟨hp, hs p hp⟩
  rw [← he]
  exact h.exposed_cut

end CyclicChord

structure CyclicDiagonal (O : Disk) (V : Set Pt) (a b : Pt) : Prop
    extends CyclicChord O V a b where
  neg : ∃ u ∈ V, chordSide a b u < 0
  pos : ∃ v ∈ V, 0 < chordSide a b v

theorem CyclicChord.exposed_or_diagonal (h : CyclicChord O V a b) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) ∨ CyclicDiagonal O V a b := by
  by_cases hp : ∃ v ∈ V, 0 < chordSide a b v
  · by_cases hn : ∃ u ∈ V, chordSide a b u < 0
    · exact .inr ⟨h, hn, hp⟩
    left
    rw [segment_symm]
    apply h.symm.exposed_of_nonpos
    intro p hmem
    rw [chordSide_swap a b, neg_nonpos]
    exact le_of_not_gt fun hlt => hn ⟨p, hmem, hlt⟩
  · exact .inl (h.exposed_of_nonpos fun p hv => le_of_not_gt fun hlt => hp ⟨p, hv, hlt⟩)

namespace CyclicDiagonal

variable (d : CyclicDiagonal O V a b)

include d

theorem symm : CyclicDiagonal O V b a := by
  obtain ⟨u, hu, hu'⟩ := d.neg
  obtain ⟨v, hv, hv'⟩ := d.pos
  exact ⟨d.toCyclicChord.symm, ⟨v, hv, by rw [chordSide_swap a b]; exact neg_neg_of_pos hv'⟩,
    ⟨u, hu, by rw [chordSide_swap a b]; exact neg_pos.mpr hu'⟩⟩

theorem not_exposed : ¬IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) := by
  intro he
  obtain ⟨u, hu, hu'⟩ := d.neg
  obtain ⟨v, hv, hv'⟩ := d.pos
  obtain ⟨p, hp, hp'⟩ := d.crossing hu hv hu' hv'
  have hs := he.isExtreme.left_mem_of_mem_openSegment (subset_convexHull ℝ _ hu)
    (subset_convexHull ℝ _ hv) (openSegment_subset_segment _ _ _ hp) hp'
  exact hu'.ne (d.hull_inter_zero.symm.subset hs).2

theorem cut_noncollinear : ¬Collinear ℝ (cutVertices V a b) := by
  obtain ⟨u, hu, hu'⟩ := d.neg
  intro hc
  exact hu'.ne ((chordSide_eq_zero_iff d.ne).mpr
    (hc.mem_affineSpan_of_mem_of_ne d.cut.left d.cut.right ⟨hu, hu'.le⟩ d.ne))

theorem cut_ncard_lt (hf : V.Finite) : (cutVertices V a b).ncard < V.ncard := by
  obtain ⟨v, hv, hv'⟩ := d.pos
  exact ncard_lt_ncard ⟨cutVertices_subset .., fun hs => hv'.not_ge (hs hv).2⟩ hf

end CyclicDiagonal

end DelaunayChains.MeshLimit
