module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelMetric
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonHingeNeighborhood

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Filter Topology

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {r s : ℝ}

theorem eventually_mem_common_face (x : P.vertices → ℝ) :
    ∀ᶠ y in 𝓝[P.realization] x, ∃ f : P.faces, x ∈ P.simplex f.val ∧ y ∈ P.simplex f.val :=
  mem_nhdsWithin_realization_of_faces fun f hx _ hy => ⟨f, hx, hy⟩

theorem eventuallyEq_intrinsicDist_dist_develop (X : P.vertices → Point) (x : P.vertices → ℝ) :
    (fun y => intrinsicDist X y x) =ᶠ[𝓝[P.realization] x]
      fun y => dist (P.develop X y) (P.develop X x) := by
  filter_upwards [eventually_mem_common_face x] with y ⟨f, hx, hy⟩
  exact intrinsicDist_eq_dist_of_mem_face X hy hx

theorem tendsto_intrinsicDist_self (X : P.vertices → Point) (x : P.vertices → ℝ) :
    Tendsto (fun y => intrinsicDist X y x) (𝓝[P.realization] x) (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.mp (P.develop X).continuous.continuousWithinAt).congr'
    (eventuallyEq_intrinsicDist_dist_develop X x).symm

theorem continuous_to_intrinsic (X : P.vertices → Point) :
    @Continuous P.realization P.realization inferInstance
      (intrinsicPseudoMetricSpace X).toUniformSpace.toTopologicalSpace id := by
  refine (@continuous_iff_continuousAt _ _ _
    (intrinsicPseudoMetricSpace X).toUniformSpace.toTopologicalSpace id).mpr fun a => ?_
  apply (@tendsto_iff_dist_tendsto_zero _ _ (intrinsicPseudoMetricSpace X) id (𝓝 a) a).mpr
  exact (tendsto_nhdsWithin_iff_subtype a.property _ _).mp (tendsto_intrinsicDist_self X a.val)

theorem continuous_intrinsicDist (X : P.vertices → Point) :
    Continuous (fun p : P.realization × P.realization => intrinsicDist X p.1.val p.2.val) :=
  (@continuous_iff_continuous_dist _ _ (intrinsicPseudoMetricSpace X) _ id).mp
    (continuous_to_intrinsic X)

theorem continuousOn_intrinsicDist (X : P.vertices → Point) :
    ContinuousOn (fun p => intrinsicDist X p.1 p.2) (P.realization ×ˢ P.realization) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_intrinsicDist X).comp
    ((continuous_subtypeVal.fst.subtype_mk fun p => p.property.1).prodMk
      (continuous_subtypeVal.snd.subtype_mk fun p => p.property.2))

private theorem metric_topology_eq_of_compact {T : Type*} [m : MetricSpace T]
    {t : TopologicalSpace T} (hc : @CompactSpace T t)
    (h : @Continuous T T t m.toUniformSpace.toTopologicalSpace id) :
    m.toUniformSpace.toTopologicalSpace = t := by
  let u := m.toUniformSpace.toTopologicalSpace
  have he := @Continuous.isClosedEmbedding T T t u hc inferInstance id h Function.injective_id
  have hi := @IsClosedEmbedding.isInducing _ _ id t u he
  exact ((@IsInducing.eq_induced _ _ t u id hi).trans (@induced_id _ u)).symm

theorem intrinsicMetricSpace_topology (hX : P.Nondegenerate X) :
    (intrinsicMetricSpace hX).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype :=
  @metric_topology_eq_of_compact _ (intrinsicMetricSpace hX) _
    (isCompact_iff_compactSpace.mp P.isCompact_realization) (continuous_to_intrinsic X)

def intrinsicBall (X : P.vertices → Point) (x : P.vertices → ℝ) (r : ℝ) :
    Set (P.vertices → ℝ) :=
  {y ∈ P.realization | intrinsicDist X y x < r}

theorem mem_intrinsicBall_self (X : P.vertices → Point) (hx : x ∈ P.realization) (hr : 0 < r) :
    x ∈ intrinsicBall X x r :=
  ⟨hx, (intrinsicDist_self X hx).trans_lt hr⟩

theorem intrinsicBall_mono (hrs : r ≤ s) : intrinsicBall X x r ⊆ intrinsicBall X x s :=
  fun _ hy => ⟨hy.1, hy.2.trans_le hrs⟩

theorem mapsTo_develop_intrinsicBall (X : P.vertices → Point) (hx : x ∈ P.realization) (r : ℝ) :
    Set.MapsTo (P.develop X) (intrinsicBall X x r) (Metric.ball (P.develop X x) r) :=
  fun _ hy => Metric.mem_ball.mpr ((dist_develop_le_intrinsicDist X hy.1 hx).trans_lt hy.2)

theorem image_val_ball_intrinsic (X : P.vertices → Point) (a : P.realization) (r : ℝ) :
    Subtype.val '' (@Metric.ball P.realization (intrinsicPseudoMetricSpace X) a r) =
      intrinsicBall X a.val r :=
  Subtype.image_preimage_val P.realization {y | intrinsicDist X y a.val < r}

theorem nhdsWithin_basis_intrinsicBall (hX : P.Nondegenerate X) (hx : x ∈ P.realization) :
    (𝓝[P.realization] x).HasBasis (0 < ·) (intrinsicBall X x) := by
  rw [nhdsWithin_eq_map_subtypeVal hx, ← intrinsicMetricSpace_topology hX]
  have hb := @Metric.nhds_basis_ball _ (intrinsicPseudoMetricSpace X) ⟨x, hx⟩
  exact (hb.map Subtype.val).congr (fun _ => Iff.rfl) fun r _ =>
    image_val_ball_intrinsic X ⟨x, hx⟩ r

theorem mem_nhdsWithin_realization_iff_intrinsicBall (hX : P.Nondegenerate X)
    (hx : x ∈ P.realization) {U : Set (P.vertices → ℝ)} :
    U ∈ 𝓝[P.realization] x ↔ ∃ r > 0, intrinsicBall X x r ⊆ U :=
  (nhdsWithin_basis_intrinsicBall hX hx).mem_iff

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
