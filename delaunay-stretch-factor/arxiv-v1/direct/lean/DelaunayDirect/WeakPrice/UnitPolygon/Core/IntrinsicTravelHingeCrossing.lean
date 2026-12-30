module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelHingeTangency
import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Filter Topology
open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {d d' : P.dual.Dart} {i j : P.vertices} {x y : P.vertices → ℝ} {γ : Path x y} {s t r : I}

theorem eventually_mem_closedHinge_or_openFace (hx : x ∈ openHinge d) :
    ∀ᶠ y in 𝓝[P.realization] x,
      y ∈ closedHinge d ∨ y ∈ openFace d.fst ∨ y ∈ openFace d.snd := by
  have he : ∀ᶠ y in 𝓝 x, ∀ e ∈ P.edges, y ∈ P.simplex e.toFinset → x ∈ P.simplex e.toFinset := by
    rw [eventually_all_finset]
    intro e _
    by_cases hx' : x ∈ P.simplex e.toFinset
    · exact .of_forall fun _ _ => hx'
    · filter_upwards [(P.isClosed_simplex _).isOpen_compl.mem_nhds hx'] with y hy
      exact fun h => (hy h).elim
  filter_upwards [hingePair_mem_nhdsWithin hx, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hf (f : P.faces) (h : y ∈ P.simplex f.val) : y ∈ openFace f := by
    refine ⟨h, fun hb => ?_⟩
    obtain ⟨e, hs, hm⟩ := mem_faceBoundary.mp hb
    have hx' := hy' e (Finset.mem_biUnion.mpr ⟨_, f.property, hs⟩) hm
    have heq := (mem_edge_iff_of_mem_openEdge (hinge_mem_edges d) hx e).mp hx'
    rw [heq] at hm
    exact hn hm
  exact Or.imp (hf d.fst) (hf d.snd) hy

theorem IsStraightLift.notMem_face_of_hinge_contact (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (hm : γ t ∈ openHinge d)
    (hst : s < t) (htr : t < r) (hs : γ s ∈ openFace d.fst) :
    γ r ∉ P.simplex d.fst.val := by
  intro hr
  have ht := (mem_face_iff_of_mem_openHinge hm d.fst).mpr (.inl rfl)
  have hb := (develop_mem_openSegment_iff (hX d.fst) hs.1 hr ht).mp
    (h.develop_mem_openSegment hst htr)
  exact notMem_openHinge_of_mem_openFace (openSegment_subset_openFace hs hr hb) d hm

theorem IsStraightLift.eventually_mem_incident_openFace (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hv : ∀ u ∈ Set.Ioo (0 : I) 1, γ u ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d)
    (hne : ¬ FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val) :
    ∀ᶠ u in 𝓝[≠] t, γ u ∈ openFace d.fst ∨ γ u ∈ openFace d.snd := by
  have hl := (h.tendsto_nhdsWithin t).eventually (eventually_mem_closedHinge_or_openFace hm)
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hut
  exact hu.resolve_left fun hc => hne (h.followsEdge_of_two_hinge_hits hX ho hv ht hm hut hc)

structure CrossesHinge (γ : Path x y) (t : I) (d : P.dual.Dart) : Prop where
  inner : t ∈ Set.Ioo 0 1
  contact : γ t ∈ openHinge d
  before : ∀ᶠ s in 𝓝[<] t, γ s ∈ openFace d.fst
  after : ∀ᶠ r in 𝓝[>] t, γ r ∈ openFace d.snd

theorem CrossesHinge.unique (hc : CrossesHinge γ t d) (hc' : CrossesHinge γ t d') : d = d' := by
  have := nhdsLT_neBot_of_exists_lt ⟨0, hc.inner.1⟩
  have := nhdsGT_neBot_of_exists_gt ⟨1, hc.inner.2⟩
  obtain ⟨_, hs, hs'⟩ := (hc.before.and hc'.before).exists
  obtain ⟨_, hr, hr'⟩ := (hc.after.and hc'.after).exists
  exact SimpleGraph.Dart.ext _ _ (Prod.ext ((mem_face_iff_of_mem_openFace hs' _).mp hs.1)
    ((mem_face_iff_of_mem_openFace hr' _).mp hr.1))

theorem CrossesHinge.not_followsEdge (hc : CrossesHinge γ t d) (e : Sym2 ι) :
    ¬ FollowsEdge γ e := by
  have := nhdsLT_neBot_of_exists_lt ⟨0, hc.inner.1⟩
  obtain ⟨s, hs⟩ := hc.before.exists
  exact fun hf => notMem_edge_of_mem_openFace hs e (hf.range_subset (Set.mem_range_self s))

theorem CrossesHinge.mem_closedHinge_iff (hc : CrossesHinge γ t d) (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hv : ∀ u ∈ Set.Ioo (0 : I) 1, γ u ∉ Set.range P.vertex) (s : I) :
    γ s ∈ closedHinge d ↔ s = t := by
  refine ⟨fun hs => ?_, fun he => he.symm ▸ hc.contact.1⟩
  exact (h.mem_hingeLine_iff_eq_of_not_followsEdge hX ho hv hc.inner hc.contact
    (hc.not_followsEdge _) s).mp (develop_mem_hingeLine X hs)

namespace IsStraightLift

theorem crossesHinge_of_mem_openFace (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hv : ∀ u ∈ Set.Ioo (0 : I) 1, γ u ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d) (hst : s < t) (hs : γ s ∈ openFace d.fst) :
    CrossesHinge γ t d := by
  have hn := h.eventually_mem_incident_openFace hX ho hv ht hm fun hf =>
    notMem_edge_of_mem_openFace hs _ (hf.range_subset (Set.mem_range_self s))
  have ha : ∀ᶠ r in 𝓝[>] t, γ r ∈ openFace d.snd := by
    filter_upwards [hn.filter_mono (nhdsGT_le_nhdsNE t), self_mem_nhdsWithin] with r hr htr
    exact hr.resolve_left fun hf => h.notMem_face_of_hinge_contact hX hm hst htr hs hf.1
  refine ⟨ht, hm, ?_, ha⟩
  have := nhdsGT_neBot_of_exists_gt ⟨1, ht.2⟩
  obtain ⟨r, hr, htr⟩ := (ha.and eventually_mem_nhdsWithin).exists
  have hm' : γ t ∈ openHinge d.symm := by rwa [openHinge_symm]
  filter_upwards [hn.filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin] with u hu hut
  exact hu.resolve_right fun hf => h.notMem_face_of_hinge_contact hX hm' hut htr hf hr.1

theorem existsUnique_crossesHinge (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hv : ∀ u ∈ Set.Ioo (0 : I) 1, γ u ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d)
    (hne : ¬ FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val) :
    ∃! e : P.dual.Dart, (e = d ∨ e = d.symm) ∧ CrossesHinge γ t e := by
  have := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
  have hl := (h.eventually_mem_incident_openFace hX ho hv ht hm hne).filter_mono
    (nhdsLT_le_nhdsNE t)
  obtain ⟨s, hs, hst⟩ := (hl.and eventually_mem_nhdsWithin).exists
  rcases hs with hs | hs
  · have hc := h.crossesHinge_of_mem_openFace hX ho hv ht hm hst hs
    exact ⟨d, ⟨.inl rfl, hc⟩, fun _ he => he.2.unique hc⟩
  · have hm' : γ t ∈ openHinge d.symm := by rwa [openHinge_symm]
    have hc := h.crossesHinge_of_mem_openFace hX ho hv ht hm' hst hs
    exact ⟨d.symm, ⟨.inr rfl, hc⟩, fun _ he => he.2.unique hc⟩

end IsStraightLift

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
