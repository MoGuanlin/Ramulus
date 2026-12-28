module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelHingeCrossing

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Filter
open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} {s t r : I}
  {d : P.dual.Dart} {u v : P.faces} {p : P.dual.Walk u v}

namespace CrossesHinge

variable (hc : CrossesHinge γ t d) (h : IsStraightLift X γ) (hX : P.Nondegenerate X)
  (ho : P.OppositeTips X) (hv : ∀ a ∈ Set.Ioo (0 : I) 1, γ a ∉ Set.range P.vertex)

include hc h hX ho hv

theorem mem_cutRegion_iff (s : I) :
    (γ s ∈ cutRegion d.fst d.snd ↔ s ≤ t) ∧ (γ s ∈ cutRegion d.snd d.fst ↔ t ≤ s) := by
  have sep {a b : I} (hab : a ≤ b) (ha : γ a ∈ cutRegion d.snd d.fst)
      (hb : γ b ∈ cutRegion d.fst d.snd) : t ∈ Set.Icc a b := by
    obtain ⟨w, hw, hm⟩ := exists_mem_closedHinge_Icc (d := d.symm) γ.continuous h.mem hab ha hb
    rw [closedHinge_symm] at hm
    rwa [(hc.mem_closedHinge_iff h hX ho hv w).mp hm] at hw
  have hs := mem_cutRegion_or d.adj (h.mem s)
  rcases lt_trichotomy s t with hst | rfl | hts
  · have := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
    obtain ⟨a, ha, hsa, hat⟩ := (hc.before.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hst))).exists
    have hn : γ s ∉ cutRegion d.snd d.fst := fun hm =>
      hat.not_ge (sep hsa.le hm (face_subset_cutRegion _ _ ha.1)).2
    exact ⟨iff_of_true (hs.resolve_right hn) hst.le, iff_of_false hn hst.not_ge⟩
  · have hm := hc.contact.1
    rw [closedHinge_eq_cutRegion_inter] at hm
    exact ⟨iff_of_true hm.1 le_rfl, iff_of_true hm.2 le_rfl⟩
  · have := nhdsGT_neBot_of_exists_gt ⟨s, hts⟩
    obtain ⟨b, hb, htb, hbs⟩ := (hc.after.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hts))).exists
    have hn : γ s ∉ cutRegion d.fst d.snd := fun hm =>
      htb.not_ge (sep hbs.le (face_subset_cutRegion _ _ hb.1) hm).1
    exact ⟨iff_of_false hn hts.not_ge, iff_of_true (hs.resolve_left hn) hts.le⟩

theorem preimage_cutRegions :
    γ ⁻¹' cutRegion d.fst d.snd = Set.Iic t ∧ γ ⁻¹' cutRegion d.snd d.fst = Set.Ici t :=
  ⟨Set.ext fun s => (hc.mem_cutRegion_iff h hX ho hv s).1,
    Set.ext fun s => (hc.mem_cutRegion_iff h hX ho hv s).2⟩

theorem firstHit_eq : firstHit γ d = t := by
  rw [firstHit, (hc.preimage_cutRegions h hX ho hv).2, csInf_Ici]

theorem mem_cutFaces (hst : s < t) (htr : t < r)
    (hs : γ s ∈ P.simplex u.val) (hr : γ r ∈ P.simplex v.val) :
    u ∈ cutFaces d.fst d.snd ∧ v ∈ cutFaces d.snd d.fst := by
  refine ⟨(mem_cutFaces_or d.adj u).resolve_right fun hu => ?_,
    (mem_cutFaces_or d.adj v).resolve_left fun hv' => ?_⟩
  · exact hst.not_ge ((hc.mem_cutRegion_iff h hX ho hv s).2.mp
      (face_subset_cutRegion_of_mem hu hs))
  · exact htr.not_ge ((hc.mem_cutRegion_iff h hX ho hv r).1.mp
      (face_subset_cutRegion_of_mem hv' hr))

theorem mem_darts (hp : p.IsPath) (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    d ∈ p.darts :=
  (mem_darts_iff_mem_cutFaces hp).mpr (hc.mem_cutFaces h hX ho hv hc.inner.1 hc.inner.2
    (by rwa [γ.source]) (by rwa [γ.target]))

end CrossesHinge

namespace IsStraightLift

variable (h : IsStraightLift X γ) (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
  (hv : ∀ a ∈ Set.Ioo (0 : I) 1, γ a ∉ Set.range P.vertex)

include h hX ho hv

theorem crossesHinge_of_mem_cutRegion (hx : x ∈ cutRegion d.fst d.snd)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ closedHinge d)
    (hne : ¬ FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val) :
    CrossesHinge γ t d := by
  obtain ⟨e, ⟨he, hc⟩, _⟩ := h.existsUnique_crossesHinge hX ho hv ht (d := d) ⟨hm, hv t ht⟩ hne
  rcases he with rfl | rfl
  · exact hc
  · have hle := (hc.mem_cutRegion_iff h hX ho hv 0).2.mp (by rwa [γ.source])
    exact (ht.1.not_ge hle).elim

variable (hne : ∀ e, ¬ FollowsEdge γ e) (hp : p.IsPath)
  (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val)

include hne hp hx hy

theorem crossesHinge_iff_firstHit :
    CrossesHinge γ t d ↔ d ∈ p.darts ∧ t = firstHit γ d ∧ t ∈ Set.Ioo 0 1 := by
  refine ⟨fun hc => ⟨hc.mem_darts h hX ho hv hp hx hy, (hc.firstHit_eq h hX ho hv).symm,
    hc.inner⟩, ?_⟩
  rintro ⟨hd, rfl, ht⟩
  exact h.crossesHinge_of_mem_cutRegion hX ho hv ((endpoints_subset_cutRegion hp hd).1 hx) ht
    (firstHit_mem_closedHinge hp hd γ.continuous h.mem (by rwa [γ.source]) (by rwa [γ.target]))
    (hne _)

end IsStraightLift

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
