import DelaunayChains.IntegerCoordinates.PathProjection

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open SimpleGraph

section Lift
variable {V P : Type*} {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P}
  {x y z : V} {p q : P}

theorem exists_path_in_fiber (hc : (G.induce {a | π a = p}).Connected)
    (hx : π x = p) (hy : π y = p) :
    ∃ w : G.Walk x y, w.IsPath ∧ ∀ a ∈ w.support, π a = p := by
  obtain ⟨w, hw⟩ := hc.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce {a | π a = p} →g G := (Embedding.induce _).toHom
  refine ⟨w.map f, hw.map (f := f) Subtype.val_injective, ?_⟩
  intro a ha
  change a ∈ (w.map f).support at ha
  rw [Walk.support_map] at ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact b.property

theorem projectedSupport_append_of_fiber {r : G.Walk x y} (hr : ∀ a ∈ r.support, π a = p)
    (w : G.Walk y z) : projectedSupport π (r.append w) = projectedSupport π w := by
  induction r with
  | nil => rfl
  | @cons a b c e r ih =>
    have hr' : ∀ u ∈ r.support, π u = p := fun u hu => hr u (List.mem_cons_of_mem _ hu)
    have he : π a = π b := (hr a (Walk.start_mem_support _)).trans (hr' b r.start_mem_support).symm
    rw [Walk.cons_append, projectedSupport_cons, ite_eq_left he]
    exact ih hr' w

theorem lift_simple_path (hc : ∀ p, (G.induce {a | π a = p}).Connected)
    (edge : ∀ ⦃p q⦄, H.Adj p q → ∃ u v, π u = p ∧ π v = q ∧ G.Adj u v)
    {w : H.Walk p q} (hw : w.IsPath) (hx : π x = p) (hy : π y = q) :
    ∃ r : G.Walk x y, r.IsPath ∧ projectedSupport π r = w.support := by
  induction w generalizing x y with
  | @nil p =>
    obtain ⟨r, hr, hf⟩ := exists_path_in_fiber (hc p) hx hy
    have hs := projectedSupport_append_of_fiber hf (.nil : G.Walk y y)
    rw [Walk.append_nil, projectedSupport_nil, hy] at hs
    exact ⟨r, hr, hs⟩
  | @cons p q s epq w ih =>
    obtain ⟨hw', hp⟩ := (Walk.cons_isPath_iff epq w).mp hw
    obtain ⟨u, v, hu, hv, e⟩ := edge epq
    obtain ⟨r, hr, hf⟩ := exists_path_in_fiber (hc p) hx hu
    obtain ⟨t, ht, hs⟩ := ih hw' hv hy
    refine ⟨r.append (.cons e t), ?_, ?_⟩
    · apply Walk.IsPath.mk'
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
      refine ⟨hr.support_nodup, ht.support_nodup, ?_⟩
      intro a ha ha'
      have hm := mem_projectedSupport π ha'
      rw [hs, hf a ha] at hm
      exact hp hm
    · rw [projectedSupport_append_of_fiber hf, projectedSupport_cons, hu, hv,
        ite_eq_right epq.ne, hs, Walk.support_cons]

end Lift

namespace ScaleTests
variable {S : Finset Pt} {D : DelaunayTriangulation S} {α ρ : ℝ} {k : ℕ}
  (h : ScaleTests D α ρ k)
include h

theorem lift_path {p q : S} {w : D.graph.Walk p q} (hw : w.IsPath)
    {x y : roundedSites D α k} (hx : copyProjection D α k x = p) (hy : copyProjection D α k y = q) :
    ∃ r : (roundedDelaunay D α k).graph.Walk x y, r.IsPath ∧
      projectedSupport (copyProjection D α k) r = w.support ∧
      walkCost (fun a b => dist (copyProjection D α k a) (copyProjection D α k b)) r =
        walkCost dist w := by
  obtain ⟨r, hr, hs⟩ := lift_simple_path (H := D.graph) h.fiber_connected
    (fun {_ _} e => h.faces.representative_edge e) hw hx hy
  refine ⟨r, hr, hs, ?_⟩
  subst p q
  obtain ⟨w', hw', hc⟩ := h.project_walk r
  rw [← hc, Walk.ext_support (hw'.trans hs)]

theorem lift_distance_le (x y : roundedSites D α k) :
    d_D (roundedDelaunay D α k) x y ≤
      d_D D (copyProjection D α k x) (copyProjection D α k y) +
        2 * ((roundedSites D α k).card - (1 : ℝ)) * maxDisplacement (copyProjection D α k) := by
  obtain ⟨w, hw⟩ := exists_shortest_d_D D (copyProjection D α k x) (copyProjection D α k y)
  obtain ⟨r, hr, _, hc⟩ := h.lift_path (x := x) (y := y) w.property rfl rfl
  have he := (abs_sub_le_iff.mp (abs_pathCost_sub_projected_le (copyProjection D α k) hr)).1
  rw [hc, hw] at he
  exact (d_D_le_walkCost _ _ _ r).trans (sub_le_iff_le_add'.mp he)

theorem distance_bound (x y : roundedSites D α k) :
    |d_D (roundedDelaunay D α k) x y - d_D D (copyProjection D α k x) (copyProjection D α k y)| ≤
      2 * ((roundedSites D α k).card - (1 : ℝ)) * maxDisplacement (copyProjection D α k) :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h.lift_distance_le x y),
    sub_le_iff_le_add'.mpr (h.project_distance_le x y)⟩

end ScaleTests
end DelaunayChains.IntegerCoordinates
