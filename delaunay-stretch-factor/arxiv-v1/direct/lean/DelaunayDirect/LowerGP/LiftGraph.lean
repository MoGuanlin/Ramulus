module

public import DelaunayDirect.LowerGP.LiftSites
import DelaunayDirect.LowerGP.SiteInjective

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

open EuclideanGeometry

variable {S : Finset Point} {G F : Face S} {u v p q : S} {x : Point} {c : Sphere Point}

theorem mem_corners_iff_exists_side :
    u ∈ corners G ↔ ∃ F ∈ G.sides, u = F.src := by
  simp [Face.sides, Face.rot]

theorem corners_eq_of_mem_sides (hf : F ∈ G.sides) : corners F = corners G := by
  ext u
  rw [mem_corners_iff_exists_side, mem_corners_iff_exists_side, Face.sides_eq_of_mem_sides hf]

theorem Supported.of_mem_sides (H : Supported G) (hf : F ∈ G.sides) : Supported F := by
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at hf
  rcases hf with (rfl | rfl) | rfl
  · exact H
  · exact H.rot
  · exact H.rot.rot

theorem exists_side_of_mem_corners (hne : u ≠ v) (hu : u ∈ corners G) (hv : v ∈ corners G) :
    ∃ F ∈ G.sides, s(u, v) = s(F.src, F.dst) := by
  obtain ⟨F, hf, rfl⟩ := mem_corners_iff_exists_side.mp hu
  rw [← corners_eq_of_mem_sides hf, mem_corners] at hv
  rcases hv with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨F, hf, rfl⟩
  · refine ⟨F.rot.rot, ?_, Sym2.eq_swap⟩
    rw [← Face.sides_eq_of_mem_sides hf]
    simp [Face.sides]

def supportedGraph (S : Finset Point) : SimpleGraph S where
  Adj u v := u ≠ v ∧ ∃ G : Face S, Supported G ∧ u ∈ corners G ∧ v ∈ corners G
  symm.symm _ _ := by
    rintro ⟨hne, G, H, hu, hv⟩
    exact ⟨hne.symm, G, H, hv, hu⟩
  loopless.irrefl _ h := h.1 rfl

theorem supportedGraph_adj_iff :
    (supportedGraph S).Adj u v ↔
      u ≠ v ∧ ∃ G : Face S, Supported G ∧ u ∈ corners G ∧ v ∈ corners G := Iff.rfl

theorem Supported.adj (H : Supported G) : (supportedGraph S).Adj G.src G.dst :=
  ⟨Subtype.coe_ne_coe.mp H.clockwise.src_point_ne_dst_point, G, H, by simp, by simp⟩

theorem supportedGraph_adj_iff_exists_side :
    (supportedGraph S).Adj u v ↔ ∃ G : Face S, Supported G ∧ s(u, v) = s(G.src, G.dst) := by
  constructor
  · rintro ⟨hne, G, H, hu, hv⟩
    obtain ⟨F, hf, he⟩ := exists_side_of_mem_corners hne hu hv
    exact ⟨F, H.of_mem_sides hf, he⟩
  · rintro ⟨G, H, he⟩
    exact ((supportedGraph S).adj_congr_of_sym2 he).mpr H.adj

theorem supportedGraph_adj_iff_exists_hull :
    (supportedGraph S).Adj u v ↔ u ≠ v ∧ ∃ G : Face S, Supported G ∧
      (u : Point) ∈ (G.map site).hull ∧ (v : Point) ∈ (G.map site).hull := by
  rw [supportedGraph_adj_iff]
  refine and_congr_right fun _ => exists_congr fun G => and_congr_right fun H => ?_
  rw [H.site_mem_hull_iff, H.site_mem_hull_iff]

theorem supportedGraph_emptyCircle (huv : (supportedGraph S).Adj u v) :
    ∃ c : Sphere Point, (u : Point) ∈ c ∧ (v : Point) ∈ c ∧ EmptyCircle S c := by
  obtain ⟨_, G, H, hu, hv⟩ := huv
  exact ⟨_, H.mem_circumcircle_iff.mpr hu, H.mem_circumcircle_iff.mpr hv, H.emptyCircle⟩

theorem consecutive_of_emptyCircle (hne : u ≠ v) (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c) : Consecutive u v := by
  refine ⟨hne, fun w hw => ?_⟩
  have hlt := hw.dist_lt_max_dist c.center
  rw [mem_sphere.mp hu, mem_sphere.mp hv, max_self] at hlt
  exact hlt.not_ge (hc w)

theorem supportedGraph_clear (huv : (supportedGraph S).Adj u v) : Consecutive u v := by
  obtain ⟨_, hu, hv, hc⟩ := supportedGraph_emptyCircle huv
  exact consecutive_of_emptyCircle huv.ne hc hu hv

private theorem sbtw_of_sym2_eq (he : s(u, v) = s(p, q))
    (hx : Sbtw ℝ (u : Point) x (v : Point)) : Sbtw ℝ (p : Point) x (q : Point) := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · exact hx.symm

theorem Supported.mem_side_iff_of_sbtw (H : Supported G) (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c) (hx : Sbtw ℝ (u : Point) x (v : Point)) :
    x ∈ segment ℝ (G.src : Point) (G.dst : Point) ↔ s(u, v) = s(G.src, G.dst) := by
  refine ⟨fun hs => ?_, fun he => (sbtw_of_sym2_eq he hx).wbtw.mem_segment⟩
  obtain ⟨ha, hb⟩ := (H.mem_hull_iff_of_sbtw hc hu hv hx).mp
    ((G.map site).segment_subset_hull hs)
  obtain ⟨F, hf, he⟩ := exists_side_of_mem_corners (Subtype.coe_ne_coe.mp hx.left_ne_right) ha hb
  have hy := sbtw_of_sym2_eq he hx
  have hg : G ∈ F.sides := by
    rw [Face.sides_eq_of_mem_sides hf]
    simp [Face.sides]
  have hGF := Face.eq_of_mem_sides_of_mem_openSegment (H.of_mem_sides hf).clockwise hg
    (mem_openSegment_of_ne_left_right hy.left_ne hy.right_ne hy.wbtw.mem_segment) hs
  rwa [hGF]

theorem compatible_of_emptyCircle (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c) : Compatible (supportedGraph S) u v := by
  intro p q hpq x hx hy
  obtain ⟨G, H, he⟩ := supportedGraph_adj_iff_exists_side.mp hpq
  exact ((H.mem_side_iff_of_sbtw hc hu hv hx).mp
    (sbtw_of_sym2_eq he hy).wbtw.mem_segment).trans he.symm

theorem supportedGraph_noncrossing (huv : (supportedGraph S).Adj u v) :
    Compatible (supportedGraph S) u v := by
  obtain ⟨_, hu, hv, hc⟩ := supportedGraph_emptyCircle huv
  exact compatible_of_emptyCircle hc hu hv

theorem supportedGraph_adj_iff_emptyCircle (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    (supportedGraph S).Adj u v ↔ u ≠ v ∧
      ∃ c : Sphere Point, (u : Point) ∈ c ∧ (v : Point) ∈ c ∧ EmptyCircle S c := by
  rw [supportedGraph_adj_iff, exists_emptyCircle_iff_exists_supported hS hcard]

theorem le_supportedGraph_iff (hS : GeneralPosition S) (hcard : 3 ≤ S.card) {T : SimpleGraph S} :
    T ≤ supportedGraph S ↔ ∀ ⦃u v : S⦄, T.Adj u v →
      ∃ c : Sphere Point, (u : Point) ∈ c ∧ (v : Point) ∈ c ∧ EmptyCircle S c :=
  ⟨fun h _ _ huv => supportedGraph_emptyCircle (h huv),
    fun h _ _ huv => (supportedGraph_adj_iff_emptyCircle hS hcard).mpr ⟨huv.ne, h huv⟩⟩

theorem legal_graph_le_supportedGraph (hS : GeneralPosition S) (hcard : 3 ≤ S.card)
    (D : LegalDelaunay S) : D.graph ≤ supportedGraph S :=
  (le_supportedGraph_iff hS hcard).mpr D.empty_circle

end DelaunayDirect.LowerGP.LiftMinimum
