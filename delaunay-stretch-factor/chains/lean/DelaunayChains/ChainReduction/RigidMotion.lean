module

public import DelaunayChains.ChainReduction.OneDisk
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public noncomputable section

namespace DelaunayChains

namespace ChainReduction

variable (e : Pt ≃ᵃⁱ[ℝ] Pt) (S : Finset Pt)

def mapSites : Finset Pt := S.map ⟨e, e.injective⟩

theorem coe_mapSites : (mapSites e S : Set Pt) = e '' (S : Set Pt) :=
  Finset.coe_map _ _

@[simp] theorem mem_mapSites (p : Pt) : e p ∈ mapSites e S ↔ p ∈ S :=
  Finset.mem_map' ⟨e, e.injective⟩

theorem convexHull_mapSites :
    convexHull ℝ (mapSites e S : Set Pt) = e '' convexHull ℝ (S : Set Pt) := by
  rw [coe_mapSites]
  exact (e.toAffineEquiv.toAffineMap.image_convexHull _).symm

theorem disjoint_openSegment_map_iff (u v : Pt) :
    Disjoint (openSegment ℝ (e u) (e v)) (mapSites e S : Set Pt) ↔
      Disjoint (openSegment ℝ u v) (S : Set Pt) := by
  have he : e '' openSegment ℝ u v = openSegment ℝ (e u) (e v) :=
    image_openSegment ℝ e.toAffineEquiv.toAffineMap u v
  rw [← he, coe_mapSites, Set.disjoint_image_iff e.injective]

def siteEquiv : S ≃ mapSites e S := S.equivMap ⟨e, e.injective⟩

@[simp] theorem siteEquiv_val (u : S) : (siteEquiv e S u).val = e u.val := rfl

@[simp] theorem dist_siteEquiv (u v : S) :
    dist (siteEquiv e S u) (siteEquiv e S v) = dist u v :=
  e.dist_map u.val v.val

end ChainReduction

open ChainReduction

namespace Disk

variable (O : Disk) (e : Pt ≃ᵃⁱ[ℝ] Pt)

def map : Disk := ⟨e O.center, O.radius, O.radius_pos⟩

@[simp] theorem power_map (p : Pt) : (O.map e).power (e p) = O.power p := by
  simp [power, map]

@[simp] theorem mem_circle_map (p : Pt) : e p ∈ (O.map e).circle ↔ p ∈ O.circle := by
  rw [← power_eq_zero_iff, power_map, power_eq_zero_iff]

@[simp] theorem mem_openDisk_map (p : Pt) : e p ∈ (O.map e).openDisk ↔ p ∈ O.openDisk := by
  rw [← power_neg_iff, power_map, power_neg_iff]

end Disk

namespace Triangle

variable (T : Triangle) (e : Pt ≃ᵃⁱ[ℝ] Pt)

def map : Triangle where
  vertices := mapSites e T.vertices
  card_vertices := (Finset.card_map _).trans T.card_vertices
  circumdisk := T.circumdisk.map e
  on_circle := by
    rw [coe_mapSites]
    rintro _ ⟨p, hp, rfl⟩
    exact (T.circumdisk.mem_circle_map e p).mpr (T.on_circle hp)

theorem map_injective : Function.Injective (fun U : Triangle => U.map e) := by
  rintro ⟨s, hs, ⟨a, r, hr⟩, h⟩ ⟨t, ht, ⟨b, q, hq⟩, k⟩
  simp [map, mapSites, Disk.map, e.map_eq_iff]

@[simp] theorem mem_vertices_map (p : Pt) : e p ∈ (T.map e).vertices ↔ p ∈ T.vertices :=
  mem_mapSites e T.vertices p

theorem region_map : (T.map e).region = e '' T.region :=
  convexHull_mapSites e T.vertices

end Triangle

section Walks

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {w : V → V → ℝ} {w' : W → W → ℝ}

theorem walkCost_map (f : G →g H) (hw : ∀ a b, w' (f a) (f b) = w a b)
    {u v : V} (p : G.Walk u v) : walkCost w' (p.map f) = walkCost w p := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [SimpleGraph.Walk.map_cons, walkCost_cons, walkCost_cons, hw, ih]

theorem pathDist_iso (f : G ≃g H) (hw : ∀ a b, w' (f a) (f b) = w a b) (u v : V) :
    pathDist H w' (f u) (f v) = pathDist G w u v := by
  have hi (a b : W) : w (f.symm a) (f.symm b) = w' a b := by
    simpa using (hw (f.symm a) (f.symm b)).symm
  have back {a b : W} (p : H.Walk a b) :
      walkCost w' p ∈ Set.range (fun q : G.Walk (f.symm a) (f.symm b) => walkCost w q) :=
    ⟨p.map f.symm.toHom, walkCost_map f.symm.toHom hi p⟩
  unfold pathDist
  apply congrArg sInf
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    have hp := back p
    rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply] at hp
    exact hp
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.map f.toHom, walkCost_map f.toHom hw p⟩

end Walks

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) (e : Pt ≃ᵃⁱ[ℝ] Pt)

def map : DelaunayTriangulation (mapSites e S) where
  triangles := D.triangles.map ⟨fun T => T.map e, Triangle.map_injective e⟩
  nonempty := Finset.map_nonempty.mpr D.nonempty
  vertices_subset := Finset.forall_mem_map.mpr fun T hT =>
    Finset.map_subset_map.mpr (D.vertices_subset T hT)
  uses_sites := by
    refine Finset.forall_mem_map.mpr fun p hp => ?_
    obtain ⟨T, hT, ht⟩ := D.uses_sites p hp
    exact ⟨T.map e, Finset.mem_map_of_mem _ hT, (T.mem_vertices_map e p).mpr ht⟩
  cover := by
    rw [convexHull_mapSites]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨T, hT, ht⟩ := D.cover p hp
    exact ⟨T.map e, Finset.mem_map_of_mem _ hT, T.region_map e ▸ Set.mem_image_of_mem e ht⟩
  common_face := by
    refine Finset.forall_mem_map.mpr fun T hT => Finset.forall_mem_map.mpr fun U hU => ?_
    change (T.map e).region ∩ (U.map e).region =
      convexHull ℝ ((mapSites e T.vertices : Set Pt) ∩ (mapSites e U.vertices : Set Pt))
    rw [T.region_map, U.region_map, ← Set.image_inter e.injective, D.common_face T hT U hU,
      coe_mapSites, coe_mapSites, ← Set.image_inter e.injective]
    exact e.toAffineEquiv.toAffineMap.image_convexHull _
  empty_disk := by
    refine Finset.forall_mem_map.mpr fun T hT => Finset.forall_mem_map.mpr fun p hp => ?_
    exact fun h => D.empty_disk T hT p hp ((T.circumdisk.mem_openDisk_map e p).mp h)

theorem mem_map_triangles (T : Triangle) :
    T ∈ (D.map e).triangles ↔ ∃ U ∈ D.triangles, U.map e = T :=
  Finset.mem_map

@[simp] theorem adj_siteEquiv_iff (u v : S) :
    (D.map e).graph.Adj (siteEquiv e S u) (siteEquiv e S v) ↔ D.graph.Adj u v := by
  constructor
  · rintro ⟨hne, T, hT, hu, hv⟩
    obtain ⟨U, hU, rfl⟩ := (D.mem_map_triangles e T).mp hT
    exact ⟨fun h => hne (congrArg _ h), U, hU, (U.mem_vertices_map e _).mp hu,
      (U.mem_vertices_map e _).mp hv⟩
  · rintro ⟨hne, T, hT, hu, hv⟩
    exact ⟨(siteEquiv e S).injective.ne hne, T.map e,
      (D.mem_map_triangles e _).mpr ⟨T, hT, rfl⟩,
      (T.mem_vertices_map e _).mpr hu, (T.mem_vertices_map e _).mpr hv⟩

def graphIso : D.graph ≃g (D.map e).graph where
  toEquiv := siteEquiv e S
  map_rel_iff' := D.adj_siteEquiv_iff e _ _

@[simp] theorem graphIso_apply (u : S) : D.graphIso e u = siteEquiv e S u := rfl

@[simp] theorem d_D_map (u v : S) :
    d_D (D.map e) (siteEquiv e S u) (siteEquiv e S v) = d_D D u v :=
  pathDist_iso (D.graphIso e) (dist_siteEquiv e S) u v

end DelaunayTriangulation

namespace ChainReduction

variable (u v : Pt)

def align : Pt ≃ᵃⁱ[ℝ] Pt :=
  let w : Pt := !₂[dist u v, 0]
  (AffineIsometryEquiv.vaddConst ℝ u).symm.trans
    (ℝ ∙ (v - u - w))ᗮ.reflection.toAffineIsometryEquiv

@[simp] theorem align_left : align u v u = 0 := by
  simp [align]

@[simp] theorem align_right : align u v v = !₂[dist u v, 0] := by
  let w : Pt := !₂[dist u v, 0]
  have hn : ‖v - u‖ = ‖w‖ := by
    rw [← dist_eq_norm, dist_comm]
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    simp [w, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact Submodule.reflection_sub hn

theorem align_axis {u v : Pt} (hne : u ≠ v) :
    y (align u v u) = 0 ∧ y (align u v v) = 0 ∧ x (align u v u) < x (align u v v) := by
  rw [align_left, align_right]
  exact ⟨rfl, rfl, dist_pos.mpr hne⟩

end ChainReduction

theorem DelaunayTriangulation.d_D_le_of_no_intervening_site
    {S : Finset Pt} (D : DelaunayTriangulation S) {u v : S} {U : ℝ} (hU : ChainInequality U)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) :
    d_D D u v ≤ U * dist u v := by
  have hne : u.val ≠ v.val := fun h =>
    Set.disjoint_left.mp hs (left_mem_openSegment_iff.mpr h) u.property
  let e := align u.val v.val
  obtain ⟨hu, hv, hx⟩ := align_axis hne
  rw [← D.d_D_map e, ← dist_siteEquiv e S]
  exact (D.map e).d_D_le_of_aligned hU hu hv hx
    ((disjoint_openSegment_map_iff e S u.val v.val).mpr hs)

end DelaunayChains
