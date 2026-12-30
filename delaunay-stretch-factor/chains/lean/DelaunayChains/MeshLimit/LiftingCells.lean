module

public import DelaunayChains.MeshLimit.GridDisk
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set
open scoped InnerProductSpace

def J₂ (p : Pt) : ℝ := ‖p‖ ^ 2

def liftPlane (O : Disk) : Pt →ᵃ[ℝ] ℝ where
  toFun p := 2 * ⟪O.center, p⟫_ℝ + O.radius ^ 2 - ‖O.center‖ ^ 2
  linear := (2 : ℝ) • innerₗ Pt O.center
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add, inner_add_right, LinearMap.smul_apply,
      smul_eq_mul, innerₗ_apply_apply]
    ring

variable {O O' : Disk} {S V : Finset Pt} {a : Pt →ᵃ[ℝ] ℝ}

theorem liftPlane_apply (O : Disk) (p : Pt) :
    liftPlane O p = 2 * ⟪O.center, p⟫_ℝ + O.radius ^ 2 - ‖O.center‖ ^ 2 := rfl

theorem sub_liftPlane_eq_power (O : Disk) (p : Pt) :
    J₂ p - liftPlane O p = O.power p := by
  rw [J₂, liftPlane_apply, Disk.power, dist_eq_norm, norm_sub_sq_real, real_inner_comm O.center p]
  ring

theorem liftPlane_eq_iff {p : Pt} : liftPlane O p = J₂ p ↔ p ∈ O.circle := by
  rw [← Disk.power_eq_zero_iff, ← sub_liftPlane_eq_power, sub_eq_zero, eq_comm]

theorem liftPlane_le_iff {p : Pt} : liftPlane O p ≤ J₂ p ↔ p ∉ O.openDisk := by
  rw [← Disk.power_neg_iff, ← sub_liftPlane_eq_power, not_lt, sub_nonneg]

theorem liftPlane_le_on_iff :
    (∀ p ∈ S, liftPlane O p ≤ J₂ p) ↔ Disjoint (S : Set Pt) O.openDisk :=
  ⟨fun h => Set.disjoint_left.mpr fun p hp => liftPlane_le_iff.mp (h p hp),
    fun h _ hp => liftPlane_le_iff.mpr (Set.disjoint_left.mp h hp)⟩

theorem exists_simplex_of_triple (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    ∃ t : Affine.Simplex ℝ Pt 2, range t.points = (V : Set Pt) := by
  classical
  obtain ⟨x, y, z, _, _, _, rfl⟩ := Finset.card_eq_three.mp hc
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hn ⊢
  refine ⟨⟨![x, y, z], affineIndependent_iff_not_collinear_set.mpr hn⟩, ?_⟩
  change range ![x, y, z] = _
  simp only [Matrix.range_cons, Matrix.range_empty, singleton_union, insert_empty_eq]

theorem triple_spans (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    affineSpan ℝ (V : Set Pt) = ⊤ := by
  obtain ⟨t, ht⟩ := exists_simplex_of_triple hc hn
  rw [← ht]
  exact t.affineSpan_eq_top finrank_euclideanSpace_fin

theorem existsUnique_tripleDisk (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    ∃! O : Disk, (V : Set Pt) ⊆ O.circle := by
  obtain ⟨t, ht⟩ := exists_simplex_of_triple hc hn
  let O : Disk := ⟨t.circumcenter, t.circumradius, t.circumradius_pos⟩
  have hO : (V : Set Pt) ⊆ O.circle := by
    rw [← ht]
    rintro _ ⟨i, rfl⟩
    exact t.dist_circumcenter_eq_circumradius i
  let T : Triangle := ⟨V, hc, O, hO⟩
  exact ⟨O, hO, fun _ h => (T.circumdisk_eq_of_vertices_subset_circle h).symm⟩

def tripleDisk (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) : Disk :=
  (existsUnique_tripleDisk hc hn).choose

theorem subset_tripleDisk_circle (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    (V : Set Pt) ⊆ (tripleDisk hc hn).circle :=
  (existsUnique_tripleDisk hc hn).choose_spec.1

theorem interpolant_iff (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    EqOn a J₂ (V : Set Pt) ↔ a = liftPlane (tripleDisk hc hn) := by
  have h : EqOn (liftPlane (tripleDisk hc hn)) J₂ (V : Set Pt) :=
    fun _ hp => liftPlane_eq_iff.mpr (subset_tripleDisk_circle hc hn hp)
  exact ⟨fun ha => AffineMap.ext_on (triple_spans hc hn) (ha.trans h.symm), fun e => e ▸ h⟩

theorem existsUnique_interpolant (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt)) :
    ∃! a : Pt →ᵃ[ℝ] ℝ, EqOn a J₂ (V : Set Pt) :=
  ⟨liftPlane (tripleDisk hc hn), (interpolant_iff hc hn).mpr rfl,
    fun _ => (interpolant_iff hc hn).mp⟩

theorem sub_interpolant_eq_power (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt))
    (ha : EqOn a J₂ (V : Set Pt)) (p : Pt) :
    J₂ p - a p = (tripleDisk hc hn).power p := by
  rw [(interpolant_iff hc hn).mp ha, sub_liftPlane_eq_power]

def retainedPlanes (S : Finset Pt) : Set (Pt →ᵃ[ℝ] ℝ) :=
  {a | (∃ V : Finset Pt, V ⊆ S ∧ V.card = 3 ∧ ¬Collinear ℝ (V : Set Pt) ∧
    EqOn a J₂ (V : Set Pt)) ∧ ∀ p ∈ S, a p ≤ J₂ p}

def retainedDisks (S : Finset Pt) : Set Disk := liftPlane ⁻¹' retainedPlanes S

theorem tripleDisk_retained (hs : V ⊆ S) (hc : V.card = 3) (hn : ¬Collinear ℝ (V : Set Pt))
    (hle : ∀ p ∈ S, liftPlane (tripleDisk hc hn) p ≤ J₂ p) :
    tripleDisk hc hn ∈ retainedDisks S :=
  ⟨⟨V, hs, hc, hn, (interpolant_iff hc hn).mpr rfl⟩, hle⟩

theorem retained_triangle (hO : O ∈ retainedDisks S) :
    ∃ T : Triangle, T.vertices ⊆ S ∧ T.circumdisk = O := by
  obtain ⟨⟨V, hs, hc, _, he⟩, _⟩ := hO
  exact ⟨⟨V, hc, O, fun _ hp => liftPlane_eq_iff.mp (he hp)⟩, hs, rfl⟩

theorem mem_retainedDisks :
    O ∈ retainedDisks S ↔ Disjoint (S : Set Pt) O.openDisk ∧ 3 ≤ (O.boundarySites S).ncard := by
  constructor
  · intro hO
    obtain ⟨T, hs, rfl⟩ := retained_triangle hO
    refine ⟨liftPlane_le_on_iff.mp hO.2, ?_⟩
    rw [← T.card_vertices, ← ncard_coe_finset]
    exact ncard_le_ncard (fun _ hp => ⟨hs hp, T.on_circle hp⟩)
      (T.circumdisk.boundarySites_finite S)
  · rintro ⟨he, hc⟩
    obtain ⟨U, hu, hf, hcard⟩ := exists_subset_ncard_eq hc
    rw [ncard_eq_toFinset_card U hf] at hcard
    have hV : (hf.toFinset : Set Pt) ⊆ O.boundarySites S := by
      rwa [Set.Finite.coe_toFinset]
    let T : Triangle := ⟨hf.toFinset, hcard, O, hV.trans inter_subset_right⟩
    exact ⟨⟨T.vertices, fun _ hp => (hV hp).1, hcard, T.noncollinear,
      fun _ hp => liftPlane_eq_iff.mpr (hV hp).2⟩, liftPlane_le_on_iff.mpr he⟩

theorem retained_noncollinear (hO : O ∈ retainedDisks S) :
    ¬Collinear ℝ (O.boundarySites S) := by
  obtain ⟨T, hs, rfl⟩ := retained_triangle hO
  have hV : (T.vertices : Set Pt) ⊆ T.circumdisk.boundarySites S :=
    fun _ hp => ⟨hs hp, T.on_circle hp⟩
  exact fun h => T.noncollinear (h.subset hV)

theorem eq_of_retained_contacts_subset (hO : O ∈ retainedDisks S)
    (h : O.boundarySites S ⊆ O'.boundarySites S) : O = O' := by
  obtain ⟨T, hs, rfl⟩ := retained_triangle hO
  exact T.circumdisk_eq_of_vertices_subset_circle fun _ hp => (h ⟨hs hp, T.on_circle hp⟩).2

theorem finite_retainedDisks (S : Finset Pt) : (retainedDisks S).Finite :=
  S.finite_toSet.powerset.of_injOn (f := fun O => O.boundarySites S)
    (fun _ _ => inter_subset_left)
    (fun _ hO _ _ e => eq_of_retained_contacts_subset hO e.subset)

def equalitySites (S : Finset Pt) (a : Pt →ᵃ[ℝ] ℝ) : Set Pt :=
  {p ∈ (S : Set Pt) | a p = J₂ p}

theorem equalitySites_liftPlane (S : Finset Pt) (O : Disk) :
    equalitySites S (liftPlane O) = O.boundarySites S := by
  ext p
  exact and_congr_right fun _ => liftPlane_eq_iff

theorem liftPlane_bijOn (S : Finset Pt) :
    BijOn liftPlane (retainedDisks S) (retainedPlanes S) := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · intro O hO O' _ e
    apply eq_of_retained_contacts_subset hO
    rw [← equalitySites_liftPlane, ← equalitySites_liftPlane S O', e]
  · intro a ha
    obtain ⟨V, _, hc, hn, he⟩ := ha.1
    obtain rfl := (interpolant_iff hc hn).mp he
    exact ⟨_, ha, rfl⟩

theorem finite_retainedPlanes (S : Finset Pt) : (retainedPlanes S).Finite :=
  (liftPlane_bijOn S).finite_iff_finite.mp (finite_retainedDisks S)

theorem cyclic_cell (ha : a ∈ retainedPlanes S) :
    ∃ O ∈ retainedDisks S, a = liftPlane O ∧
      convexHull ℝ (equalitySites S a) = O.face S ∧
      (O.face S).extremePoints ℝ = equalitySites S a := by
  obtain ⟨O, hO, rfl⟩ := (liftPlane_bijOn S).surjOn ha
  rw [equalitySites_liftPlane]
  exact ⟨O, hO, rfl, rfl, O.extremePoints_face S⟩

theorem isClosed_retained_union (S : Finset Pt) :
    IsClosed (⋃ O ∈ retainedDisks S, O.face S) :=
  (finite_retainedDisks S).isClosed_biUnion fun O _ => O.isClosed_face S

theorem FiniteMesh.gridDisk_retained {D : MeshData} (M : FiniteMesh D)
    {n i : ℕ} {z : ℤ × ℤ} (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    (D.square i).gridDisk n z ∈ retainedDisks (M.sites n) := by
  refine mem_retainedDisks.mpr ⟨M.gridDisk_empty hd, ?_⟩
  rw [M.gridDisk_boundarySites hi hd, ncard_coe_finset, OrientedSquare.card_gridVertices]
  decide

end DelaunayChains.MeshLimit
