import DelaunayChains.IntegerCoordinates.ScaleChoice

noncomputable section
namespace DelaunayChains.IntegerCoordinates

variable {S X : Finset Pt}

theorem abs_dist_sub_projected_dist_le (π : X → S) (x y : X) :
    |dist x y - dist (π x) (π y)| ≤ 2 * maxDisplacement π := by
  rw [← Real.dist_eq, two_mul]
  exact (dist_dist_dist_le x.val y.val (π x).val (π y).val).trans
    (add_le_add (dist_le_maxDisplacement π x) (dist_le_maxDisplacement π y))

variable {π : X → S} {x y : X}

theorem dist_le_of_same_fiber (he : π x = π y) :
    dist x y ≤ 2 * maxDisplacement π := by
  simpa only [he, dist_self, sub_zero, abs_dist] using abs_dist_sub_projected_dist_le π x y

theorem siteSeparation_sub_le_dist (hne : π x ≠ π y) :
    siteSeparation S - 2 * maxDisplacement π ≤ dist x y := by
  have hd := (abs_sub_le_iff.mp (abs_dist_sub_projected_dist_le π x y)).2
  exact (sub_le_sub (siteSeparation_le_dist hne) le_rfl).trans (sub_le_comm.mp hd)

theorem two_mul_maxDisplacement_lt_dist (hsep : maxDisplacement π < siteSeparation S / 4)
    (hne : π x ≠ π y) : 2 * maxDisplacement π < dist x y := by
  refine lt_of_lt_of_le ?_ (siteSeparation_sub_le_dist hne)
  linarith only [hsep]

theorem same_fiber_iff_dist_le (hsep : maxDisplacement π < siteSeparation S / 4) :
    π x = π y ↔ dist x y ≤ 2 * maxDisplacement π :=
  ⟨dist_le_of_same_fiber, fun hd => by_contra fun hne =>
    (two_mul_maxDisplacement_lt_dist hsep hne).not_ge hd⟩

section Diameter

variable {u v z : Pt}

def diameterDisk (hne : u ≠ v) : Disk :=
  ⟨midpoint ℝ u v, dist u v / 2, half_pos (dist_pos.mpr hne)⟩

theorem diameterDisk_endpoints (hne : u ≠ v) :
    u ∈ (diameterDisk hne).circle ∧ v ∈ (diameterDisk hne).circle := by
  simp only [Disk.mem_circle, diameterDisk, dist_left_midpoint, dist_right_midpoint,
    Real.norm_two, div_eq_inv_mul, and_self]

theorem dist_sq_add_dist_sq_le_of_mem_diameterDisk {hne : u ≠ v}
    (hz : z ∈ (diameterDisk hne).closedDisk) :
    dist z u ^ 2 + dist z v ^ 2 ≤ dist u v ^ 2 := by
  rw [Disk.mem_closedDisk] at hz
  change dist z (midpoint ℝ u v) ≤ dist u v / 2 at hz
  have hs := (sq_le_sq₀ dist_nonneg (half_pos (dist_pos.mpr hne)).le).mpr hz
  rw [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq]
  linarith only [hs]

theorem dist_lt_of_mem_diameterDisk {hne : u ≠ v}
    (hz : z ∈ (diameterDisk hne).closedDisk) (hu : z ≠ u) (hv : z ≠ v) :
    dist z u < dist u v ∧ dist z v < dist u v := by
  have hs := dist_sq_add_dist_sq_le_of_mem_diameterDisk hz
  constructor
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    exact (lt_add_of_pos_right _ (sq_pos_of_pos (dist_pos.mpr hv))).trans_le hs
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    exact (lt_add_of_pos_left _ (sq_pos_of_pos (dist_pos.mpr hu))).trans_le hs

end Diameter

section Cut

variable {p : S} {A : Set {x : X // π x = p}}

theorem exists_shortest_fiber_crossing (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    ∃ u ∈ A, ∃ v ∉ A, ∀ a ∈ A, ∀ b ∉ A, dist u v ≤ dist a b := by
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmin⟩ := Set.exists_min_image (A ×ˢ Aᶜ)
    (fun e => dist e.1 e.2) (Set.toFinite _) (ha.prod hb)
  exact ⟨u, hu, v, hv, fun a ha b hb => hmin (a, b) ⟨ha, hb⟩⟩

theorem shortest_fiber_crossing_disk_empty (hsep : maxDisplacement π < siteSeparation S / 4)
    {u v : {x : X // π x = p}} (hu : u ∈ A) (hv : v ∉ A)
    (hmin : ∀ a ∈ A, ∀ b ∉ A, dist u v ≤ dist a b) {hne : u.val.val ≠ v.val.val} :
    ∀ z ∈ X, z ≠ u.val.val → z ≠ v.val.val → z ∉ (diameterDisk hne).closedDisk := by
  intro z hz hzu hzv hin
  obtain ⟨h₁, h₂⟩ := dist_lt_of_mem_diameterDisk hin hzu hzv
  have hd : dist (⟨z, hz⟩ : X) u.val ≤ 2 * maxDisplacement π :=
    h₁.le.trans (dist_le_of_same_fiber (u.property.trans v.property.symm))
  have hp := ((same_fiber_iff_dist_le hsep).mpr hd).trans u.property
  let w : {x : X // π x = p} := ⟨⟨z, hz⟩, hp⟩
  by_cases hw : w ∈ A
  · exact h₂.not_ge (hmin w hw v hv)
  · exact h₁.not_ge ((hmin u hu w hw).trans_eq (dist_comm u w))

variable (gp : GeneralPosition X) (DX : DelaunayTriangulation X)
  (hsep : maxDisplacement π < siteSeparation S / 4)
include gp hsep

theorem adj_of_shortest_fiber_crossing {u v : {x : X // π x = p}}
    (hu : u ∈ A) (hv : v ∉ A) (hmin : ∀ a ∈ A, ∀ b ∉ A, dist u v ≤ dist a b) :
    (DX.graph.induce {x | π x = p}).Adj u v := by
  have hne : u.val ≠ v.val := Subtype.coe_ne_coe.mpr (ne_of_mem_of_not_mem hu hv)
  obtain ⟨hu', hv'⟩ := diameterDisk_endpoints (Subtype.coe_ne_coe.mpr hne)
  exact SimpleGraph.induce_adj.mpr (adj_of_empty_circle gp DX hne hu' hv'
    (shortest_fiber_crossing_disk_empty hsep hu hv hmin))

theorem exists_adj_fiber_crossing (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    ∃ u ∈ A, ∃ v ∉ A, (DX.graph.induce {x | π x = p}).Adj u v := by
  obtain ⟨u, hu, v, hv, hmin⟩ := exists_shortest_fiber_crossing ha hb
  exact ⟨u, hu, v, hv, adj_of_shortest_fiber_crossing gp DX hsep hu hv hmin⟩

theorem fiber_connected (hπ : Function.Surjective π) (p : S) :
    (DX.graph.induce {x | π x = p}).Connected := by
  let G := DX.graph.induce {x | π x = p}
  obtain ⟨x, hx⟩ := hπ p
  let a : {x : X // π x = p} := ⟨x, hx⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨a, ?_⟩
  intro b
  by_contra hb
  let R := {z | G.Reachable a z}
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_fiber_crossing gp DX hsep (A := R)
    ⟨a, .rfl⟩ ⟨b, hb⟩
  exact hv (SimpleGraph.Reachable.trans hu huv.reachable)

end Cut

theorem ScaleTests.fiber_connected {D : DelaunayTriangulation S} {α ρ : ℝ} {k : ℕ}
    (h : ScaleTests D α ρ k) (p : S) :
    ((roundedDelaunay D α k).graph.induce {x | copyProjection D α k x = p}).Connected :=
  IntegerCoordinates.fiber_connected (generalPosition_roundedSites D α k) (roundedDelaunay D α k)
    (lt_min_iff.mp h.displacement).2 (copyProjection_surjective D α k) p

end DelaunayChains.IntegerCoordinates
