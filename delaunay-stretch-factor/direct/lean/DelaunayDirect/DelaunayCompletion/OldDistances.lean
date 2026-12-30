module

public import DelaunayDirect.DelaunayCompletion.ExchangeLabels

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open CapFamily
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {V : ℤ → ι} {b : ℕ}

theorem reachable_of_face {t : ι × ι × ι} (ht : t ∈ F) {i j : vertices F}
    (hi : i.val ∈ corners t) (hj : j.val ∈ corners t) : (faceGraph F).Reachable i j := by
  rcases eq_or_ne i j with rfl | ne
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (G := faceGraph F) ⟨ne, t, ht, hi, hj⟩

theorem faceGraph_preconnected (hc : IsPreconnected (realization F)) :
    (faceGraph F).Preconnected := by
  intro a b
  let seen (t : ι × ι × ι) := ∃ i : vertices F, i.val ∈ corners t ∧ (faceGraph F).Reachable a i
  let A := F.filter seen
  let B := F.filter (fun t => ¬seen t)
  have cover : realization F ⊆ realization A ∪ realization B := by
    rw [← realization_union, show A ∪ B = F from Finset.filter_union_filter_not_eq seen F]
  obtain ⟨s, hs, ha⟩ := Finset.mem_biUnion.mp a.property
  obtain ⟨t, ht, hb⟩ := Finset.mem_biUnion.mp b.property
  have hsA : s ∈ A := Finset.mem_filter.mpr ⟨hs, a, ha, .rfl⟩
  by_contra h
  have htB : t ∈ B := by
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    rintro ⟨i, hi, ai⟩
    exact h (ai.trans (reachable_of_face ht hi hb))
  obtain ⟨w, _, hwA, hwB⟩ := isPreconnected_closed_iff.mp hc _ _
    (isClosed_realization A) (isClosed_realization B) cover
    ⟨basisVertex a.val, basisVertex_mem_realization.mpr a.property,
      mem_realization.mpr ⟨s, hsA, basisVertex_mem_simplex.mpr ha⟩⟩
    ⟨basisVertex b.val, basisVertex_mem_realization.mpr b.property,
      mem_realization.mpr ⟨t, htB, basisVertex_mem_simplex.mpr hb⟩⟩
  obtain ⟨u, hu, hwu⟩ := mem_realization.mp hwA
  obtain ⟨v, hv, hwv⟩ := mem_realization.mp hwB
  obtain ⟨k, hku, hkv⟩ := Finset.not_disjoint_iff.mp
    (disjoint_simplex_iff.not.mp (Set.not_disjoint_iff.mpr ⟨w, hwu, hwv⟩))
  obtain ⟨huF, i, hi, ai⟩ := Finset.mem_filter.mp hu
  exact (Finset.mem_filter.mp hv).2 ⟨⟨k, corners_subset_vertices huF hku⟩, hkv,
    ai.trans (reachable_of_face huF hi hku)⟩

theorem DiskCircuit.isConnected_realization (d : DiskCircuit F b V) :
    IsConnected (realization F) := by
  obtain ⟨e, _⟩ := d.disk.chart
  rw [isConnected_iff_connectedSpace, e.connectedSpace_iff, ← isConnected_iff_connectedSpace]
  exact (convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem DiskCircuit.reachable (d : DiskCircuit F b V) (a z : vertices F) :
    (faceGraph F).Reachable a z :=
  faceGraph_preconnected d.isConnected_realization.isPreconnected a z

variable (P : ι → Pt)

def edgeCost (i j : vertices F) : ℝ := dist (P i.val) (P j.val)

def d_K (a z : vertices F) : ℝ := pathDist (faceGraph F) (edgeCost P) a z

theorem d_K_le_walkCost {a z : vertices F} (p : (faceGraph F).Walk a z) :
    d_K P a z ≤ walkCost (edgeCost P) p :=
  pathDist_le_walkCost _ (fun _ _ => dist_nonneg) p

theorem DiskCircuit.exists_shortest_d_K (d : DiskCircuit F b V) (a z : vertices F) :
    ∃ p : (faceGraph F).Path a z, walkCost (edgeCost P) p.val = d_K P a z :=
  exists_shortest_path _ (fun _ _ => dist_nonneg) (d.reachable a z)

@[simp] theorem d_K_self (a : vertices F) : d_K P a a = 0 := by
  refine le_antisymm (d_K_le_walkCost P .nil) (le_csInf ⟨0, .nil, rfl⟩ ?_)
  rintro _ ⟨p, rfl⟩
  simpa using label_le_walkCost (edgeCost P) (fun _ => 0) (fun _ _ _ => by simp [edgeCost]) p

theorem DiskCircuit.d_K_step (d : DiskCircuit F b V) (a : vertices F)
    {i j : vertices F} (e : (faceGraph F).Adj i j) :
    d_K P a j - d_K P a i ≤ dist (P i.val) (P j.val) := by
  obtain ⟨p, hp⟩ := d.exists_shortest_d_K P a i
  have le := d_K_le_walkCost P (p.val.append (.cons e .nil))
  rw [walkCost_append, hp, walkCost_cons, walkCost_nil, add_zero] at le
  exact sub_le_iff_le_add'.mpr le

theorem DiskCircuit.d_K_feasible (d : DiskCircuit F b V) (a i j : vertices F)
    (e : (faceGraph F).Adj i j) :
    |d_K P a i - d_K P a j| ≤ dist (P i.val) (P j.val) := by
  refine abs_sub_le_iff.mpr ⟨?_, d.d_K_step P a e⟩
  rw [dist_comm]
  exact d.d_K_step P a e.symm

namespace SortedDisk

variable {P Q : ι → Pt} {M : ℕ} {h : ℝ} {β : ℤ → ℝ} {rs : List ℤ} {ws : List ι}
  {a z : vertices F}

section Retention

variable {s : ExchangeState ι} (disk : SortedDisk F P b M h β s rs ws)
include disk

theorem walkCost_oldEmbedding (p : (faceGraph F).Walk a z) :
    walkCost dist (p.map disk.oldEmbedding.toHom) = walkCost (edgeCost P) p := by
  induction p with
  | nil => rfl
  | @cons i j k e p ih =>
    rw [SimpleGraph.Walk.map_cons, walkCost_cons, walkCost_cons, ih]
    exact congrArg (· + walkCost (edgeCost P) p) (disk.oldEmbedding_dist i j)

theorem d_D_le_d_K (d : DiskCircuit F b V) (a z : vertices F) :
    d_D disk.triangulation (disk.oldEmbedding a) (disk.oldEmbedding z) ≤ d_K P a z := by
  obtain ⟨p, hp⟩ := d.exists_shortest_d_K P a z
  exact (d_D_le_walkCost disk.triangulation _ _ (p.val.map disk.oldEmbedding.toHom)).trans_eq
    ((disk.walkCost_oldEmbedding p.val).trans hp)

end Retention

variable {m : ℤ → ℕ} {f : ℤ → ℕ → ι}
  (disk : SortedDisk F P b M h β (cappedState F b m f Q) rs ws)
  (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
include disk c

theorem old_label_le_walkCost (u : vertices F → ℝ)
    (hu : ∀ i j, (faceGraph F).Adj i j → |u i - u j| ≤ dist (P i.val) (P j.val))
    (p : disk.triangulation.graph.Walk (disk.oldEmbedding a) (disk.oldEmbedding z)) :
    u z - u a ≤ walkCost dist p := by
  obtain ⟨g, old, step⟩ := disk.extend_feasible c u hu
  have bound := label_le_walkCost dist g (fun i j e => (abs_sub_le_iff.mp (step i j e)).2) p
  rwa [old, old] at bound

theorem old_label_le_d_D (u : vertices F → ℝ)
    (hu : ∀ i j, (faceGraph F).Adj i j → |u i - u j| ≤ dist (P i.val) (P j.val))
    (a z : vertices F) :
    u z - u a ≤ d_D disk.triangulation (disk.oldEmbedding a) (disk.oldEmbedding z) := by
  apply le_csInf
  · obtain ⟨p⟩ := disk.triangulation.reachable (disk.oldEmbedding a) (disk.oldEmbedding z)
    exact ⟨_, Set.mem_range_self p⟩
  · rintro _ ⟨p, rfl⟩
    exact disk.old_label_le_walkCost c u hu p

theorem d_K_le_completed_walkCost (d : DiskCircuit F b V)
    (p : disk.triangulation.graph.Walk (disk.oldEmbedding a) (disk.oldEmbedding z)) :
    d_K P a z ≤ walkCost dist p := by
  simpa only [d_K_self, sub_zero] using
    disk.old_label_le_walkCost c (d_K P a) (d.d_K_feasible P a) p

theorem d_D_oldEmbedding (d : DiskCircuit F b V) (a z : vertices F) :
    d_D disk.triangulation (disk.oldEmbedding a) (disk.oldEmbedding z) = d_K P a z := by
  refine le_antisymm (disk.d_D_le_d_K d a z) ?_
  simpa only [d_K_self, sub_zero] using
    disk.old_label_le_d_D c (d_K P a) (d.d_K_feasible P a) a z

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
