module

public import DelaunayDirect.DelaunayCompletion.OldDistances

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open CapFamily

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P Q : ι → Pt}
  {b M : ℕ} {V : ℤ → ι} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ β : ℤ → ℝ}

structure IsometricCompletion (F : Finset (ι × ι × ι)) (P : ι → Pt) (M : ℕ)
    {S : Finset Pt} (T : DelaunayTriangulation S) (e : faceGraph F ↪g T.graph) : Prop where
  card_le : S.card ≤ (vertices F).card + M + M ^ 2
  position : ∀ i, (e i).val = P i.val
  old_face : ∀ ⦃t⦄, t ∈ F → ∃! U : Triangle, U ∈ T.triangles ∧
    (U.vertices : Set Pt) = P '' (corners t : Set ι) ∧ U.region = faceRegion P t
  distance : ∀ a z, d_D T (e a) (e z) = d_K P a z
  label_le : ∀ u : vertices F → ℝ,
    (∀ i j, (faceGraph F).Adj i j → |u i - u j| ≤ dist (P i.val) (P j.val)) →
    ∀ a z, u z - u a ≤ d_D T (e a) (e z)

namespace IsometricCompletion

variable {S : Finset Pt} {T : DelaunayTriangulation S} {e : faceGraph F ↪g T.graph}
  (completion : IsometricCompletion F P M T e)
include completion

theorem dist_eq (a z : vertices F) : dist (e a) (e z) = dist (P a.val) (P z.val) := by
  change dist (e a).val (e z).val = _
  rw [completion.position, completion.position]

theorem d_D_eq_of_walk (u : vertices F → ℝ)
    (hu : ∀ i j, (faceGraph F).Adj i j → |u i - u j| ≤ dist (P i.val) (P j.val))
    {a z : vertices F} (p : (faceGraph F).Walk a z)
    (tight : walkCost (edgeCost P) p = u z - u a) :
    d_D T (e a) (e z) = u z - u a :=
  le_antisymm ((completion.distance a z).trans_le ((d_K_le_walkCost P p).trans_eq tight))
    (completion.label_le u hu a z)

end IsometricCompletion

theorem SortedDisk.isometric_completion {f : ℤ → ℕ → ι} {rs : List ℤ} {ws : List ι}
    (disk : SortedDisk F P b M h β (cappedState F b m f Q) rs ws)
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f) (d : DiskCircuit F b V) :
    IsometricCompletion F P M disk.triangulation disk.oldEmbedding where
  card_le := disk.card_sites.2
  position := disk.oldEmbedding_apply
  old_face := fun _ ht => disk.old_face ht
  distance := disk.d_D_oldEmbedding c d
  label_le := disk.old_label_le_d_D c

namespace DiskCircuit

variable [Infinite ι] (d : DiskCircuit F b V)
  (vec : ∀ i ∈ Finset.Ico (0 : ℤ) b, P (V (i + 1)) - P (V i) = D.L i • unitDir (D.α i))
  (pos : FaceSigns F P) (angles : BoundaryAngles F V P D)
include d vec pos angles

theorem isometric_completion_of_admissible (ha : D.Admissible h m φ) :
    ∃ (S : Finset Pt) (T : DelaunayTriangulation S) (e : faceGraph F ↪g T.graph),
      IsometricCompletion F P (start m b) T e := by
  obtain ⟨_, _, _, c, _, _, disk⟩ := d.exists_sorted_disk ha vec pos angles ha.sorting_run.2.1
  exact ⟨_, _, _, disk.isometric_completion c d⟩

theorem isometric_completion :
    ∃ h m φ, D.Admissible h m φ ∧
      ∃ (S : Finset Pt) (T : DelaunayTriangulation S) (e : faceGraph F ↪g T.graph),
        IsometricCompletion F P (start m b) T e := by
  obtain ⟨h, m, φ, ha⟩ := D.exists_admissible
  exact ⟨h, m, φ, ha, d.isometric_completion_of_admissible vec pos angles ha⟩

end DiskCircuit
end DelaunayDirect.DelaunayCompletion.IndexedFaces
