module

public import DelaunayDirect.DelaunayCompletion.CapLabels

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open CapFamily
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P Q : ι → Pt}
  {u v : ι → ℝ} {x y z w : ι} {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {r : ℤ}
  {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}

namespace RhombusAttachment

theorem feasible_union_faces (a : RhombusAttachment F x y z w) (old : Feasible F Q v)
    (left : |v x - v w| ≤ dist (Q x) (Q w)) (right : |v w - v z| ≤ dist (Q w) (Q z))
    (diag : |v y - v w| = 0) : Feasible (F ∪ faces x y z w) Q v := by
  have from_w (i : ι) (hi : i ∈ vertices (faces x y z w)) :
      |v w - v i| ≤ dist (Q w) (Q i) := by
    simp only [vertices_faces, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rwa [abs_sub_comm, dist_comm]
    · rw [abs_sub_comm, diag]
      exact dist_nonneg
    · exact right
    · simp
  apply old.union
  intro i j pair
  by_cases hw : w ∈ ({i, j} : Finset ι)
  · obtain ⟨hi, hj⟩ := vertices_of_pair pair
    rcases Finset.mem_insert.mp hw with rfl | hjw
    · exact from_w j hj
    · obtain rfl := Finset.mem_singleton.mp hjw
      rw [abs_sub_comm, dist_comm]
      exact from_w i hi
  have prior : {i, j} ⊆ vertices F := by
    intro k hk
    have mem : k ∈ vertices (F ∪ faces x y z w) := by
      rw [vertices_union]
      exact Finset.mem_union_right _ (subset_vertices_of_mem_simplices pair hk)
    rw [a.vertices_union_faces, Finset.mem_insert] at mem
    exact mem.resolve_left (fun eq => hw (eq ▸ hk))
  exact old ((a.old_subface prior pair).elim a.first.subface_mem a.second.subface_mem)

theorem Positioned.new_edge_bounds {R : Rhombus} (place : Positioned x y z w Q R)
    (a : RhombusAttachment F x y z w) (old : Feasible F Q v) (copy : v w = v y) :
    |v x - v w| ≤ dist (Q x) (Q w) ∧ |v w - v z| ≤ dist (Q w) (Q z) := by
  obtain ⟨xy, yz, xw, wz⟩ := R.side_lengths
  have left := old.exposed a.first
  have right := old.exposed a.second
  rw [place.atX, place.atY, xy] at left
  rw [place.atY, place.atZ, yz] at right
  rw [copy, place.atX, place.atY', place.atZ, xw, wz]
  exact ⟨left, right⟩

end RhombusAttachment

namespace ExchangeState

def attachLabel (s : ExchangeState ι) (r : ℤ) (w : ι) (u : ι → ℝ) : ι → ℝ :=
  Function.update u w (u (s.V (r + 1)))

@[simp] theorem attachLabel_fresh : s.attachLabel r w u w = u (s.V (r + 1)) :=
  Function.update_self _ _ _

theorem attachLabel_old (fresh : w ∉ vertices s.faces) :
    Set.EqOn (s.attachLabel r w u) u (vertices s.faces) :=
  fun i hi => Function.update_of_ne (show i ≠ w from fun eq => fresh (eq ▸ hi)) _ _

theorem attachLabel_changes
    (a : RhombusAttachment s.faces (s.V r) (s.V (r + 1)) (s.V (r + 2)) w) (u : ι → ℝ) :
    let v := s.attachLabel r w u
    |v (s.V (r + 1)) - v w| = 0 ∧
      v (s.V r) - v w = u (s.V r) - u (s.V (r + 1)) ∧
      v w - v (s.V (r + 2)) = u (s.V (r + 1)) - u (s.V (r + 2)) := by
  have old := attachLabel_old (r := r) (u := u) a.fresh
  dsimp only
  rw [old a.first.ends.1, old a.first.ends.2, old a.second.ends.2, attachLabel_fresh,
    sub_self, abs_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem attachLabel_boundary (c : CyclicBoundary s.faces M s.V) (fresh : w ∉ vertices s.faces)
    (u : ι → ℝ) (k : ℤ) : s.attachLabel r w u ((s.attach M r w).V k) = u (s.V k) := by
  change s.attachLabel r w u (PeriodicSwap.replaceVertex M r w s.V k) = _
  rw [PeriodicSwap.replaceVertex]
  split
  · obtain ⟨q, rfl⟩ := (slotResidue_eq_iff c.pos).mp ‹_›
    rw [attachLabel_fresh]
    exact congrArg u (c.periodic.int_mul q (r + 1)).symm
  · exact attachLabel_old fresh (c.exposed k).ends.1

theorem attach_feasible (c : LiftedBoundary s.faces M s.V s.P h β)
    (hi : Inversion β r (r + 1)) (fresh : w ∉ vertices s.faces) (hu : Feasible s.faces s.P u) :
    let t := s.attach M r w
    Feasible t.faces t.P (s.attachLabel r w u) := by
  have a := c.boundary.attachment fresh r
  have keep := attachLabel_old (r := r) (u := u) fresh
  have old := hu.of_eqOn (c.attach_fresh hi fresh).1 keep
  have copy := (attachLabel_fresh (s := s) (r := r) (w := w) (u := u)).trans
    (keep a.first.ends.2).symm
  obtain ⟨left, right⟩ := (c.positioned_rhombus hi fresh).new_edge_bounds a old copy
  exact a.feasible_union_faces old left right (attachLabel_changes a u).1

end ExchangeState

theorem ExchangeRun.extend_feasible (e : ExchangeRun s M h β rs ws) (hu : Feasible s.faces s.P u) :
    let t := s.run M rs ws
    ∃ v, Set.EqOn v u (vertices s.faces) ∧ Feasible t.faces t.P v ∧
      ∀ k, v (t.V k) = u (s.V k) := by
  refine (e.attach_induction (A := fun t _ =>
    vertices s.faces ⊆ vertices t.faces ∧
      ∃ v, Set.EqOn v u (vertices s.faces) ∧ Feasible t.faces t.P v ∧
        ∀ k, v (t.V k) = u (s.V k)) ?_ ?_).2
  · exact ⟨Finset.Subset.refl _, u, Set.eqOn_refl _ _, hu, fun _ => rfl⟩
  · rintro t γ r w c hi a ⟨sub, v, old, hv, slots⟩
    have keep := ExchangeState.attachLabel_old (r := r) (u := v) a.fresh
    refine ⟨?_, t.attachLabel r w v, (keep.mono (Finset.coe_subset.mpr sub)).trans old,
      ExchangeState.attach_feasible c hi a.fresh hv, fun k => ?_⟩
    · rw [ExchangeState.attach, a.vertices_union_faces]
      exact sub.trans (Finset.subset_insert _ _)
    · exact (ExchangeState.attachLabel_boundary c.boundary a.fresh v k).trans (slots k)

namespace SortedDisk

section Sites

variable (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (s.run M rs ws)
local notation "R" => ExchangeState.P (s.run M rs ws)
local notation "S" => Finset.image R (vertices K)

def siteLabel (v : ι → ℝ) (p : S) : ℝ := v (disk.siteEquiv.symm p).val

@[simp] theorem siteLabel_apply (v : ι → ℝ) (i : vertices K) :
    disk.siteLabel v (disk.siteEquiv i) = v i.val := by
  rw [siteLabel, Equiv.symm_apply_apply]

@[simp] theorem siteLabel_old (v : ι → ℝ) (i : vertices F) :
    disk.siteLabel v (disk.oldEmbedding i) = v i.val :=
  disk.siteLabel_apply v (disk.retains.graphEmbedding i)

theorem feasible_iff_siteLabel :
    Feasible K R v ↔ ∀ p q, disk.triangulation.graph.Adj p q →
      |disk.siteLabel v p - disk.siteLabel v q| ≤ dist p q := by
  rw [feasible_iff_faceGraph, disk.siteEquiv.surjective.forall₂]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [siteLabel_apply, siteLabel_apply, siteEquiv_dist]
  exact imp_congr (disk.graphIso.map_adj_iff (v := i) (w := j)).symm Iff.rfl

end Sites

variable {m : ℤ → ℕ} {f : ℤ → ℕ → ι}
  (disk : SortedDisk F P b M h β (cappedState F b m f Q) rs ws)
  (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
include disk c

theorem extend_indexed (hu : Feasible F P u) :
    let t := (cappedState F b m f Q).run M rs ws
    ∃ v, Set.EqOn v u (vertices F) ∧ Feasible t.faces t.P v ∧
      (∀ i ∈ Finset.Ico (0 : ℤ) b, ∀ j ≤ 2 * m i,
        v (f i j) = labelPlane m f Q u i (Q (f i j))) ∧
      ∀ k, v (t.V k) = v (boundaryVertex b m f k) := by
  obtain ⟨a, old, ha, slots⟩ := c.extend_feasible disk.capped.retains.positions hu
  obtain ⟨v, keep, hv, same⟩ := disk.run.extend_feasible ha
  have sub := Finset.coe_subset.mpr disk.capped.retains.vertices_subset
  refine ⟨v, (keep.mono sub).trans old, hv, ?_, fun k => ?_⟩
  · intro i hi j hj
    have mem : f i j ∈ vertices (relabel (CapIndex.faces (m i)) (f i)) := by
      rw [vertices_relabel, (CapIndex.faces_stage (c.pos i hi)).slots]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩)
    have incl : relabel (CapIndex.faces (m i)) (f i) ⊆
        CapFamily.capped F (Finset.Ico (0 : ℤ) b) m f :=
      fun _ ht => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, ht⟩)
    exact (keep (Finset.biUnion_subset_biUnion_of_subset_left corners incl mem)).trans
      (slots i hi j hj)
  · exact (same k).trans (keep (disk.run.initial.boundary.exposed k).ends.1).symm

theorem extend_feasible (u : vertices F → ℝ)
    (hu : ∀ i j, (faceGraph F).Adj i j → |u i - u j| ≤ dist (P i.val) (P j.val)) :
    ∃ g : _ → ℝ, (∀ i, g (disk.oldEmbedding i) = u i) ∧
      ∀ p q, disk.triangulation.graph.Adj p q → |g p - g q| ≤ dist p q := by
  let a := Function.extend Subtype.val u (fun _ => 0)
  have value (i : vertices F) : a i.val = u i := Subtype.val_injective.extend_apply _ _ i
  have ha : Feasible F P a := by
    rw [feasible_iff_faceGraph]
    simpa only [value] using hu
  obtain ⟨v, old, hv, _⟩ := disk.extend_indexed c ha
  refine ⟨disk.siteLabel v, fun i => ?_, disk.feasible_iff_siteLabel.mp hv⟩
  rw [siteLabel_old, old i.property, value]

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
