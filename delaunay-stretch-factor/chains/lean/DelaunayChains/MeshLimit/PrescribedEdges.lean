module

public import DelaunayChains.MeshLimit.GridDisk
public import DelaunayChains.MeshLimit.EmptyChord
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

namespace OrientedSquare

variable (B : OrientedSquare) (n : ℕ) (z : ℤ × ℤ)

def cellInterior : Set Pt :=
  {p | x (B.placement.symm p) / meshStep n ∈ Ioo (z.1 : ℝ) (z.1 + 1) ∧
       y (B.placement.symm p) / meshStep n ∈ Ioo (z.2 : ℝ) (z.2 + 1)}

theorem cellInterior_unique {u v : ℤ × ℤ} {p : Pt}
    (hu : p ∈ B.cellInterior n u) (hv : p ∈ B.cellInterior n v) : u = v := by
  have eq {r : ℝ} {i j : ℤ} (hi : r ∈ Ioo (i : ℝ) (i + 1)) (hj : r ∈ Ioo (j : ℝ) (j + 1)) :
      i = j := (Int.floor_eq_iff.mpr ⟨hi.1.le, hi.2⟩).symm.trans
        (Int.floor_eq_iff.mpr ⟨hj.1.le, hj.2⟩)
  exact Prod.ext (eq hu.1 hv.1) (eq hu.2 hv.2)

theorem diagonal_in_cell :
    openSegment ℝ (B.diagonal n z).1 (B.diagonal n z).2 ⊆ B.cellInterior n z := by
  intro p hp
  have hq := mem_image_of_mem B.placement.symm.toAffineEquiv.toAffineMap hp
  rw [image_openSegment] at hq
  change B.placement.symm p ∈ openSegment ℝ (B.placement.symm (B.diagonal n z).1)
    (B.placement.symm (B.diagonal n z).2) at hq
  simp only [diagonal, latticePoint, B.placement.symm_apply_apply] at hq
  obtain ⟨a, b, ha, hb, hab, he⟩ := hq
  have coord (k : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
      (u * (k * meshStep n) + v * ((k + 1 : ℤ) * meshStep n)) / meshStep n ∈
        Ioo (k : ℝ) (k + 1) := by
    rw [show u * (k * meshStep n) + v * ((k + 1 : ℤ) * meshStep n) =
      ((u + v) * k + v) * meshStep n by push_cast; ring, hs, one_mul,
      mul_div_cancel_right₀ _ (meshStep_pos n).ne']
    exact ⟨by linarith, by linarith⟩
  rw [cellInterior, mem_ofPred, ← he]
  exact ⟨coord _ ha hb hab, by
    simpa [y, add_comm] using coord z.2 hb ha ((add_comm b a).trans hab)⟩

theorem diagonal_in_disk :
    openSegment ℝ (B.diagonal n z).1 (B.diagonal n z).2 ⊆ (B.gridDisk n z).closedDisk :=
  (openSegment_subset_segment _ _ _).trans ((segment_subset_convexHull
    (B.diagonal_mem n z).1 (B.diagonal_mem n z).2).trans (B.gridHull_subset_disk n z))

end OrientedSquare

structure ChordDisks (D : MeshData) where
  disk : ℕ → Disk
  ne : ∀ j, (D.chord j).1 ≠ (D.chord j).2
  on_circle : ∀ j, (D.chord j).1 ∈ (disk j).circle ∧ (D.chord j).2 ∈ (disk j).circle
  clear : ∀ j, Disjoint D.K (disk j).openDisk
  shared : ∀ j k, disk j = disk k →
    ({(D.chord j).1, (D.chord j).2} ∩ {(D.chord k).1, (D.chord k).2} : Set Pt).Nonempty

def edgeInterior : Sym2 Pt → Set Pt := Sym2.lift ⟨openSegment ℝ, openSegment_symm ℝ⟩

namespace MeshData

variable (D : MeshData) (n : ℕ)

def gridEdges : Set (Pt × Pt) :=
  {e | ∃ i ≤ n, ∃ z, ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i ∧
    (D.square i).diagonal n z = e}

def prescribed : Set (Sym2 Pt) :=
  Sym2.mk.uncurry '' (D.chord '' Iic n ∪ D.gridEdges n)

theorem chord_prescribed {j : ℕ} (hj : j ≤ n) :
    s((D.chord j).1, (D.chord j).2) ∈ D.prescribed n :=
  ⟨_, .inl ⟨j, hj, rfl⟩, rfl⟩

theorem diagonal_prescribed {i : ℕ} {z : ℤ × ℤ} (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    Sym2.mk.uncurry ((D.square i).diagonal n z) ∈ D.prescribed n :=
  ⟨_, .inr ⟨i, hi, z, hd, rfl⟩, rfl⟩

theorem gridHull_separation (C : ChordDisks D) {i : ℕ} {z : ℤ × ℤ}
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    let H := convexHull ℝ ((D.square i).gridVertices n z : Set Pt)
    (∀ k, k ≠ i → Disjoint H (D.patch k)) ∧ ∀ j, Disjoint H (C.disk j).openDisk := by
  have hs := ((D.square i).gridHull_subset_disk n z).trans hd
  exact ⟨fun k hk => Set.disjoint_left.mpr fun _ hp hq => hk (D.patch_unique hq (hs hp)),
    fun j => (C.clear j).mono_left fun _ hp => (D.inside i (hs hp).1).1⟩

theorem gridEdge_in_K {e : Pt × Pt} (he : e ∈ D.gridEdges n) : openSegment ℝ e.1 e.2 ⊆ D.K := by
  obtain ⟨i, _, z, hd, rfl⟩ := he
  exact fun _ hp => (D.inside i (hd ((D.square i).diagonal_in_disk n z hp)).1).1

theorem gridEdge_unique {e f : Pt × Pt} (he : e ∈ D.gridEdges n) (hf : f ∈ D.gridEdges n)
    {p : Pt} (hp : p ∈ openSegment ℝ e.1 e.2) (hq : p ∈ openSegment ℝ f.1 f.2) : e = f := by
  obtain ⟨i, _, z, hd, rfl⟩ := he
  obtain ⟨j, _, w, hd', rfl⟩ := hf
  obtain rfl := D.patch_unique (hd ((D.square i).diagonal_in_disk n z hp))
    (hd' ((D.square j).diagonal_in_disk n w hq))
  obtain rfl := (D.square i).cellInterior_unique n ((D.square i).diagonal_in_cell n z hp)
    ((D.square i).diagonal_in_cell n w hq)
  rfl

end MeshData

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D) {n : ℕ}

theorem gridEdge_empty {e : Pt × Pt} (he : e ∈ D.gridEdges n) :
    ∃ O, EmptyChord (M.sites n) O e.1 e.2 := by
  obtain ⟨i, hi, z, hd, rfl⟩ := he
  refine ⟨_, (D.square i).diagonal_ne n z, ?_, ?_, M.gridDisk_empty hd⟩
  · rw [M.gridDisk_boundarySites hi hd]
    exact ((D.square i).diagonal_mem n z).1
  · rw [M.gridDisk_boundarySites hi hd]
    exact ((D.square i).diagonal_mem n z).2

theorem chord_empty {j : ℕ} (hj : j ≤ n) :
    EmptyChord (M.sites n) (C.disk j) (D.chord j).1 (D.chord j).2 :=
  ⟨C.ne j, ⟨(M.chord_mem hj).1, (C.on_circle j).1⟩, ⟨(M.chord_mem hj).2, (C.on_circle j).2⟩,
    (C.clear j).mono_left (M.subset_K n)⟩

include C in
theorem prescribed_empty {a b : Pt} (he : s(a, b) ∈ D.prescribed n) :
    ∃ O, EmptyChord (M.sites n) O a b := by
  obtain ⟨e, he, hab⟩ := he
  obtain ⟨O, hO⟩ : ∃ O, EmptyChord (M.sites n) O e.1 e.2 := by
    rcases he with ⟨j, hj, rfl⟩ | hg
    · exact ⟨_, M.chord_empty C hj⟩
    · exact M.gridEdge_empty hg
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨O, hO⟩
  · exact ⟨O, hO.symm⟩

end FiniteMesh

namespace MeshData

variable (D : MeshData) (n : ℕ)

theorem finite_prescribed : (D.prescribed n).Finite := by
  let M := D.finiteMesh
  refine (M.sites n).finite_toSet.sym2.subset ?_
  rintro _ ⟨e, he, rfl⟩
  rcases he with ⟨j, hj, rfl⟩ | hg
  · exact M.chord_mem hj
  · obtain ⟨_, h⟩ := M.gridEdge_empty hg
    exact ⟨h.left.1, h.right.1⟩

theorem prescribed_noncrossing (C : ChordDisks D) :
    (D.prescribed n).PairwiseDisjoint edgeInterior := by
  let M := D.finiteMesh
  rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne
  refine Set.disjoint_left.mpr fun p hp hq => hne ?_
  change p ∈ openSegment ℝ e.1 e.2 at hp
  change p ∈ openSegment ℝ f.1 f.2 at hq
  rcases he with ⟨j, hj, rfl⟩ | he <;> rcases hf with ⟨k, hk, rfl⟩ | hf
  · exact (M.chord_empty C hj).eq_of_meet (M.chord_empty C hk) (C.shared j k) hp hq
  · exact (Set.disjoint_left.mp (C.clear j) (D.gridEdge_in_K n hf hq)
      ((M.chord_empty C hj).inside hp)).elim
  · exact (Set.disjoint_left.mp (C.clear k) (D.gridEdge_in_K n he hp)
      ((M.chord_empty C hk).inside hq)).elim
  · exact congrArg Sym2.mk.uncurry (D.gridEdge_unique n he hf hp hq)

end MeshData

end DelaunayChains.MeshLimit
