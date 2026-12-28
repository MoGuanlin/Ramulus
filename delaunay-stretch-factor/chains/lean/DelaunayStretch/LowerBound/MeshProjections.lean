module

public import DelaunayStretch.LowerBound.ArcProjections
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ}

theorem meshStartIndex_add_count_lt (R : ODERootData) (k : Fin (n + 1)) :
    (meshStartIndex R k).val + (meshes R n k).count < wingCount R n := by
  cases k using Fin.cases with
  | zero =>
    rw [show (meshStartIndex R (n := n) 0).val = 0 from rfl, Nat.zero_add]
    exact (restartIndex R (n := n) 0).isLt
  | succ j => exact (switchIndex R j).isLt

def meshIndex (R : ODERootData) (k : Fin (n + 1)) (j : Fin (meshes R n k).count) :
    Fin (wingCount R n) :=
  ⟨(meshStartIndex R k).val + j.val,
    (Nat.add_lt_add_left j.isLt _).trans (meshStartIndex_add_count_lt R k)⟩

theorem meshIndex_strictMono (R : ODERootData) (k : Fin (n + 1)) :
    StrictMono (meshIndex R k) :=
  fun _ _ h => Nat.add_lt_add_left h _

namespace TwoWingChain

variable (C : LowerNumericCertificate R) (hn : 0 < n) (k : Fin (n + 1)) (s : Side)
  (j : Fin (meshes R n k).count)

theorem disk_mesh :
    (twoWingChain C n).disk (rightDisk (meshIndex R k j)) = cellDisk C k j.isLt :=
  (disk_right C n _).trans (CappedWing.mesh_occurrence C k j rfl).1

theorem pos_mesh_entrance :
    (twoWingChain C n).pos (tag (rightDisk (meshIndex R k j)).castSucc s) =
      (nodeGate R k j).endpoint s := by
  rw [rightDisk_castSucc, pos_right, CappedWing.pos_gate,
    (CappedWing.mesh_occurrence C (i := meshIndex R k j) k j rfl).2.1]

theorem pos_mesh_exit :
    (twoWingChain C n).pos (tag (rightDisk (meshIndex R k j)).succ s) =
      (nodeGate R k (j.val + 1)).endpoint s := by
  rw [rightDisk_succ, pos_right]
  exact (CappedWing.mesh_occurrence C (i := meshIndex R k j) k j rfl).2.2 s

theorem arc_mesh :
    let M := meshes R n k
    arc C n (rightDisk (meshIndex R k j)) s =
      (fun θ => (cellGate R k j θ).endpoint s) '' Icc (M.node j) (M.node (j.val + 1)) := by
  dsimp only [arc]
  rw [disk_mesh, pos_mesh_entrance, pos_mesh_exit, cellGate_endpoint_image C k j.isLt]

theorem arcAngle_mesh {θ : ℝ}
    (hθ : θ ∈ Icc ((meshes R n k).node j) ((meshes R n k).node (j.val + 1))) :
    let z := (meshes R n k).control j θ
    arcAngle C n (rightDisk (meshIndex R k j)) s ((cellGate R k j θ).endpoint s) =
      if sideSign s = meshSign k then railShortAngle θ z else railLongAngle θ z := by
  rw [arcAngle, disk_mesh, cellGate_arcPos C k j.isLt hθ, sub_sub_cancel]

abbrev meshPortion : RailPortion where
  count := (meshes R n k).count
  arc i := markedAngles C n (rightDisk (meshIndex R k i)) s
  radius i := ((twoWingChain C n).disk (rightDisk (meshIndex R k i))).radius
  radius_nonneg _ := ((twoWingChain C n).disk _).radius_pos.le
  ordered i := sub_le_sub_left ((twoWingChain C n).ordered (rightDisk (meshIndex R k i)) s) _

theorem arcPoint_of_angle {i : Fin (wingCount R n + wingCount R n + 1)} {A : ℝ}
    (hA : A ∈ Icc (markedAngles C n i s).finish (markedAngles C n i s).start) :
    let p := ((twoWingChain C n).disk i).arcPoint s (π / 2 - A)
    p ∈ arc C n i s ∧ arcAngle C n i s p = A := by
  let Q := twoWingChain C n
  have ht : π / 2 - A ∈ Icc ((Q.disk i).arcPos s (Q.pos (tag i.castSucc s)))
      ((Q.disk i).arcPos s (Q.pos (tag i.succ s))) :=
    ⟨le_sub_comm.mp hA.2, sub_le_comm.mp hA.1⟩
  have ht' : π / 2 - A ∈ Ioc (-π) π :=
    ⟨(Complex.neg_pi_lt_arg _).trans_le ht.1, ht.2.trans (Complex.arg_le_pi _)⟩
  refine ⟨⟨_, ht, rfl⟩, ?_⟩
  rw [arcAngle, Disk.arcPos_arcPoint _ _ ht', sub_sub_cancel]

theorem meshPortion_angle {A : ℝ}
    (hA : A ∈ Icc ((meshPortion C k s).arc j).finish ((meshPortion C k s).arc j).start) :
    let M := meshes R n k
    ∃ θ ∈ Icc (M.node j) (M.node (j.val + 1)),
      A = if sideSign s = meshSign k then railShortAngle θ (M.control j θ)
        else railLongAngle θ (M.control j θ) := by
  obtain ⟨hp, he⟩ := arcPoint_of_angle C s (i := rightDisk (meshIndex R k j)) hA
  rw [arc_mesh] at hp
  obtain ⟨θ, hθ, h⟩ := hp
  exact ⟨θ, hθ, he.symm.trans ((congrArg _ h.symm).trans (arcAngle_mesh C k s j hθ))⟩

theorem meshPortion_short_angles (hs : sideSign s = meshSign k) :
    (meshPortion C k s).AnglesIn (Icc 0.27 0.34) := by
  intro i A hA
  obtain ⟨θ, hθ, he⟩ := meshPortion_angle C k s i hA
  rw [he, ite_eq_left hs]
  exact Ioo_subset_Icc_self ((meshes R n k).angles C i.isLt hθ).1

theorem meshPortion_long_angles (hs : sideSign s ≠ meshSign k) :
    (meshPortion C k s).AnglesIn (Icc 0.87 1.82) := by
  intro i A hA
  obtain ⟨θ, hθ, he⟩ := meshPortion_angle C k s i hA
  rw [he, ite_eq_right hs]
  exact Ioo_subset_Icc_self ((meshes R n k).angles C i.isLt hθ).2

theorem meshPortion_cycle_long_angles (l : Fin n) :
    (meshPortion C l.succ (shortSide (l.val + 1))).AnglesIn (Icc 0.87 1.10) := by
  intro i A hA
  obtain ⟨θ, hθ, he⟩ := meshPortion_angle C l.succ _ i hA
  have hs : sideSign (shortSide (l.val + 1)) ≠ meshSign l.succ :=
    mt (sideSign_eq_iff _ l).mp (shortSide_succ_ne l)
  rw [he, ite_eq_right hs]
  exact Ioo_subset_Icc_self (cycle_angles C l i.isLt hθ).2

private theorem sum_to_node {m b : ℕ} (hb : b ≤ m) (p : ℕ → Pt) (F : Pt → Pt → ℝ)
    (hF : ∀ x y z, F x y + F y z = F x z) {g : Fin m → ℝ}
    (hg : ∀ i, g i = F (p i) (p (i.val + 1))) :
    (∑ i : Fin m with i.val < b, g i) = F (p 0) (p b) := by
  let f (a : ℕ) := F (p 0) (p a)
  have hz : f 0 = 0 := add_left_cancel ((hF (p 0) (p 0) (p 0)).trans (add_zero _).symm)
  calc
    _ = ∑ a ∈ Finset.range b, (f (a + 1) - f a) := by
      refine Finset.sum_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h) ?_ (fun i _ => (hg i).trans (eq_sub_iff_add_eq'.mpr ?_))
      · intro a ha
        have h := Finset.mem_range.mp ha
        exact ⟨⟨a, h.trans_le hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · exact hF _ _ _
    _ = _ := by rw [Finset.sum_range_sub, hz, sub_zero]

variable {b : ℕ}

include hn in
theorem meshPortion_length_to_node (hb : b ≤ (meshes R n k).count) :
    let P := meshPortion C k s
    (∑ i : Fin (meshes R n k).count with i.val < b, P.radius i * (P.arc i).span) =
      railLabel C n ((nodeGate R k b).endpoint s) -
        railLabel C n ((nodeGate R k 0).endpoint s) := by
  intro P
  refine sum_to_node hb (fun a => (nodeGate R k a).endpoint s)
    (fun p q => railLabel C n q - railLabel C n p) (fun _ _ _ => sub_add_sub_cancel' ..) ?_
  intro i
  rw [← pos_mesh_entrance C k s i, ← pos_mesh_exit C k s i]
  exact (railLabel_sub_eq_span C hn (entrance_mem_arc C _ s) (exit_mem_arc C _ s)).symm

theorem meshPortion_projection_to_node (hb : b ≤ (meshes R n k).count) (B : ℝ) :
    let P := meshPortion C k s
    (∑ i : Fin (meshes R n k).count with i.val < b, P.radius i * (P.arc i).projection B) =
      railProjection s B ((nodeGate R k 0).endpoint s) ((nodeGate R k b).endpoint s) := by
  intro P
  refine sum_to_node hb (fun a => (nodeGate R k a).endpoint s)
    (railProjection s B) (railProjection_add s B) ?_
  intro i
  rw [← pos_mesh_entrance C k s i, ← pos_mesh_exit C k s i]
  exact (railProjection_eq_projection C B (entrance_mem_arc C _ s) (exit_mem_arc C _ s)).symm

include hn in
theorem meshPortion_excess_to_node (hb : b ≤ (meshes R n k).count) (B : ℝ) :
    let P := meshPortion C k s
    (∑ i : Fin (meshes R n k).count with i.val < b, P.radius i * (P.arc i).excess B) =
      railExcess C n s B ((nodeGate R k 0).endpoint s) ((nodeGate R k b).endpoint s) := by
  intro P
  refine sum_to_node hb (fun a => (nodeGate R k a).endpoint s)
    (railExcess C n s B) (railExcess_add C n s B) ?_
  intro i
  rw [← pos_mesh_entrance C k s i, ← pos_mesh_exit C k s i]
  exact (railExcess_arc C hn _ s B).symm

include hn in
theorem meshPortion_length :
    (meshPortion C k s).length =
      railLabel C n ((nodeGate R k (meshes R n k).count).endpoint s) -
        railLabel C n ((nodeGate R k 0).endpoint s) := by
  simpa only [Fin.isLt, Finset.filter_true, RailPortion.length] using
    meshPortion_length_to_node C hn k s le_rfl

theorem meshPortion_projection (B : ℝ) :
    (meshPortion C k s).projection B = railProjection s B
      ((nodeGate R k 0).endpoint s) ((nodeGate R k (meshes R n k).count).endpoint s) := by
  simpa only [Fin.isLt, Finset.filter_true, RailPortion.projection] using
    meshPortion_projection_to_node C k s le_rfl B

include hn in
theorem meshPortion_excess (B : ℝ) :
    (meshPortion C k s).excess B = railExcess C n s B
      ((nodeGate R k 0).endpoint s) ((nodeGate R k (meshes R n k).count).endpoint s) := by
  rw [RailPortion.excess_eq, meshPortion_projection, meshPortion_length C hn, railExcess]

theorem meshPortion_length_frozen :
    let M := meshes R n k
    (meshPortion C k s).length = if sideSign s = meshSign k then M.frozenEnd.shortLength M.u
      else M.frozenEnd.longLength M.u := by
  refine Eq.trans ?_ (meshBlock_total C k s)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [meshPortion, RailArc.span, markedAngles, subarcAngles, arcAngle]
  rw [disk_mesh, pos_mesh_entrance, pos_mesh_exit, sub_sub_sub_cancel_left]
  rfl

theorem meshPortion_long_projection (hs : sideSign s ≠ meshSign k) (B : ℝ) :
    let M := meshes R n k
    (meshPortion C k s).projection B = M.frozenEnd.longProjection M.u M.a M.b B := by
  have he : meshSign k = -sideSign s := by
    rcases eq_or_eq_neg_of_abs_eq (abs_meshSign k) with h | h <;> cases s <;>
      norm_num [sideSign, h] at hs <;> norm_num [sideSign, h]
  have he' : (-1 : ℝ) ^ (k.val - 1) = -sideSign s := he
  have hu : ((meshes R n k).nodeFlow 0).h = (meshes R n k).u := by
    simp [FrozenMesh.nodeFlow, FrozenMesh.width, railWidth_start]
  have hx : ((meshes R n k).nodeFlow 0).X = 0 := by simp [FrozenMesh.nodeFlow]
  have hy : ((meshes R n k).nodeFlow 0).Y = 0 := by simp [FrozenMesh.nodeFlow]
  dsimp only
  rw [meshPortion_projection, railProjection_eq]
  cases s <;> simp only [PlanarGate.endpoint, PlanarGate.x_line, PlanarGate.y_line] <;>
    simp [nodeGate, onMesh_frozen_eq, advance, he, he', hu, hx, hy, sideSign, planarGate, x, y,
      FrozenMesh.frozenEnd, RailState.longProjection, RailState.longX, RailState.longY] <;> ring

include hn

theorem meshPortion_excess_prefix (B : ℝ) {p : Pt}
    (hp : p ∈ arc C n (rightDisk (meshIndex R k j)) s) :
    let P := meshPortion C k s
    (P.prefixes (P.cutAt j ⟨_, arcAngle_mem C hp⟩)).excess B =
      railExcess C n s B ((nodeGate R k 0).endpoint s) p := by
  intro P
  rw [RailPortion.excess_cutAt]
  have he := meshPortion_excess_to_node C hn k s j.isLt.le B
  have hp' := railExcess_prefix C hn B hp
  dsimp only at hp'
  rw [pos_mesh_entrance] at hp'
  exact (congrArg₂ (· + ·) he hp'.symm).trans (railExcess_add C n s B _ _ _)

end TwoWingChain
end DelaunayStretch.LowerBound
