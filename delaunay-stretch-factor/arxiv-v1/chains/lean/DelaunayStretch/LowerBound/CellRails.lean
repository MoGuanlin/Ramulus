module

public import DelaunayStretch.LowerBound.PowerCells
public import DelaunayStretch.LowerBound.RailIncidence
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Ladder Side

namespace DiskChain

variable {n : ℕ} (Q : DiskChain n) {l i r : Fin (n + 1)}

theorem circle_inter_powerCell_of_neighbors (hl : l.succ = i.castSucc)
    (hr : i.succ = r.castSucc) :
    (Q.disk i).circle ∩ Q.powerCell i =
      (Q.disk i).circle \ ((Q.disk l).openDisk ∪ (Q.disk r).openDisk) := by
  ext p
  rw [mem_inter_iff, mem_sdiff, mem_union, not_or]
  refine and_congr_right fun hp => ?_
  rw [Q.mem_powerCell_of_mem_circle_iff hp]
  constructor
  · exact fun h => ⟨h l (neighbor_iff.mpr (.inr hl)), h r (neighbor_iff.mpr (.inl hr))⟩
  · rintro ⟨ha, hb⟩ j hj
    rcases neighbor_iff.mp hj with h | h
    · rwa [Fin.strictMono_castSucc.injective (h.symm.trans hr)]
    · rwa [Fin.strictMono_succ.injective (h.trans hl.symm)]

theorem circle_inter_powerCell_of_last (hl : l.succ = i.castSucc)
    (hi : i.succ = Fin.last _) :
    (Q.disk i).circle ∩ Q.powerCell i = (Q.disk i).circle \ (Q.disk l).openDisk := by
  ext p
  rw [mem_inter_iff, mem_sdiff]
  refine and_congr_right fun hp => ?_
  rw [Q.mem_powerCell_of_mem_circle_iff hp]
  refine ⟨fun h => h l (neighbor_iff.mpr (.inr hl)), fun ha j hj => ?_⟩
  rcases neighbor_iff.mp hj with h | h
  · exact ((Fin.castSucc_lt_last j).ne (h.symm.trans hi)).elim
  · rwa [Fin.strictMono_succ.injective (h.trans hl.symm)]

theorem neighbor_rev_rev : Neighbor i.rev r.rev ↔ Neighbor i r := by
  rw [neighbor_iff, neighbor_iff, ← Fin.rev_castSucc, ← Fin.rev_succ,
    ← Fin.rev_castSucc, ← Fin.rev_succ, Fin.rev_inj, Fin.rev_inj]
  exact or_comm.trans (or_congr eq_comm eq_comm)

end DiskChain

namespace LowerBound

theorem mirrorDisk_mirrorDisk (O : Disk) : mirrorDisk (mirrorDisk O) = O := by
  simp only [mirrorDisk, mirrorPoint_mirrorPoint]

namespace TwoWingChain

variable {m : ℕ}

theorem rev_leftDisk (i : Fin m) : (leftDisk i).rev = rightDisk i.rev := by
  apply Fin.ext
  simp only [leftDisk, rightDisk, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ]
  omega

theorem rev_rightDisk (i : Fin m) : (rightDisk i).rev = leftDisk i.rev := by
  rw [Fin.rev_eq_iff, rev_leftDisk, Fin.rev_rev]

theorem rev_rootIndex (m : ℕ) : (rootIndex m).rev = rootIndex m := by
  simp [Fin.ext_iff, rootIndex]

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}

theorem disk_rev (i : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).disk i.rev = mirrorDisk ((twoWingChain C n).disk i) := by
  cases i using diskCases with
  | left j => rw [rev_leftDisk, disk_right, disk_left, mirrorDisk_mirrorDisk]
  | root => rw [rev_rootIndex, disk_root, mirror_rootDisk]
  | right j => rw [rev_rightDisk, disk_left, Fin.rev_rev, disk_right]

theorem powerCell_rev (i : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).powerCell i.rev = mirrorPoint '' (twoWingChain C n).powerCell i := by
  rw [mirrorPoint_involutive.image_eq_preimage_symm]
  ext p
  rw [mem_preimage, DiskChain.mem_powerCell_iff, DiskChain.mem_powerCell_iff,
    Fin.rev_surjective.forall]
  simp only [disk_rev, ← Disk.power_nonpos_iff, mirrorDisk_power, DiskChain.neighbor_rev_rev]

private theorem circle_inter_powerCell_right (i : Fin (wingCount R n)) :
    ((twoWingChain C n).disk (rightDisk i)).circle ∩ (twoWingChain C n).powerCell (rightDisk i) =
      ⋃ s, CappedWing.arc C n i s := by
  cases i using Fin.lastCases with
  | cast j =>
    rw [(twoWingChain C n).circle_inter_powerCell_of_neighbors (i := rightDisk j.castSucc)
      (l := (Fin.natAdd (wingCount R n) j.castSucc).castSucc) (r := rightDisk j.succ) rfl rfl,
      disk_right, disk_right_neighbor, disk_right]
    exact (CappedWing.connecting_caps C n j).2
  | last =>
    rw [(twoWingChain C n).circle_inter_powerCell_of_last (i := rightDisk (Fin.last _))
      (l := (Fin.natAdd (wingCount R n) (Fin.last _)).castSucc) rfl rfl,
      disk_right, disk_right_neighbor]
    have h := CappedWing.terminal_caps C n
    dsimp only at h
    rwa [((CappedWing.pencil C n (Fin.last _)).cap_interiors).2, sdiff_self_inter] at h

private theorem circle_inter_powerCell_root (n : ℕ) :
    ((twoWingChain C n).disk (rootIndex _)).circle ∩ (twoWingChain C n).powerCell (rootIndex _) =
      ⋃ s, arc C n (rootIndex _) s := by
  rw [(twoWingChain C n).circle_inter_powerCell_of_neighbors (i := rootIndex _)
    (l := leftDisk (Fin.last _)) (r := rightDisk 0) rfl rfl, disk_root, disk_left,
    Fin.rev_last, disk_right, CappedWing.disk_zero, rightWingBlock_firstDisk]
  simp_rw [arc_root, rootDisk_gateArcs]
  exact (rootDisk_connecting_caps C n).2.2

theorem circle_inter_powerCell (i : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk i).circle ∩ (twoWingChain C n).powerCell i =
      ⋃ s, arc C n i s := by
  cases i using diskCases with
  | left j =>
    simp_rw [arc_left]
    rw [← image_iUnion, ← circle_inter_powerCell_right,
      image_inter mirrorPoint_involutive.injective, mirrorPoint_circle, ← disk_rev,
      ← powerCell_rev, rev_rightDisk, Fin.rev_rev]
  | root => exact circle_inter_powerCell_root C n
  | right j =>
    simp_rw [arc_right]
    exact circle_inter_powerCell_right C j

theorem mem_iUnion_arc_of_mem_circle_iff {i : Fin (wingCount R n + wingCount R n + 1)} {p : Pt}
    (hp : p ∈ ((twoWingChain C n).disk i).circle) :
    p ∈ ⋃ s, arc C n i s ↔
      ∀ j, DiskChain.Neighbor i j → p ∉ ((twoWingChain C n).disk j).openDisk := by
  rw [← circle_inter_powerCell, mem_inter_iff, and_iff_right hp,
    DiskChain.mem_powerCell_of_mem_circle_iff _ hp]

theorem arc_subset_powerCell (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    arc C n i s ⊆ (twoWingChain C n).powerCell i := by
  have h := subset_iUnion (arc C n i) s
  rw [← circle_inter_powerCell] at h
  exact h.trans inter_subset_right

theorem iUnion_circle_inter_powerCell (n : ℕ) :
    (⋃ i, ((twoWingChain C n).disk i).circle ∩ (twoWingChain C n).powerCell i) =
      railCurve C n := by
  simp_rw [circle_inter_powerCell, iUnion_arcs]

theorem railCurve_subset_diskUnion (n : ℕ) : railCurve C n ⊆ (twoWingChain C n).diskUnion := by
  rw [← iUnion_circle_inter_powerCell]
  exact iUnion_subset fun i =>
    inter_subset_right.trans ((twoWingChain C n).powerCell_subset_diskUnion i)

theorem entrance_gate_subset_powerCell (i : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).G i.castSucc ⊆ (twoWingChain C n).powerCell i :=
  ((twoWingChain C n).convex_powerCell i).segment_subset
    (arc_subset_powerCell C i upper (entrance_mem_arc C i upper))
    (arc_subset_powerCell C i lower (entrance_mem_arc C i lower))

theorem exit_gate_subset_powerCell (i : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).G i.succ ⊆ (twoWingChain C n).powerCell i :=
  ((twoWingChain C n).convex_powerCell i).segment_subset
    (arc_subset_powerCell C i upper (exit_mem_arc C i upper))
    (arc_subset_powerCell C i lower (exit_mem_arc C i lower))

theorem powerCell_inter_eq_gate (k : Fin (wingCount R n + wingCount R n)) :
    (twoWingChain C n).powerCell k.castSucc ∩ (twoWingChain C n).powerCell k.succ =
      (twoWingChain C n).G k.castSucc.succ :=
  Subset.antisymm ((twoWingChain C n).powerCell_inter_subset_gate k)
    (subset_inter (exit_gate_subset_powerCell C k.castSucc)
      (entrance_gate_subset_powerCell C k.succ))

end TwoWingChain
end LowerBound
end DelaunayStretch
