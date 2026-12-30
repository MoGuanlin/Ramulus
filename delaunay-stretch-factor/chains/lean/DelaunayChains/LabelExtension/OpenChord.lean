module

public import DelaunayChains.Basic
import DelaunayChains.ChainReduction.SegmentIntersections
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set
open scoped InnerProductSpace

def diskPlane (D : Disk) : Pt →ᵃ[ℝ] ℝ where
  toFun z := 2 * ⟪D.center, z⟫_ℝ + D.radius ^ 2 - ‖D.center‖ ^ 2
  linear := (2 : ℝ) • innerₗ Pt D.center
  map_vadd' z v := by
    rw [vadd_eq_add, vadd_eq_add, inner_add_right, LinearMap.smul_apply,
      smul_eq_mul, innerₗ_apply_apply]
    ring

theorem diskPlane_apply (D : Disk) (z : Pt) :
    diskPlane D z = 2 * ⟪D.center, z⟫_ℝ + D.radius ^ 2 - ‖D.center‖ ^ 2 := rfl

theorem norm_sq_sub_diskPlane (D : Disk) (z : Pt) :
    ‖z‖ ^ 2 - diskPlane D z = D.power z := by
  rw [diskPlane_apply, Disk.power, dist_eq_norm, norm_sub_sq_real, real_inner_comm z D.center]
  ring

theorem diskPlane_eq_iff (D : Disk) (z : Pt) :
    diskPlane D z = ‖z‖ ^ 2 ↔ z ∈ D.circle := by
  rw [← D.power_eq_zero_iff, ← norm_sq_sub_diskPlane, sub_eq_zero, eq_comm]

variable {S : Set Pt} {D B : Disk} {a b c d z : Pt}

theorem power_nonneg_of_clear (h : Disjoint D.openDisk S) (hz : z ∈ S) :
    0 ≤ D.power z :=
  le_of_not_gt fun hn => h.notMem_of_mem_right hz ((D.power_neg_iff z).mp hn)

theorem diskPlane_le_norm_sq (h : Disjoint D.openDisk S) (hz : z ∈ S) :
    diskPlane D z ≤ ‖z‖ ^ 2 := by
  rw [← sub_nonneg, norm_sq_sub_diskPlane]
  exact power_nonneg_of_clear h hz

structure EmptyChord (S : Set Pt) (D : Disk) (a b : Pt) : Prop where
  ne : a ≠ b
  left_mem : a ∈ S ∩ D.circle
  right_mem : b ∈ S ∩ D.circle
  clear : Disjoint D.openDisk S

namespace EmptyChord

variable (h : EmptyChord S D a b)
include h

theorem symm : EmptyChord S D b a :=
  ⟨h.ne.symm, h.right_mem, h.left_mem, h.clear⟩

theorem openSegment_subset_openDisk : openSegment ℝ a b ⊆ D.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall h.left_mem.2)
    (Metric.sphere_subset_closedBall h.right_mem.2) h.ne

theorem disjoint_sites : Disjoint (openSegment ℝ a b) S :=
  h.clear.mono_left h.openSegment_subset_openDisk

theorem segment_inter_sites : segment ℝ a b ∩ S = {a, b} := by
  rw [← insert_endpoints_openSegment, insert_inter_of_mem h.left_mem.1,
    insert_inter_of_mem h.right_mem.1, h.disjoint_sites.inter_eq, insert_empty_eq]

theorem diskPlane_sub_combo (B : Disk) {s t : ℝ} (hst : s + t = 1) :
    diskPlane D (s • a + t • b) - diskPlane B (s • a + t • b) =
      s * B.power a + t * B.power b := by
  rw [Convex.combo_affine_apply hst, Convex.combo_affine_apply hst,
    (diskPlane_eq_iff D a).mpr h.left_mem.2, (diskPlane_eq_iff D b).mpr h.right_mem.2,
    ← norm_sq_sub_diskPlane, ← norm_sq_sub_diskPlane]
  simp only [smul_eq_mul]
  ring

theorem diskPlane_le_on_segment (hB : Disjoint B.openDisk S) (hz : z ∈ segment ℝ a b) :
    diskPlane B z ≤ diskPlane D z := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rw [← sub_nonneg, h.diskPlane_sub_combo B hst]
  exact add_nonneg (mul_nonneg hs (power_nonneg_of_clear hB h.left_mem.1))
    (mul_nonneg ht (power_nonneg_of_clear hB h.right_mem.1))

theorem diskPlane_eq_iff_contacts (hB : Disjoint B.openDisk S) (hz : z ∈ openSegment ℝ a b) :
    diskPlane D z = diskPlane B z ↔ a ∈ B.circle ∧ b ∈ B.circle := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rw [← sub_eq_zero, h.diskPlane_sub_combo B hst,
    add_eq_zero_iff_of_nonneg (mul_nonneg hs.le (power_nonneg_of_clear hB h.left_mem.1))
      (mul_nonneg ht.le (power_nonneg_of_clear hB h.right_mem.1)),
    mul_eq_zero_iff_left hs.ne', mul_eq_zero_iff_left ht.ne',
    B.power_eq_zero_iff, B.power_eq_zero_iff]

variable (k : EmptyChord S B c d)
include k

theorem diskPlane_eq_of_inter (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ c d) :
    diskPlane D z = diskPlane B z :=
  le_antisymm (k.diskPlane_le_on_segment h.clear hz') (h.diskPlane_le_on_segment k.clear hz)

theorem mutual_contacts (hz : z ∈ openSegment ℝ a b) (hz' : z ∈ openSegment ℝ c d) :
    (a ∈ B.circle ∧ b ∈ B.circle) ∧ (c ∈ D.circle ∧ d ∈ D.circle) := by
  have he := h.diskPlane_eq_of_inter k (openSegment_subset_segment ℝ a b hz)
    (openSegment_subset_segment ℝ c d hz')
  exact ⟨(h.diskPlane_eq_iff_contacts k.clear hz).mp he,
    (k.diskPlane_eq_iff_contacts h.clear hz').mp he.symm⟩

theorem pair_eq_of_ne (hne : D ≠ B) (hz : z ∈ openSegment ℝ a b)
    (hz' : z ∈ openSegment ℝ c d) : ({a, b} : Set Pt) = {c, d} := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := h.mutual_contacts k hz hz'
  exact (Disk.circle_inter_circle_of_two hne h.ne ⟨h.left_mem.2, ha⟩ ⟨h.right_mem.2, hb⟩).symm.trans
    (Disk.circle_inter_circle_of_two hne k.ne ⟨hc, k.left_mem.2⟩ ⟨hd, k.right_mem.2⟩)

theorem pair_eq_of_common_endpoint (hp : (({a, b} : Set Pt) ∩ {c, d}).Nonempty)
    (hz : z ∈ openSegment ℝ a b) (hz' : z ∈ openSegment ℝ c d) :
    ({a, b} : Set Pt) = {c, d} := by
  rw [← h.segment_inter_sites, ← k.segment_inter_sites] at hp ⊢
  obtain ⟨p, ⟨hp, hs⟩, hp', _⟩ := hp
  have hi : (segment ℝ a b ∩ segment ℝ c d).Nontrivial :=
    ⟨p, ⟨hp, hp'⟩, z, ⟨openSegment_subset_segment ℝ a b hz,
      openSegment_subset_segment ℝ c d hz'⟩, fun he => h.disjoint_sites.notMem_of_mem_left hz
        (he ▸ hs)⟩
  have hab := ChainReduction.segment_subset_of_nontrivial_inter h.ne
    (h.disjoint_sites.notMem_of_mem_right k.left_mem.1)
    (h.disjoint_sites.notMem_of_mem_right k.right_mem.1) hi
  rw [inter_comm] at hi
  have hcd := ChainReduction.segment_subset_of_nontrivial_inter k.ne
    (k.disjoint_sites.notMem_of_mem_right h.left_mem.1)
    (k.disjoint_sites.notMem_of_mem_right h.right_mem.1) hi
  rw [hab.antisymm hcd]

theorem disjoint_openSegment (hne : ({a, b} : Set Pt) ≠ {c, d})
    (hsame : D = B → (({a, b} : Set Pt) ∩ {c, d}).Nonempty) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  rcases eq_or_ne D B with he | hd
  · exact h.pair_eq_of_common_endpoint k (hsame he) hz hz'
  · exact h.pair_eq_of_ne k hd hz hz'

end EmptyChord
end DelaunayChains.LabelExtension
