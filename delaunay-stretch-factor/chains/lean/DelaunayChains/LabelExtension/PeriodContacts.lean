import DelaunayChains.LabelExtension.LaterArc
import DelaunayChains.LabelExtension.IncomingPower

noncomputable section

namespace DelaunayChains.LabelExtension

open Set Switch

def Clears (D : Disk) (S C : Set Pt) : Prop :=
  Disjoint D.openDisk S ∧ D.closedDisk ∩ S = C

namespace Clears

variable {D B : Disk} {S T C : Set Pt} (h : Clears D S C)
include h

theorem image (f : Pt → Pt) {a : ℝ} (ha : 0 < a)
    (hp : ∀ X, B.power (f X) = a * D.power X) : Clears B (f '' S) (f '' C) := by
  have ho : f ⁻¹' B.openDisk = D.openDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_neg_iff, hp, ← not_le, mul_nonneg_iff_of_pos_left ha,
      not_le, Disk.power_neg_iff]
  have hc : f ⁻¹' B.closedDisk = D.closedDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_nonpos_iff, hp, ← not_lt, mul_pos_iff_of_pos_left ha,
      not_lt, Disk.power_nonpos_iff]
  rw [Clears, Set.disjoint_image_right, ho, ← image_preimage_inter, hc, h.2]
  exact ⟨h.1, rfl⟩

theorem union (ht : Clears D T C) : Clears D (S ∪ T) C := by
  rw [Clears, Set.disjoint_union_right, inter_union_distrib_left, h.2, ht.2, union_self]
  exact ⟨⟨h.1, ht.1⟩, rfl⟩

theorem union_left (ht : Disjoint D.closedDisk T) : Clears D (T ∪ S) C := by
  rw [Clears, Set.disjoint_union_right, inter_union_distrib_left, ht.inter_eq, empty_union]
  exact ⟨⟨ht.mono_left Metric.ball_subset_closedBall, h.1⟩, h.2⟩

theorem on_circle : C ⊆ D.circle := by
  rw [← h.2]
  rintro X ⟨hd, hx⟩
  exact (Disk.power_eq_zero_iff ..).mp (le_antisymm ((Disk.power_nonpos_iff ..).mpr hd)
    (le_of_not_gt fun hn => Set.disjoint_left.mp h.1 ((Disk.power_neg_iff ..).mp hn) hx))

end Clears

namespace UnitPeriod

variable {N : LimitFigureBounds} {τ d : Pt} {κ s : ℝ} {D : Disk} {C : Set Pt}
  {P : UnitPeriod N} {R : PositiveRun}

inductive Generator (P : UnitPeriod N) : Disk → Set Pt → Prop where
  | fan : Generator P unitDisk (insert (apex N) (arc N))
  | run {s : ℝ} (hs : s ∈ Icc P.U.a P.U.g) : Generator P (conjDisk (P.U.disk s))
      {conjPt (P.U.site .short s), conjPt (P.U.site .long s)}

theorem Generator.mem_disks (hg : P.Generator D C) : D ∈ P.disks := by
  cases hg with
  | fan => exact P.unitDisk_mem_disks
  | run hs => exact P.runDisk_mem_disks hs

theorem periodDisk_next (P : UnitPeriod N) (hk : 0 < κ) (hf : τ = d + κ • conjPt τ) (s : ℝ) :
    periodDisk τ hk 1 ((P.U.inFrame (conjPt d) hk).disk s) = conjDisk (P.U.disk s) := by
  simp only [periodDisk, PositiveRun.inFrame, periodMap_one_of_fixed hf, map_smul, map_sub,
    conjPt_conjPt, smul_inv_smul₀ hk.ne', add_comm d, sub_add_cancel, pow_one,
    mul_inv_cancel_left₀ hk.ne', conjDisk]

namespace Tests

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
include h hk hj

theorem outgoing_future_contacts (hs : s ∈ Icc P.U.a P.U.g) :
    Clears (conjDisk (P.U.disk s)) (conjPt '' P.U.sites ∪ P.laterSites τ κ)
      {conjPt (P.U.site .short s), conjPt (P.U.site .long s)} := by
  have hr := P.next_incoming hk.pos hj.short_end hj.long_end
  have hc := Clears.image (h.incoming_run_contacts hk hr hs) (periodMap τ κ 1)
    (pow_pos (pow_pos hk.pos 1) 2) (periodDisk_power τ hk.pos 1 _)
  rw [image_union, P.periodMap_next_sites hk.pos hj.fixed, periodMap_forwardSites,
    image_pair, P.periodMap_next_site hk.pos hj.fixed, P.periodMap_next_site hk.pos hj.fixed,
    P.periodDisk_next hk.pos hj.fixed] at hc
  exact hc

theorem first_contacts (hr : R.Incoming N) (ha : -N.H ≤ R.a) (hg : P.Generator D C) :
    Clears D (R.sites ∪ P.forwardSites τ κ) C := by
  rw [forwardSites_eq, ← union_assoc]
  cases hg with
  | fan =>
    rw [union_comm]
    exact Clears.union_left (P.incident_contacts hr) (Set.disjoint_left.mpr fun _ hd hx =>
      (h.later_power_pos hk hx).not_ge ((Disk.power_nonpos_iff ..).mpr hd))
  | run hs =>
    have hc := Clears.union (h.outgoing_run_contacts hr ha hs) (h.outgoing_future_contacts hk hj hs)
    have hu : conjPt '' P.U.sites ⊆ R.sites ∪ P.sites :=
      fun _ hx => Or.inr (mem_insert_of_mem _ (Or.inr hx))
    rwa [← union_assoc, union_eq_self_of_subset_right hu] at hc

theorem level_contacts (hr : R.Incoming N) (ha : -N.H ≤ R.a) (l : ℕ) (hg : P.Generator D C) :
    Clears (periodDisk τ hk.pos l D) (R.sites ∪ P.forwardSites τ κ) (periodMap τ κ l '' C) := by
  induction l generalizing R with
  | zero =>
    rw [periodDisk_zero, show periodMap τ κ 0 = id from funext (periodMap_zero τ κ), image_id]
    exact h.first_contacts hk hj hr ha hg
  | succ l ih =>
    have hn := P.next_incoming hk.pos hj.short_end hj.long_end
    have hj₀ : -N.H ≤ P.U.a := by
      linarith only [N.hH_bounds.1, (P.anchored.shape_U P.start).2]
    have hc := (ih hn hj₀).image (periodMap τ κ 1) (pow_pos (pow_pos hk.pos 1) 2)
      (periodDisk_power τ hk.pos 1 _)
    rw [image_union, P.periodMap_next_sites hk.pos hj.fixed, periodMap_forwardSites,
      image_image, ← periodDisk_add, Nat.add_comm 1 l] at hc
    simp only [← periodMap_add, Nat.add_comm 1 l] at hc
    rw [forwardSites_eq, sites, ← insert_union, union_assoc (insert _ _), ← union_assoc]
    exact hc.union_left (h.later_incoming_fan_disjoint hk hj hr ha (Nat.succ_pos l) hg.mem_disks)

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
