import DelaunayChains.LabelExtension.FutureProjection

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set Switch
open scoped InnerProductSpace

variable {N : LimitFigureBounds} {R : PositiveRun} {X : Pt} {s : ℝ}

theorem projection_div_cos (X V : Pt) (hc : 0 < cos s) :
    ⟪X - V, normal s⟫_ℝ / cos s = (x X - x V) + (y X - y V) * tan s := by
  rw [inner_sub_normal, add_div, mul_div_cancel_right₀ _ hc.ne', mul_div_assoc,
    tan_eq_sin_div_cos]

namespace PositiveRun.Incoming

variable (hr : R.Incoming N)
include hr

theorem time_mem (hs : s ∈ Icc R.a R.g) : s ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨hl, hu⟩ := incoming_angle N
  exact ⟨by linarith only [hl, hr.finish, R.span, hs.1, one_le_pi_div_two],
    by linarith only [hu, hr.finish, hs.2, pi_div_two_pos]⟩

theorem projection_nonneg (hs : s ∈ Icc R.a R.g) (hy : y X ≤ y (apex N))
    (hp : 0 ≤ ⟪X - apex N, normal N.g_star⟫_ℝ) :
    0 ≤ ⟪X - apex N, normal s⟫_ℝ := by
  have hg := hr.time_mem (right_mem_Icc.mpr R.ordered.le)
  rw [hr.finish] at hg
  have hcs := cos_pos_of_mem_Ioo (hr.time_mem hs)
  have hcg := cos_pos_of_mem_Ioo hg
  have ht := strictMonoOn_tan.monotoneOn (hr.time_mem hs) hg (hs.2.trans_eq hr.finish)
  have hnorm : 0 ≤ ⟪X - apex N, normal s⟫_ℝ / cos s := by
    have h := div_nonneg hp hcg.le
    rw [projection_div_cos _ _ hcg] at h
    rw [projection_div_cos _ _ hcs]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr hy)))
  simpa only [zero_mul] using (le_div_iff₀ hcs).mp hnorm

end PositiveRun.Incoming

namespace UnitPeriod.Tests

variable {P : UnitPeriod N} {τ : Pt} {κ : ℝ}
variable (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hr : R.Incoming N)
include h hk hr

theorem incoming_projection_pos (hX : X ∈ P.forwardSites τ κ) (hs : s ∈ Ico R.a R.g) :
    0 < ⟪X - R.site .short s, normal s⟫_ℝ := by
  obtain ⟨hy, hp, _⟩ := h.forward_projection hk hX
  have hm := Ico_subset_Icc_self hs
  rw [← sub_add_sub_cancel X (apex N) (R.site .short s), inner_add_left]
  refine add_pos_of_nonneg_of_pos (hr.projection_nonneg hm hy hp) ?_
  rw [← hr.short_end, inner_sub_left, sub_pos]
  exact R.projection_strictMonoOn .short hm hm (right_mem_Icc.mpr R.ordered.le) hs.2

theorem incoming_power_strictAntiOn (hX : X ∈ P.forwardSites τ κ) :
    StrictAntiOn (fun s => (R.disk s).power X) (Icc R.a R.g) :=
  R.power_strictAntiOn_of_projection X Subset.rfl fun _ hs =>
    h.incoming_projection_pos hk hr hX (Ioo_subset_Ico_self hs)

theorem switch_power_le_end (hX : X ∈ P.forwardSites τ κ) :
    unitDisk.power X ≤ (R.disk R.g).power X := by
  rw [← sub_nonpos, hr.power_sub]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonpos_of_nonneg hr.coeff_neg.le (h.forward_projection hk hX).2.1)

theorem incoming_power_nonneg (hX : X ∈ P.forwardSites τ κ) (hs : s ∈ Icc R.a R.g) :
    0 ≤ (R.disk s).power X := by
  calc
    0 ≤ unitDisk.power X := h.forward_power_nonneg hk hX
    _ ≤ (R.disk R.g).power X := h.switch_power_le_end hk hr hX
    _ ≤ (R.disk s).power X := (h.incoming_power_strictAntiOn hk hr hX).antitoneOn hs
      (right_mem_Icc.mpr R.ordered.le) hs.2

theorem incoming_power_eq_zero_iff (hX : X ∈ P.forwardSites τ κ) (hs : s ∈ Icc R.a R.g) :
    (R.disk s).power X = 0 ↔ s = R.g ∧ (X = apex N ∨ X = normal (startAngle N)) := by
  have hg := right_mem_Icc.mpr R.ordered.le
  constructor
  · intro hz
    have he : s = R.g := hs.2.eq_or_lt.resolve_right fun hlt =>
      (h.incoming_power_nonneg hk hr hX hg).not_gt
        ((h.incoming_power_strictAntiOn hk hr hX hs hg hlt).trans_eq hz)
    subst s
    have hu := le_antisymm ((h.switch_power_le_end hk hr hX).trans_eq hz)
      (h.forward_power_nonneg hk hX)
    have hp := hr.power_sub X
    rw [hu, hz, sub_zero, eq_comm, mul_eq_zero_iff_left two_ne_zero,
      mul_eq_zero_iff_left hr.coeff_neg.ne, (h.forward_projection hk hX).2.2] at hp
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [← hr.short_end]
      exact R.power_self .short hg
    · rw [← hr.long_end]
      exact R.power_self .long hg

theorem incoming_contacts (hs : s ∈ Icc R.a R.g) :
    Disjoint (R.disk s).openDisk (P.forwardSites τ κ) ∧
      (R.disk s).closedDisk ∩ P.forwardSites τ κ =
        if s = R.g then {apex N, normal (startAngle N)} else ∅ := by
  refine ⟨Set.disjoint_left.mpr fun _ hd hX =>
    (h.incoming_power_nonneg hk hr hX hs).not_gt ((Disk.power_neg_iff ..).mpr hd), ?_⟩
  ext X
  have hm : X ∈ (if s = R.g then {apex N, normal (startAngle N)} else (∅ : Set Pt)) ↔
      s = R.g ∧ (X = apex N ∨ X = normal (startAngle N)) := by
    by_cases he : s = R.g <;> simp [he]
  rw [hm, mem_inter_iff, ← Disk.power_nonpos_iff]
  constructor
  · rintro ⟨hd, hX⟩
    exact (h.incoming_power_eq_zero_iff hk hr hX hs).mp
      (le_antisymm hd (h.incoming_power_nonneg hk hr hX hs))
  · intro he
    have hX : X ∈ P.forwardSites τ κ := by
      rw [forwardSites_eq]
      left
      rcases he.2 with rfl | rfl
      · exact mem_insert ..
      · have hle := ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le
        exact mem_insert_of_mem _ (Or.inl ⟨_, left_mem_Icc.mpr hle, rfl⟩)
    exact ⟨((h.incoming_power_eq_zero_iff hk hr hX hs).mpr he).le, hX⟩

theorem incoming_run_contacts (hs : s ∈ Icc R.a R.g) :
    Disjoint (R.disk s).openDisk (R.sites ∪ P.forwardSites τ κ) ∧
      (R.disk s).closedDisk ∩ (R.sites ∪ P.forwardSites τ κ) =
        {R.site .short s, R.site .long s} := by
  obtain ⟨hd, hc⟩ := h.incoming_contacts hk hr hs
  rw [Set.disjoint_union_right, inter_union_distrib_left, R.closedDisk_inter_sites hs, hc]
  refine ⟨⟨R.disjoint_openDisk_sites hs, hd⟩, ?_⟩
  by_cases he : s = R.g
  · rw [ite_eq_left he, he, hr.short_end, hr.long_end, union_self]
  · rw [ite_eq_right he, union_empty]

end UnitPeriod.Tests
end DelaunayChains.LabelExtension
