import DelaunayChains.LimitFigure.FanRunEnd
import DelaunayChains.LimitFigure.PeriodProjection

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

theorem inner_unitDir_div_cos (z : ℂ) {s : ℝ} (hc : 0 < cos s) :
    ⟪z, unitDir s⟫_ℝ / cos s = z.re + z.im * tan s := by
  rw [inner_unitDir_coords, add_div, mul_div_cancel_right₀ _ hc.ne', mul_div_assoc,
    tan_eq_sin_div_cos]

theorem inner_unitDir_nonneg_of_le (fig : LimitFigureBounds) {s g : ℝ} {z : ℂ}
    (hs : s ∈ J_anchor fig.H) (hg : g ∈ J_anchor fig.H) (hsg : s ≤ g)
    (hy : z.im ≤ 0) (hp : 0 ≤ ⟪z, unitDir g⟫_ℝ) : 0 ≤ ⟪z, unitDir s⟫_ℝ := by
  have hl := (neg_lt_neg (fig.hH_root.2.1.trans_le one_le_pi_div_two)).trans_le hs.1
  have hg' : g < 0 := hg.2.trans_lt (by norm_num [g0_center])
  have hr := hg'.trans pi_div_two_pos
  have ht := strictMonoOn_tan.monotoneOn ⟨hl, hsg.trans_lt hr⟩ ⟨hl.trans_le hsg, hr⟩ hsg
  have hc := (anchor_angle_signs fig hs).1
  have hc' := (anchor_angle_signs fig hg).1
  have h : 0 ≤ ⟪z, unitDir s⟫_ℝ / cos s := by
    refine (div_nonneg hp hc'.le).trans ?_
    rw [inner_unitDir_div_cos z hc', inner_unitDir_div_cos z hc]
    exact add_le_add_right (mul_le_mul_of_nonpos_left ht hy) _
  simpa only [zero_mul] using (le_div_iff₀ hc).mp h

private theorem inner_scaled_sub (v z E : ℂ) (r s : ℝ) :
    ⟪v + r * z - (v + r * E), unitDir s⟫_ℝ = r * ⟪z - E, unitDir s⟫_ℝ := by
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← Complex.real_smul, real_inner_smul_left]

namespace IsPlanarRun

variable {C a g r s : ℝ} {R : PlanarRun} {v E z : ℂ} (S : IsPlanarRun C a g R)
  (fig : LimitFigureBounds) (hI : Icc a g ⊆ J_anchor fig.H)
  (hr : 0 < r) (hA : R.A g = v + r * E)
  (hy : z.im ≤ E.im) (hp : 0 ≤ ⟪z - E, unitDir g⟫_ℝ)

include S hI hr hA hy hp

theorem incoming_projection_pos (hs : s ∈ Icc a g) (hsg : s < g) :
    0 < ⟪v + r * z - R.A s, unitDir s⟫_ℝ := by
  have hg := right_mem_Icc.mpr (hs.1.trans hs.2)
  have h := inner_unitDir_nonneg_of_le fig (hI hs) (hI hg) hs.2 (sub_nonpos.mpr hy) hp
  rw [← sub_add_sub_cancel (v + r * z) (R.A g) (R.A s), inner_add_left]
  refine add_pos_of_nonneg_of_pos ?_ ((S.site_projection fig hI hs hg (.inl rfl)).1.mpr hsg)
  rw [hA, inner_scaled_sub]
  exact mul_nonneg hr.le h

theorem incoming_power_strictAntiOn (hC : C ∈ boxI) (ht : EqOn R.t (fig.tFam C) (Icc a g)) :
    StrictAntiOn (R.power (v + r * z)) (Icc a g) := by
  have hd (s : ℝ) (hs : s ∈ Icc a g) := S.power_deriv fig hI hC ht hs (v + r * z)
  refine strictAntiOn_of_deriv_neg (convex_Icc a g)
    (fun s hs => (hd s hs).2.continuousWithinAt) ?_
  intro s hs
  have hs' := interior_subset hs
  rw [interior_Icc] at hs
  obtain ⟨hl, hder⟩ := hd s hs'
  rw [(hder.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos two_pos hl))
    (S.incoming_projection_pos fig hI hr hA hy hp hs' hs.2)

end IsPlanarRun

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) {z : ℂ}

theorem conj_S_one (z : ℂ) : conj (p.S 1 z) = conj p.d + p.κ * z := by
  rw [p.S_one, map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

theorem U_A_end : p.U.A p.g = conj p.d + p.κ * p.E := by
  rw [← p.conj_S_one, p.S_one, ← p.U_end.1, AU, starRingEnd_self_apply]

theorem M_power_strictAntiOn (hy : z.im ≤ p.E.im) (hp : 0 ≤ ⟪z - p.E, unitDir p.g⟫_ℝ) :
    StrictAntiOn (p.M.power (p.O + p.R * z)) (Icc (-fig.H) p.g) :=
  p.isRun_M.incoming_power_strictAntiOn fig p.M_subset_anchor p.R_pos p.M_end.1 hy hp
    p.hC (fun _ _ => rfl)

theorem U_power_strictAntiOn (hy : z.im ≤ p.E.im) (hp : 0 ≤ ⟪z - p.E, unitDir p.g⟫_ℝ) :
    StrictAntiOn (p.U.power (conj p.d + p.κ * z)) (Icc p.j p.g) :=
  p.isRun_U.incoming_power_strictAntiOn fig (p.U_subset_M.trans p.M_subset_anchor)
    p.κ_pos p.U_A_end hy hp p.hC (fun _ _ => rfl)

theorem nextSwitchDisk_power (z : ℂ) :
    p.nextSwitchDisk.power (toPt (p.S 1 z)) = p.κ ^ 2 * fanDisk.power (toPt z) := by
  rw [Disk.power, p.S_one, nextSwitchDisk, toPt.dist_map, dist_eq_norm,
    add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg p.κ_pos.le, Complex.norm_conj]
  simp only [Disk.power, fanDisk, dist_zero_right, toPt.norm_map, one_pow, mul_pow, mul_sub, mul_one]

def incomingEndPower (z : ℂ) : ℝ :=
  fanDisk.power (toPt z) - 2 * (p.incomingCoeff * ⟪z - p.E, unitDir p.g⟫_ℝ)

theorem M_end_power (z : ℂ) :
    p.M.power (p.O + p.R * z) p.g = p.R ^ 2 * p.incomingEndPower z := by
  have h := p.switchDisk_zero_power_sub (p.place 0 z)
  rw [switchDisk, p.power_placeDisk, p.scale_zero, p.place_zero, p.M_end.1, inner_scaled_sub] at h
  rw [incomingEndPower]
  linarith only [h]

theorem U_end_power (z : ℂ) :
    p.U.power (conj p.d + p.κ * z) p.g = p.κ ^ 2 * p.incomingEndPower z := by
  have h := p.nextSwitchDisk_power_sub (conj (p.S 1 z))
  rw [starRingEnd_self_apply, p.nextSwitchDisk_power, p.conj_S_one, p.U_A_end, inner_scaled_sub] at h
  rw [incomingEndPower]
  linarith only [h]

variable (fig : LimitFigureBounds)

theorem switch_power_le_incomingEndPower
    (hp : 0 ≤ ⟪z - (stationary fig).E, unitDir (stationary fig).g⟫_ℝ) :
    fanDisk.power (toPt z) ≤ (stationary fig).incomingEndPower z := by
  rw [incomingEndPower, le_sub_iff_add_le, add_le_iff_nonpos_right]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonpos_of_nonneg (incomingCoeff_neg fig).le hp)

theorem incomingEndPower_eq_switch_iff (z : ℂ) :
    let p := stationary fig
    p.incomingEndPower z = fanDisk.power (toPt z) ↔ ⟪z - p.E, unitDir p.g⟫_ℝ = 0 := by
  intro p
  rw [incomingEndPower, sub_eq_self, mul_eq_zero_iff_left two_ne_zero,
    mul_eq_zero_iff_left (incomingCoeff_neg fig).ne]

variable {b : ℂ × ℝ}

theorem switch_power_nonneg_periodSites (hb : b ∈ (stationary fig).periodSites) :
    0 ≤ fanDisk.power (toPt b.1) := by
  refine le_of_not_gt fun h => h.ne ?_
  rw [Disk.power_eq_zero_iff]
  exact (stationary fig).switchFan.site_mem_circle
    ((switch_contacts_periodSites_iff fig hb).mp ((fanDisk.power_nonpos_iff _).mp h.le))

theorem incomingEndPower_periodSites (hb : b ∈ (stationary fig).periodSites) :
    let p := stationary fig
    0 ≤ p.incomingEndPower b.1 ∧ (p.incomingEndPower b.1 = 0 ↔
      b = (p.E, 0) ∨ b = (p.Bf, p.switchLabel (p.g - p.q))) := by
  intro p
  have h₀ := switch_power_nonneg_periodSites fig hb
  have hle := switch_power_le_incomingEndPower fig (p.periodSites_projection hb).2
  have he := (incomingEndPower_eq_switch_iff fig b.1).trans (p.periodSites_projection_eq_iff hb)
  refine ⟨h₀.trans hle, fun h => he.mp (le_antisymm (h.le.trans h₀) hle), ?_⟩
  intro h
  rw [he.mpr h, Disk.power_eq_zero_iff]
  obtain ⟨hE, hB⟩ := p.switchFan.spoke_sites (left_mem_Icc.mpr p.switch_arc_order.1.le)
  rcases h with rfl | rfl
  · exact p.switchFan.site_mem_circle hE
  · exact p.switchFan.site_mem_circle hB

private theorem incoming_power_contacts {a g s r m : ℝ} {P : ℝ → ℝ} {contact : Prop}
    (hs : s ∈ Icc a g) (ha : StrictAntiOn P (Icc a g)) (hr : 0 < r)
    (hend : P g = r ^ 2 * m) (hm : 0 ≤ m ∧ (m = 0 ↔ contact)) :
    0 ≤ P s ∧ (P s ≤ 0 ↔ s = g ∧ contact) := by
  have hg := right_mem_Icc.mpr (hs.1.trans hs.2)
  have hmin := ha.antitoneOn hs hg hs.2
  have hg₀ : 0 ≤ P g := by rw [hend]; exact mul_nonneg (sq_nonneg _) hm.1
  refine ⟨hg₀.trans hmin, ?_⟩
  rw [← hm.2]
  constructor
  · intro h
    have he := le_antisymm (hmin.trans h) hg₀
    rw [hend, mul_eq_zero_iff_left (pow_ne_zero _ hr.ne')] at he
    exact ⟨ha.injOn hs hg (le_antisymm (h.trans hg₀) hmin), he⟩
  · rintro ⟨rfl, he⟩
    rw [hend, he, mul_zero]

variable {s : ℝ}

theorem MDisk_periodSites (hs : s ∈ Icc (-fig.H) (stationary fig).g)
    (hb : b ∈ (stationary fig).periodSites) :
    let p := stationary fig
    0 ≤ (p.MDisk hs).power (toPt (p.place 0 b.1)) ∧
    (toPt (p.place 0 b.1) ∈ (p.MDisk hs).closedDisk ↔
      s = p.g ∧ (b = (p.E, 0) ∨ b = (p.Bf, p.switchLabel (p.g - p.q)))) := by
  intro p
  obtain ⟨hy, hp⟩ := p.periodSites_projection hb
  rw [← Disk.power_nonpos_iff, MDisk, p.isRun_M.power_disk, p.place_zero]
  exact incoming_power_contacts hs (p.M_power_strictAntiOn hy hp) p.R_pos (p.M_end_power b.1)
    (incomingEndPower_periodSites fig hb)

theorem UDisk_nextPeriodSites (hs : s ∈ Icc (stationary fig).j (stationary fig).g)
    (hb : b ∈ (stationary fig).periodSites) :
    let p := stationary fig
    0 ≤ (p.UDisk hs).power (toPt (p.S 1 b.1)) ∧
    (toPt (p.S 1 b.1) ∈ (p.UDisk hs).closedDisk ↔
      s = p.g ∧ (b = (p.E, 0) ∨ b = (p.Bf, p.switchLabel (p.g - p.q)))) := by
  intro p
  obtain ⟨hy, hp⟩ := p.periodSites_projection hb
  have h := p.isRun_U.power_disk (Complex.conjLIE.trans toPt) hs (conj (p.S 1 b.1))
  rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, starRingEnd_self_apply,
    p.conj_S_one] at h
  rw [← Disk.power_nonpos_iff, UDisk, h]
  exact incoming_power_contacts hs (p.U_power_strictAntiOn hy hp) p.κ_pos (p.U_end_power b.1)
    (incomingEndPower_periodSites fig hb)

theorem MDisk_contacts_levelZero_iff (hs : s ∈ Icc (-fig.H) (stationary fig).g)
    (hb : b ∈ (stationary fig).levelSites 0) :
    let p := stationary fig
    toPt b.1 ∈ (p.MDisk hs).closedDisk ↔ s = p.g ∧
      (b = p.placeSite 0 (p.E, 0) ∨ b = p.placeSite 0 (p.Bf, p.switchLabel (p.g - p.q))) := by
  intro p
  obtain ⟨c, hc, rfl⟩ := hb
  rw [(p.placeSite_injective 0).eq_iff, (p.placeSite_injective 0).eq_iff]
  exact (MDisk_periodSites fig hs hc).2

theorem placedUDisk_contacts_nextLevel_iff (l : ℕ)
    (hs : s ∈ Icc (stationary fig).j (stationary fig).g)
    (hb : b ∈ (stationary fig).levelSites (l + 1)) :
    let p := stationary fig
    toPt b.1 ∈ (p.placedUDisk l hs).closedDisk ↔ s = p.g ∧
      (b = p.placeSite (l + 1) (p.E, 0) ∨
       b = p.placeSite (l + 1) (p.Bf, p.switchLabel (p.g - p.q))) := by
  intro p
  obtain ⟨c, hc, rfl⟩ := hb
  rw [(p.placeSite_injective (l + 1)).eq_iff, (p.placeSite_injective (l + 1)).eq_iff]
  exact (p.mem_placeDisk_closedDisk l (p.UDisk hs) (p.S 1 c.1)).trans
    (UDisk_nextPeriodSites fig hs hc).2

end RunTemplates

end

end DelaunayChains.LimitFigure
