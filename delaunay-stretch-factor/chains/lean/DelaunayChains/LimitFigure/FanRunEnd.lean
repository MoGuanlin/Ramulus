import DelaunayChains.LimitFigure.FanRunStart

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace IsPlanarRun

variable {C a g k x : ℝ} {R : PlanarRun} (S : IsPlanarRun C a g R)
  (hg : g ∈ Icc a g) {v : ℂ}

include S hg

variable (φ : ℂ ≃ₗᵢ[ℝ] ℂ) {D : Disk} (hv : D.center = toPt (φ v))
  (ho : R.center g - v = k • unitDir g) (hA : toPt (φ (R.A g)) ∈ D.circle)

include hv ho hA

theorem end_power_sub (z : ℂ) :
    D.power (toPt (φ z)) - R.power z g = 2 * (k * ⟪z - R.A g, unitDir g⟫_ℝ) := by
  have hc := (S.contacts (φ.trans toPt) hg).1
  rw [← S.power_disk (φ.trans toPt) hg, LinearIsometryEquiv.trans_apply,
    power_sub_of_common_contact hA hc]
  change 2 * ⟪toPt (φ z) - toPt (φ (R.A g)), toPt (φ (R.center g)) - D.center⟫_ℝ = _
  rw [hv, ← map_sub toPt, ← map_sub toPt, toPt.inner_map_map, ← map_sub, ← map_sub,
    φ.inner_map_map, ho, real_inner_smul_right]

variable (fig : LimitFigureBounds) (hI : Icc a g ⊆ J_anchor fig.H)
  (hC : C ∈ boxI) (ht : EqOn R.t (fig.tFam C) (Icc a g)) (hk : k < 0)

include hI hC ht hk

theorem end_power_pos (hx : x ∈ Icc a g) (hxg : x < g)
    ⦃z : ℂ⦄ (hz : z = R.A x ∨ z = R.Y x) : 0 < D.power (toPt (φ z)) := by
  refine (S.power_pos fig hI hC ht hg hx hxg.ne' hz).trans (sub_pos.mp ?_)
  rw [S.end_power_sub hg φ hv ho hA]
  exact mul_pos two_pos (mul_pos_of_neg_of_neg hk ((S.site_projection fig hI hg hx hz).2.mpr hxg))

theorem end_contacts_iff (hY : toPt (φ (R.Y g)) ∈ D.circle)
    {b : ℂ × ℝ} (hb : b ∈ R.sites φ a g) :
    toPt b.1 ∈ D.closedDisk ↔ b = (φ (R.A g), R.FA g) ∨ b = (φ (R.Y g), R.FY g) := by
  have finish {x : ℝ} {z : ℂ} (hx : x ∈ Icc a g) (hz : z = R.A x ∨ z = R.Y x)
      (hd : toPt (φ z) ∈ D.closedDisk) : x = g := by
    rw [← Disk.power_nonpos_iff] at hd
    exact hx.2.eq_or_lt.elim id fun hxg =>
      (hd.not_gt (S.end_power_pos hg φ hv ho hA fig hI hC ht hk hx hxg hz)).elim
  constructor
  · intro hd
    rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [finish hx (.inl rfl) hd]
      exact .inl rfl
    · rw [finish hx (.inr rfl) hd]
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact Metric.sphere_subset_closedBall hA
    · exact Metric.sphere_subset_closedBall hY

end IsPlanarRun

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

def nextSwitchDisk : Disk := ⟨toPt p.d, p.κ, p.κ_pos⟩

theorem placeDisk_nextSwitchDisk (l : ℕ) :
    p.placeDisk l p.nextSwitchDisk = p.switchDisk (l + 1) := by
  have h : p.place (l + 1) 0 = p.place l p.d := by
    change p.place l (p.d + p.κ * conj 0) = _
    rw [map_zero, mul_zero, add_zero]
  simp only [switchDisk, placeDisk, nextSwitchDisk, fanDisk, mapPt,
    LinearIsometryEquiv.symm_apply_apply, map_zero, h, p.scale_succ, mul_one]

theorem U_end_contacts :
    toPt (p.AU p.g) ∈ p.nextSwitchDisk.circle ∧ toPt (p.YU p.g) ∈ p.nextSwitchDisk.circle := by
  rw [← p.mem_placeDisk_circle 0 _ (p.AU p.g), ← p.mem_placeDisk_circle 0 _ (p.YU p.g),
    p.placeDisk_nextSwitchDisk]
  exact ⟨(p.U_end_spoke 0).left_mem, (p.U_end_spoke 0).right_mem⟩

theorem switchDisk_zero_center : (p.switchDisk 0).center = toPt p.O := by
  rw [p.switchDisk_center, p.place_zero, mul_zero, add_zero]

theorem nextSwitchDisk_center :
    p.nextSwitchDisk.center = toPt (Complex.conjLIE (conj p.d)) := by
  rw [Complex.conjLIE_apply, starRingEnd_self_apply]
  rfl

theorem switchDisk_zero_power_sub (z : ℂ) :
    (p.switchDisk 0).power (toPt z) - p.M.power z p.g =
      2 * (p.R * p.incomingCoeff * ⟪z - p.M.A p.g, unitDir p.g⟫_ℝ) :=
  p.isRun_M.end_power_sub (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)
    (LinearIsometryEquiv.refl ℝ ℂ) p.switchDisk_zero_center p.M_center_end
    p.M_end_spoke.left_mem z

theorem nextSwitchDisk_power_sub (z : ℂ) :
    p.nextSwitchDisk.power (toPt (conj z)) - p.U.power z p.g =
      2 * (p.κ * p.incomingCoeff * ⟪z - p.U.A p.g, unitDir p.g⟫_ℝ) :=
  p.isRun_U.end_power_sub (right_mem_Icc.mpr p.order.2.le) Complex.conjLIE
    p.nextSwitchDisk_center p.U_center_end p.U_end_contacts.1 z

theorem placeSite_injective (l : ℕ) : Function.Injective (p.placeSite l) := by
  intro a b he
  have h := p.dist_placeSite l a b
  rw [he, dist_self, eq_comm, mul_eq_zero, or_iff_right (p.scale_pos l).ne', dist_eq_zero] at h
  exact h

def incomingSites : ℕ → Set (ℂ × ℝ)
  | 0 => p.MSites
  | l + 1 => p.placeSite l '' p.USites

theorem injOn_fst_incomingSites (l : ℕ) : InjOn Prod.fst (p.incomingSites l) := by
  cases l with
  | zero => exact p.injOn_fst_MSites
  | succ l => exact p.injOn_fst_placeSite l p.injOn_fst_USites

variable (fig : LimitFigureBounds)

theorem incomingCoeff_neg : (stationary fig).incomingCoeff < 0 := by
  let p := stationary fig
  have ht : fig.tFam p.C p.g ∈ Ioo (0 : ℝ) 1 :=
    p.isRun_U.control_mem (right_mem_Icc.mpr p.order.2.le)
  have hq := p.arcsin_t_g_lt_q
  change p.incomingCoeff < 0
  rw [incomingCoeff, switch_center_coeff_eq ht]
  exact div_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hq)
    (by linarith only [p.q_mem.2, arcsin_pos.mpr ht.1])) ht.1

variable ⦃b : ℂ × ℝ⦄

theorem switchDisk_zero_contacts_MSites_iff (hb : b ∈ (stationary fig).MSites) :
    let p := stationary fig
    toPt b.1 ∈ (p.switchDisk 0).closedDisk ↔
      b = p.placeSite 0 (p.E, 0) ∨ b = p.placeSite 0 (p.Bf, p.switchLabel (p.g - p.q)) := by
  intro p
  rw [← p.M_join.1, ← p.M_join.2]
  exact p.isRun_M.end_contacts_iff (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)
    (LinearIsometryEquiv.refl ℝ ℂ) p.switchDisk_zero_center p.M_center_end
    p.M_end_spoke.left_mem fig p.M_subset_anchor p.hC (fun _ _ => rfl)
    (mul_neg_of_pos_of_neg p.R_pos (incomingCoeff_neg fig)) p.M_end_spoke.right_mem hb

theorem nextSwitchDisk_contacts_USites_iff (hb : b ∈ (stationary fig).USites) :
    let p := stationary fig
    toPt b.1 ∈ p.nextSwitchDisk.closedDisk ↔
      b = (p.AU p.g, p.U.FA p.g) ∨ b = (p.YU p.g, p.U.FY p.g) := by
  intro p
  exact p.isRun_U.end_contacts_iff (right_mem_Icc.mpr p.order.2.le) Complex.conjLIE
    p.nextSwitchDisk_center p.U_center_end p.U_end_contacts.1 fig
    (p.U_subset_M.trans p.M_subset_anchor) p.hC (fun _ _ => rfl)
    (mul_neg_of_pos_of_neg p.κ_pos (incomingCoeff_neg fig)) p.U_end_contacts.2 hb

theorem switchDisk_contacts_incomingSites_iff (l : ℕ)
    (hb : b ∈ (stationary fig).incomingSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.switchDisk l).closedDisk ↔
      b = p.placeSite l (p.E, 0) ∨ b = p.placeSite l (p.Bf, p.switchLabel (p.g - p.q)) := by
  intro p
  cases l with
  | zero => exact switchDisk_zero_contacts_MSites_iff fig hb
  | succ l =>
    change b ∈ p.placeSite l '' p.USites at hb
    obtain ⟨a, ha, rfl⟩ := hb
    rw [← p.placeDisk_nextSwitchDisk, ← (p.U_join l).1, ← (p.U_join l).2,
      (p.placeSite_injective l).eq_iff, (p.placeSite_injective l).eq_iff]
    exact (p.mem_placeDisk_closedDisk l p.nextSwitchDisk a.1).trans
      (nextSwitchDisk_contacts_USites_iff fig ha)

theorem switchDisk_contacts_incident_iff (l : ℕ)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).levelSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.switchDisk l).closedDisk ↔ b ∈ p.placeSite l '' p.switchFan.sites := by
  intro p
  rcases hb with hin | hl
  · constructor
    · intro hd
      obtain ⟨hE, hB⟩ := p.switchFan.spoke_sites (left_mem_Icc.mpr p.switch_arc_order.1.le)
      rcases (switchDisk_contacts_incomingSites_iff fig l hin).mp hd with rfl | rfl
      · exact mem_image_of_mem _ hE
      · exact mem_image_of_mem _ hB
    · rintro ⟨a, ha, rfl⟩
      exact (p.mem_placeDisk_closedDisk l fanDisk a.1).mpr
        (Metric.sphere_subset_closedBall (p.switchFan.site_mem_circle ha))
  · exact switchDisk_contacts_levelSites_iff fig l hl

theorem injOn_fst_incoming_union_switch (l : ℕ) :
    let p := stationary fig
    InjOn Prod.fst (p.incomingSites l ∪ p.placeSite l '' p.switchFan.sites) := by
  intro p
  have hf := p.injOn_fst_placeSite l p.switchFan.injOn_fst
  have hr := p.injOn_fst_incomingSites l
  have join {a b : ℂ × ℝ} (ha : a ∈ p.incomingSites l)
      (hb : b ∈ p.placeSite l '' p.switchFan.sites) (he : a.1 = b.1) : a = b := by
    have hl : b ∈ p.levelSites l := image_mono (s := p.switchFan.sites) subset_union_left hb
    refine hf ((switchDisk_contacts_incident_iff fig l (.inl ha)).mp ?_) hb he
    rw [he]
    exact (switchDisk_contacts_levelSites_iff fig l hl).mpr hb
  rintro a (ha | ha) b (hb | hb) he
  exacts [hr ha hb he, join ha hb he, (join hb ha he.symm).symm, hf ha hb he]

end RunTemplates

end

end DelaunayChains.LimitFigure
