import DelaunayChains.LimitFigure.PlacedDisks
import DelaunayChains.LimitFigure.InitialDiskBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

theorem power_sub_of_common_contact {D₁ D₂ : Disk} {v : Pt}
    (h₁ : v ∈ D₁.circle) (h₂ : v ∈ D₂.circle) (z : Pt) :
    D₁.power z - D₂.power z = 2 * ⟪z - v, D₂.center - D₁.center⟫_ℝ := by
  have h := D₁.power_sub v D₂
  rw [(D₁.power_eq_zero_iff v).mpr h₁, (D₂.power_eq_zero_iff v).mpr h₂] at h
  rw [real_inner_comm, inner_sub_right, D₁.power_sub]
  linarith only [h]

theorem switch_center_coeff_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    cos θ - sin θ * ell t / t = sin (arcsin t - θ) / t := by
  rw [sin_sub, sin_arcsin (neg_one_lt_zero.trans ht.1).le ht.2.le, cos_arcsin, ell]
  field_simp [ht.1.ne']

namespace IsPlanarRun

variable {C a g s x k : ℝ} {R : PlanarRun} (S : IsPlanarRun C a g R)

include S

variable (φ : ℂ ≃ₗᵢ[ℝ] ℂ)

theorem fan_power_sub (hs : s ∈ Icc a g) (hA : toPt (φ (R.A s)) ∈ fanDisk.circle)
    (ho : φ (R.center s) = k • φ (unitDir s)) (z : ℂ) :
    fanDisk.power (toPt (φ z)) - R.power z s = 2 * (k * ⟪z - R.A s, unitDir s⟫_ℝ) := by
  have hc := (S.contacts (φ.trans toPt) hs).1
  rw [← S.power_disk (φ.trans toPt) hs, LinearIsometryEquiv.trans_apply,
    power_sub_of_common_contact hA hc]
  change 2 * ⟪toPt (φ z) - toPt (φ (R.A s)), toPt (φ (R.center s)) - 0⟫_ℝ = _
  rw [sub_zero, ← map_sub, toPt.inner_map_map, ho, real_inner_smul_right,
    ← map_sub, φ.inner_map_map]

variable (fig : LimitFigureBounds) (hI : Icc a g ⊆ J_anchor fig.H)
  (hC : C ∈ boxI) (ht : EqOn R.t (fig.tFam C) (Icc a g))
  (ha : a ∈ Icc a g) (hk : 0 < k) (ho : φ (R.center a) = k • φ (unitDir a))

include hI hC ht ha hk ho

theorem fan_power_pos (hA : toPt (φ (R.A a)) ∈ fanDisk.circle)
    (hx : x ∈ Icc a g) (hax : a < x) ⦃z : ℂ⦄ (hz : z = R.A x ∨ z = R.Y x) :
    0 < fanDisk.power (toPt (φ z)) := by
  refine (S.power_pos fig hI hC ht ha hx hax.ne hz).trans (sub_pos.mp ?_)
  rw [S.fan_power_sub φ ha hA ho]
  exact mul_pos two_pos (mul_pos hk ((S.site_projection fig hI ha hx hz).1.mpr hax))

theorem fan_contacts_iff
    (hA : toPt (φ (R.A a)) ∈ fanDisk.circle) (hY : toPt (φ (R.Y a)) ∈ fanDisk.circle)
    {b : ℂ × ℝ} (hb : b ∈ R.sites φ a g) :
    toPt b.1 ∈ fanDisk.closedDisk ↔
      b = (φ (R.A a), R.FA a) ∨ b = (φ (R.Y a), R.FY a) := by
  have start {x : ℝ} {z : ℂ} (hx : x ∈ Icc a g) (hz : z = R.A x ∨ z = R.Y x)
      (hd : toPt (φ z) ∈ fanDisk.closedDisk) : x = a := by
    rw [← Disk.power_nonpos_iff] at hd
    exact hx.1.eq_or_lt.elim Eq.symm fun hax =>
      (hd.not_gt (S.fan_power_pos φ fig hI hC ht ha hk ho hA hx hax hz)).elim
  constructor
  · intro hd
    rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [start hx (.inl rfl) hd]
      exact .inl rfl
    · rw [start hx (.inr rfl) hd]
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact Metric.sphere_subset_closedBall hA
    · exact Metric.sphere_subset_closedBall hY

end IsPlanarRun

namespace UnitFan

variable (F : UnitFan) {s : Set (ℂ × ℝ)}

theorem site_mem_circle {b : ℂ × ℝ} (hb : b ∈ F.sites) : toPt b.1 ∈ fanDisk.circle := by
  rcases hb with rfl | ⟨x, _, rfl⟩
  · exact (F.contacts F.hi).1
  · exact (F.contacts x).2

theorem contacts_union_iff
    (hj : ∀ ⦃b : ℂ × ℝ⦄, b ∈ s → (toPt b.1 ∈ fanDisk.closedDisk ↔
      b = (F.arc F.hi, F.label F.hi) ∨ b = (F.apex, 0)))
    {b : ℂ × ℝ} (hb : b ∈ F.sites ∪ s) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b ∈ F.sites := by
  refine ⟨fun hd => ?_, fun hf => Metric.sphere_subset_closedBall (F.site_mem_circle hf)⟩
  rcases hb with hf | hs
  · exact hf
  obtain ⟨ha, hz⟩ := F.spoke_sites (right_mem_Icc.mpr F.span.le)
  rcases (hj hs).mp hd with rfl | rfl
  · exact hz
  · exact ha

theorem injOn_fst_union (hs : InjOn Prod.fst s)
    (hc : ∀ ⦃b : ℂ × ℝ⦄, b ∈ F.sites ∪ s →
      (toPt b.1 ∈ fanDisk.closedDisk ↔ b ∈ F.sites)) :
    InjOn Prod.fst (F.sites ∪ s) := by
  have join {b c : ℂ × ℝ} (hb : b ∈ F.sites) (hc' : c ∈ s) (he : b.1 = c.1) : b = c := by
    apply F.injOn_fst hb _ he
    rw [← hc (.inr hc'), ← he]
    exact Metric.sphere_subset_closedBall (F.site_mem_circle hb)
  rintro b (hb | hb) c (hc' | hc') he
  exacts [F.injOn_fst hb hc' he, join hb hc' he, (join hc' hb he.symm).symm, hs hb hc' he]

end UnitFan

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_start_spoke_native :
    IsLabeledChord fanDisk (p.AU p.j, p.U.FA p.j) (p.YU p.j, p.U.FY p.j) := by
  rw [p.U_initial.2.1, p.U_initial.2.2, p.U_long_initial.1, p.U_long_initial.2,
    ← p.switchLabel_end]
  exact (p.switchFan.spoke_chord (right_mem_Icc.mpr p.switch_arc_order.1.le)).symm

theorem place_injective (l : ℕ) : Function.Injective (p.place l) := by
  intro z w he
  have h := p.dist_place l z w
  rw [he, dist_self, eq_comm, mul_eq_zero, or_iff_right (p.scale_pos l).ne', dist_eq_zero] at h
  exact h

theorem injOn_fst_placeSite (l : ℕ) {s : Set (ℂ × ℝ)} (hs : InjOn Prod.fst s) :
    InjOn Prod.fst (p.placeSite l '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
  exact congrArg (p.placeSite l) (hs ha hb (p.place_injective l he))

variable (fig : LimitFigureBounds)

theorem M_center_initial_pos :
    ∃ k : ℝ, 0 < k ∧ (stationary fig).M.center (-fig.H) = k • unitDir (-fig.H) :=
  ⟨_, (stationary fig).M_initial_coeff_pos, (stationary fig).M_center_initial⟩

theorem U_center_initial_pos :
    let p := stationary fig
    ∃ k : ℝ, 0 < k ∧ p.oU p.j = k • unitDir p.u := by
  intro p
  have ht := p.isRun_U.control_mem (left_mem_Icc.mpr p.order.2.le)
  refine ⟨_, ?_, p.U_center_initial⟩
  rw [switch_center_coeff_eq ht]
  have hw := p.w_lt_arcsin_t_j
  exact div_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw)
    ((sub_lt_self _ p.switchAngle.1).trans
      ((arcsin_le_pi_div_two _).trans_lt (half_lt_self pi_pos)))) ht.1

variable ⦃b : ℂ × ℝ⦄

theorem central_contacts_MSites_iff (hb : b ∈ (stationary fig).MSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b = (P fig.H, 2 * fig.H) ∨ b = (Qf, 0) := by
  let p := stationary fig
  obtain ⟨k, hk, ho⟩ := M_center_initial_pos fig
  rw [← p.M_initial.2.1, ← p.M_initial.2.2, ← p.M_long_initial.1, ← p.M_long_initial.2]
  exact p.isRun_M.fan_contacts_iff (LinearIsometryEquiv.refl ℝ ℂ) fig p.M_subset_anchor
    p.hC (fun _ _ => rfl) (left_mem_Icc.mpr (p.order.1.trans p.order.2).le) hk ho
    p.M_start_spoke.left_mem p.M_start_spoke.right_mem hb

theorem switch_contacts_USites_iff (hb : b ∈ (stationary fig).USites) :
    let p := stationary fig
    toPt b.1 ∈ fanDisk.closedDisk ↔ b = (p.Df, p.switchLabel (p.u - p.w)) ∨ b = (p.E, 0) := by
  intro p
  obtain ⟨k, hk, ho⟩ := U_center_initial_pos fig
  have ho' : Complex.conjLIE (p.U.center p.j) = k • Complex.conjLIE (unitDir p.j) := by
    rw [Complex.conjLIE_apply (unitDir p.j), conj_unitDir, p.neg_j]
    exact ho
  rw [← p.U_initial.2.1, p.switchLabel_end, ← p.U_initial.2.2,
    ← p.U_long_initial.1, ← p.U_long_initial.2]
  exact p.isRun_U.fan_contacts_iff Complex.conjLIE fig (p.U_subset_M.trans p.M_subset_anchor)
    p.hC (fun _ _ => rfl) (left_mem_Icc.mpr p.order.2.le) hk ho'
    p.U_start_spoke_native.left_mem p.U_start_spoke_native.right_mem hb

theorem central_contacts_union_iff
    (hb : b ∈ (centralFan fig).sites ∪ (stationary fig).MSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b ∈ (centralFan fig).sites :=
  (centralFan fig).contacts_union_iff (central_contacts_MSites_iff fig) hb

theorem switch_contacts_periodSites_iff (hb : b ∈ (stationary fig).periodSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b ∈ (stationary fig).switchFan.sites :=
  (stationary fig).switchFan.contacts_union_iff (switch_contacts_USites_iff fig) hb

theorem injOn_fst_central_union_MSites :
    InjOn Prod.fst ((centralFan fig).sites ∪ (stationary fig).MSites) :=
  (centralFan fig).injOn_fst_union (stationary fig).injOn_fst_MSites
    (central_contacts_union_iff fig)

theorem injOn_fst_periodSites : InjOn Prod.fst (stationary fig).periodSites :=
  (stationary fig).switchFan.injOn_fst_union (stationary fig).injOn_fst_USites
    (switch_contacts_periodSites_iff fig)

theorem switchDisk_contacts_levelSites_iff (l : ℕ) (hb : b ∈ (stationary fig).levelSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.switchDisk l).closedDisk ↔ b ∈ p.placeSite l '' p.switchFan.sites := by
  intro p
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := hb
    exact mem_image_of_mem _ ((switch_contacts_periodSites_iff fig ha).mp
      ((p.mem_placeDisk_closedDisk l fanDisk a.1).mp hd))
  · rintro ⟨a, ha, rfl⟩
    exact (p.mem_placeDisk_closedDisk l fanDisk a.1).mpr
      (Metric.sphere_subset_closedBall (p.switchFan.site_mem_circle ha))

theorem injOn_fst_levelSites (l : ℕ) : InjOn Prod.fst ((stationary fig).levelSites l) :=
  (stationary fig).injOn_fst_placeSite l (injOn_fst_periodSites fig)

end RunTemplates

end

end DelaunayChains.LimitFigure
