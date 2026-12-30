import DelaunayChains.LimitFigure.RunBounds
import DelaunayChains.LimitFigure.RunDisk
import DelaunayChains.LimitFigure.NormalProjection

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

namespace PlanarRun

variable (R : PlanarRun) (x s : ℝ)

theorem inner_velA :
    ⟪R.velA x, unitDir s⟫_ℝ = R.v x * sin (arcsin (R.t x) + (x - s)) := by
  rw [velA, inner_neg_I_mul_unitDir, alpha, add_comm x, add_sub_assoc]

theorem inner_velY :
    ⟪R.velY x, unitDir s⟫_ℝ = R.vPlus x * sin (arcsin (R.t x) + (s - x)) := by
  rw [velY, inner_I_mul_unitDir, beta, sub_sub_eq_add_sub, add_comm s, add_sub_assoc]

theorem inner_Y_eq : ⟪R.Y s, unitDir s⟫_ℝ = ⟪R.A s, unitDir s⟫_ℝ := by
  rw [Y, inner_sub_left, inner_unitDir (2 * Complex.I * R.h s * unitDir s),
    mul_assoc, ← unitDir_add, add_neg_cancel]
  simp

theorem inner_sub_center (z : ℂ) :
    ⟪z - R.center s, unitDir s⟫_ℝ =
      ⟪z - R.A s, unitDir s⟫_ℝ + R.radius s * ell (R.t s) := by
  rw [center, sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left,
    ← Complex.real_smul, real_inner_smul_left, inner_unitDir_unitDir, alpha,
    add_sub_cancel_left, cos_arcsin]
  rfl

def power (z : ℂ) (s : ℝ) : ℝ := ‖z - R.center s‖ ^ 2 - R.radius s ^ 2

def sites (φ : ℂ ≃ₗᵢ[ℝ] ℂ) (a g : ℝ) : Set (ℂ × ℝ) :=
  (fun x => (φ (R.A x), R.FA x)) '' Icc a g ∪
  (fun x => (φ (R.Y x), R.FY x)) '' Icc a g

end PlanarRun

variable {C a g x s : ℝ} {R : PlanarRun} {z : ℂ}

private theorem sin_projection_pos (fig : LimitFigureBounds)
    (hx : x ∈ J_anchor fig.H) (hs : s ∈ J_anchor fig.H)
    {u : ℝ} (hu : u ∈ Icc (56 / 100 : ℝ) (88 / 100)) :
    0 < sin (arcsin u + (x - s)) := by
  apply sin_arcsin_add_pos ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact abs_le.mpr ⟨by linarith [hu.1, run_span_le fig hx hs],
    by linarith [hu.1, run_span_le fig hs hx]⟩

namespace IsPlanarRun

variable (S : IsPlanarRun C a g R) (fig : LimitFigureBounds)
  (hI : Icc a g ⊆ J_anchor fig.H)

include S

theorem power_disk (frame : ℂ ≃ₗᵢ[ℝ] Pt) (hs : s ∈ Icc a g) (z : ℂ) :
    (S.disk frame hs).power (frame z) = R.power z s := by
  rw [Disk.power, disk, frame.dist_map, dist_eq_norm, PlanarRun.power]

theorem power_zero (hx : x ∈ Icc a g) (hz : z = R.A x ∨ z = R.Y x) : R.power z x = 0 := by
  rw [← S.power_disk toPt hx, Disk.power_eq_zero_iff]
  rcases hz with rfl | rfl
  · exact (S.contacts toPt hx).1
  · exact (S.contacts toPt hx).2

include hI

theorem strictMonoOn_projections (hs : s ∈ Icc a g) :
    StrictMonoOn (fun x => ⟪R.A x, unitDir s⟫_ℝ) (Icc a g) ∧
    StrictMonoOn (fun x => ⟪R.Y x, unitDir s⟫_ℝ) (Icc a g) := by
  constructor
  · refine strictMonoOn_projection S.short ?_
    intro x hx
    rw [R.inner_velA]
    exact mul_pos (S.speeds hx).1
      (sin_projection_pos fig (hI hx) (hI hs) (S.scalar.control x hx).1)
  · refine strictMonoOn_projection (fun _ hx => S.long hx) ?_
    intro x hx
    rw [R.inner_velY]
    exact mul_pos (S.speeds hx).2.2.1
      (sin_projection_pos fig (hI hs) (hI hx) (S.scalar.control x hx).1)

theorem site_projection (hs : s ∈ Icc a g) (hx : x ∈ Icc a g)
    (hz : z = R.A x ∨ z = R.Y x) :
    (0 < ⟪z - R.A s, unitDir s⟫_ℝ ↔ s < x) ∧
    (⟪z - R.A s, unitDir s⟫_ℝ < 0 ↔ x < s) := by
  obtain ⟨hA, hY⟩ := S.strictMonoOn_projections fig hI hs
  rw [inner_sub_left, sub_pos, sub_neg]
  rcases hz with rfl | rfl
  · exact ⟨hA.lt_iff_lt hs hx, hA.lt_iff_lt hx hs⟩
  · rw [← R.inner_Y_eq]
    exact ⟨hY.lt_iff_lt hs hx, hY.lt_iff_lt hx hs⟩

variable (hC : C ∈ boxI) (ht : EqOn R.t (fig.tFam C) (Icc a g))

include hC ht

theorem power_deriv (hs : s ∈ Icc a g) (z : ℂ) :
    let l := R.centerSpeed s (odeRHS C s (R.t s))
    0 < l ∧ HasDerivWithinAt (R.power z)
      (-(2 * l) * ⟪z - R.A s, unitDir s⟫_ℝ) (Icc a g) s := by
  obtain ⟨hl, hr, ho, _⟩ := S.matched_motion fig hC hI ht hs
  refine ⟨hl, (((ho.const_sub z).norm_sq).sub (hr.fun_pow 2)).congr_deriv ?_⟩
  rw [inner_neg_right, ← Complex.real_smul, real_inner_smul_right, R.inner_sub_center]
  norm_num
  ring

theorem power_monotonicity (hx : x ∈ Icc a g) (hz : z = R.A x ∨ z = R.Y x) :
    StrictAntiOn (R.power z) (Icc a x) ∧ StrictMonoOn (R.power z) (Icc x g) := by
  have hc : ContinuousOn (R.power z) (Icc a g) :=
    fun _ hu => (S.power_deriv fig hI hC ht hu z).2.continuousWithinAt
  constructor
  · have hsub : Icc a x ⊆ Icc a g := Icc_subset_Icc le_rfl hx.2
    refine strictAntiOn_of_deriv_neg (convex_Icc a x) (hc.mono hsub) ?_
    intro u hu
    have hu' := hsub (interior_subset hu)
    rw [interior_Icc] at hu
    obtain ⟨hl, hd⟩ := S.power_deriv fig hI hC ht hu' z
    rw [(hd.hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le hx.2))).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos two_pos hl))
      ((S.site_projection fig hI hu' hx hz).1.mpr hu.2)
  · have hsub : Icc x g ⊆ Icc a g := Icc_subset_Icc hx.1 le_rfl
    refine strictMonoOn_of_deriv_pos (convex_Icc x g) (hc.mono hsub) ?_
    intro u hu
    have hu' := hsub (interior_subset hu)
    rw [interior_Icc] at hu
    obtain ⟨hl, hd⟩ := S.power_deriv fig hI hC ht hu' z
    rw [(hd.hasDerivAt (Icc_mem_nhds (hx.1.trans_lt hu.1) hu.2)).deriv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos two_pos hl))
      ((S.site_projection fig hI hu' hx hz).2.mpr hu.1)

theorem power_pos (hs : s ∈ Icc a g) (hx : x ∈ Icc a g)
    (hne : s ≠ x) (hz : z = R.A x ∨ z = R.Y x) : 0 < R.power z s := by
  obtain ⟨hdec, hinc⟩ := S.power_monotonicity fig hI hC ht hx hz
  rw [← S.power_zero hx hz]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hdec ⟨hs.1, h.le⟩ (right_mem_Icc.mpr hx.1) h
  · exact hinc (left_mem_Icc.mpr hx.2) ⟨h.le, hs.2⟩ h

theorem time_eq_of_power_nonpos (hs : s ∈ Icc a g) (hx : x ∈ Icc a g)
    (hz : z = R.A x ∨ z = R.Y x) (hp : R.power z s ≤ 0) : s = x :=
  by_contra fun hne => hp.not_gt (S.power_pos fig hI hC ht hs hx hne hz)

theorem curves_separated :
    InjOn R.A (Icc a g) ∧ InjOn R.Y (Icc a g) ∧
    Disjoint (R.A '' Icc a g) (R.Y '' Icc a g) := by
  have same {s x : ℝ} {z : ℂ} (hs : s ∈ Icc a g) (hx : x ∈ Icc a g)
      (hsz : z = R.A s ∨ z = R.Y s) (hxz : z = R.A x ∨ z = R.Y x) : s = x :=
    S.time_eq_of_power_nonpos fig hI hC ht hs hx hxz (S.power_zero hs hsz).le
  refine ⟨fun _ hs _ hx h => same hs hx (.inl rfl) (.inl h),
    fun _ hs _ hx h => same hs hx (.inr rfl) (.inr h), disjoint_image_image ?_⟩
  intro s hs x hx he
  obtain rfl := same hs hx (.inl rfl) (.inr he)
  have hd : 0 < dist (R.A s) (R.Y s) := by
    rw [(S.chord_label hs).1]
    exact mul_pos two_pos (S.positive s hs)
  exact (dist_pos.mp hd) he

theorem injOn_fst_sites (φ : ℂ ≃ₗᵢ[ℝ] ℂ) : InjOn Prod.fst (R.sites φ a g) := by
  obtain ⟨hA, hY, hd⟩ := S.curves_separated fig hI hC ht
  have sep {s x : ℝ} (hs : s ∈ Icc a g) (hx : x ∈ Icc a g) : φ (R.A s) ≠ φ (R.Y x) :=
    fun h => disjoint_left.mp hd ⟨s, hs, φ.injective h⟩ ⟨x, hx, rfl⟩
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) h
  · rw [hA hs hx (φ.injective h)]
  · exact (sep hs hx h).elim
  · exact (sep hx hs h.symm).elim
  · rw [hY hs hx (φ.injective h)]

theorem disk_contacts_iff (φ : ℂ ≃ₗᵢ[ℝ] ℂ) (hs : s ∈ Icc a g)
    {b : ℂ × ℝ} (hb : b ∈ R.sites φ a g) :
    toPt b.1 ∈ (S.disk (φ.trans toPt) hs).closedDisk ↔
      b = (φ (R.A s), R.FA s) ∨ b = (φ (R.Y s), R.FY s) := by
  have same {x : ℝ} {z : ℂ} (hx : x ∈ Icc a g) (hz : z = R.A x ∨ z = R.Y x)
      (hd : (φ.trans toPt) z ∈ (S.disk (φ.trans toPt) hs).closedDisk) : s = x := by
    rw [← Disk.power_nonpos_iff, S.power_disk] at hd
    exact S.time_eq_of_power_nonpos fig hI hC ht hs hx hz hd
  constructor
  · intro hd
    rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [same hx (.inl rfl) hd]
      exact .inl rfl
    · rw [same hx (.inr rfl) hd]
      exact .inr rfl
  · obtain ⟨hA, hY⟩ := S.contacts (φ.trans toPt) hs
    rintro (rfl | rfl)
    · exact Metric.sphere_subset_closedBall hA
    · exact Metric.sphere_subset_closedBall hY

end IsPlanarRun

end

end DelaunayChains.LimitFigure
