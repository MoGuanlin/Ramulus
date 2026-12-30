import DelaunayChains.LabelExtension.IncidentSwitch
import DelaunayChains.LabelExtension.PeriodMap

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set Switch

variable {N : LimitFigureBounds} {r : ℝ}

private theorem velocity_scale (i : RunSite) (s p r c : ℝ) :
    i.velocity s p (c * r) = c • i.velocity s p r := by
  cases i <;> simp only [RunSite.velocity, smul_smul, mul_assoc]

namespace PositiveRun

variable (R : PositiveRun) (O : Pt) (hr : 0 < r)

def inFrame : PositiveRun where
  a := R.a
  g := R.g
  ordered := R.ordered
  span := R.span
  t := R.t
  strip := R.strip
  disk s := ⟨r⁻¹ • ((R.disk s).center - O), r⁻¹ * (R.disk s).radius,
    mul_pos (inv_pos.mpr hr) (R.disk s).radius_pos⟩
  site i s := r⁻¹ • (R.site i s - O)
  rate s := r⁻¹ * R.rate s
  rate_pos s hs := mul_pos (inv_pos.mpr hr) (R.rate_pos s hs)
  radial i s hs := by
    rw [← smul_sub, sub_sub_sub_cancel_right, R.radial i s hs, smul_smul]
  site_deriv i s hs := by
    rw [velocity_scale]
    exact ((R.site_deriv i s hs).sub_const O).const_smul r⁻¹
  center_deriv s hs := by
    rw [← smul_smul]
    exact ((R.center_deriv s hs).sub_const O).const_smul r⁻¹
  radius_deriv s hs := by
    rw [← mul_neg, mul_assoc]
    exact (R.radius_deriv s hs).const_mul r⁻¹

theorem inFrame_power (s : ℝ) (X : Pt) :
    ((R.inFrame O hr).disk s).power (r⁻¹ • (X - O)) = (r⁻¹) ^ 2 * (R.disk s).power X := by
  simp only [inFrame, Disk.power, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_pow, mul_sub]

variable {R O}

theorem Anchored.incoming_of_join (h : R.Anchored N)
    (hA : R.site .short R.g = O + r • apex N)
    (hY : R.site .long R.g = O + r • normal (startAngle N)) :
    (R.inFrame O hr).Incoming N := by
  refine ⟨⟨h.finish, h.profile⟩, ?_, ?_⟩
  · change r⁻¹ • (R.site .short R.g - O) = _
    rw [hA, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  · change r⁻¹ • (R.site .long R.g - O) = _
    rw [hY, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

end PositiveRun

namespace UnitPeriod

section

variable (P : UnitPeriod N) {d : Pt} {κ : ℝ} (hk : 0 < κ)

theorem next_site (i : RunSite) (s : ℝ) :
    (P.U.inFrame (conjPt d) hk).site i s =
      κ⁻¹ • conjPt (conjPt (P.U.site i s) - d) := by
  rw [map_sub, conjPt_conjPt]
  rfl

theorem next_incoming
    (hA : conjPt (P.U.site .short P.U.g) = d + κ • conjPt (apex N))
    (hY : conjPt (P.U.site .long P.U.g) = d + κ • conjPt (normal (startAngle N))) :
    (P.U.inFrame (conjPt d) hk).Incoming N := by
  apply P.anchored.incoming_of_join
  · simpa only [map_add, map_smul, conjPt_conjPt] using congrArg conjPt hA
  · simpa only [map_add, map_smul, conjPt_conjPt] using congrArg conjPt hY

end

variable {τ d : Pt} {κ : ℝ} (P : UnitPeriod N)

structure Joins (τ d : Pt) (κ : ℝ) : Prop where
  fixed : τ = d + κ • conjPt τ
  short_end : conjPt (P.U.site .short P.U.g) = d + κ • conjPt (apex N)
  long_end : conjPt (P.U.site .long P.U.g) = d + κ • conjPt (normal (startAngle N))

theorem periodMap_next_site (hk : 0 < κ) (hfix : τ = d + κ • conjPt τ) (i : RunSite) (s : ℝ) :
    periodMap τ κ 1 ((P.U.inFrame (conjPt d) hk).site i s) = conjPt (P.U.site i s) := by
  rw [periodMap_one_of_fixed hfix, P.next_site, map_smul, conjPt_conjPt,
    smul_inv_smul₀ hk.ne', add_comm, sub_add_cancel]

theorem periodMap_next_sites (P : UnitPeriod N) (hk : 0 < κ) (hf : τ = d + κ • conjPt τ) :
    periodMap τ κ 1 '' (P.U.inFrame (conjPt d) hk).sites = conjPt '' P.U.sites := by
  simp only [PositiveRun.sites, image_iUnion, image_image, P.periodMap_next_site hk hf]
  rfl

end UnitPeriod
end DelaunayChains.LabelExtension
