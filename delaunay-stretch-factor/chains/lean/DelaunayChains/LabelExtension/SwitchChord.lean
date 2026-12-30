module

public import DelaunayChains.LabelExtension.RunCoordinates
public import DelaunayChains.LabelExtension.RunPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

theorem power_sub_at_contact {D D' : Disk} {V : Pt} (h : D.power V = 0)
    (h' : D'.power V = 0) (X : Pt) :
    D.power X - D'.power X = 2 * ⟪D'.center - D.center, X - V⟫_ℝ := by
  have hv := D.power_sub V D'
  rw [h, h'] at hv
  rw [D.power_sub X D', inner_sub_right]
  linarith only [hv]

def unitDisk : Disk := ⟨0, 1, zero_lt_one⟩

theorem unitDisk_power (X : Pt) : unitDisk.power X = ‖X‖ ^ 2 - 1 := by
  simp [Disk.power, unitDisk]

theorem unitDisk_power_normal (θ : ℝ) : unitDisk.power (normal θ) = 0 := by
  rw [unitDisk_power, norm_normal, one_pow, sub_self]

theorem unitDisk_power_sub {D : Disk} {V : Pt} (h : unitDisk.power V = 0)
    (h' : D.power V = 0) (X : Pt) :
    unitDisk.power X - D.power X = 2 * ⟪X - V, D.center⟫_ℝ := by
  rw [power_sub_at_contact h h', show unitDisk.center = 0 from rfl, sub_zero, real_inner_comm]

theorem conjPt_normal (θ : ℝ) : conjPt (normal θ) = normal (-θ) := by
  ext k
  fin_cases k <;> simp [conjPt, normal]

def conjDisk (D : Disk) : Disk := ⟨conjPt D.center, D.radius, D.radius_pos⟩

theorem conjDisk_power (D : Disk) (X : Pt) :
    (conjDisk D).power (conjPt X) = D.power X := by
  simp only [Disk.power, conjDisk, conjPt.dist_map]

theorem normal_add (s p : ℝ) :
    normal (s + p) = cos p • normal s + sin p • tangent s := by
  ext k
  fin_cases k <;> simp [normal, tangent, cos_add, sin_add] <;> ring

theorem normal_chord (s δ : ℝ) :
    normal (s + δ) - normal (s - δ) = (2 * sin δ) • tangent s := by
  rw [sub_eq_add_neg s δ, normal_add, normal_add, cos_neg, sin_neg,
    add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add, two_mul]

namespace Switch

def centerCoeff (δ p : ℝ) : ℝ := cos δ - sin δ * cot p

theorem centerCoeff_eq {p : ℝ} (hp : 0 < sin p) (δ : ℝ) :
    centerCoeff δ p = sin (p - δ) / sin p := by
  rw [centerCoeff, cot_eq_cos_div_sin, sin_sub, sub_div, mul_div_cancel_left₀ _ hp.ne',
    mul_comm (cos p), mul_div_assoc]

theorem centerCoeff_neg {p δ : ℝ} (hp : 0 < p) (hlt : p < δ) (hδ : δ < π) :
    centerCoeff δ p < 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hp (hlt.trans hδ)
  rw [centerCoeff_eq hs]
  exact div_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hlt) (by linarith)) hs

theorem centerCoeff_pos {p δ : ℝ} (hδ : 0 < δ) (hlt : δ < p) (hp : p < π) :
    0 < centerCoeff δ p := by
  have hs := sin_pos_of_pos_of_lt_pi (hδ.trans hlt) hp
  rw [centerCoeff_eq hs]
  exact div_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)) hs

end Switch

theorem PositiveRun.unit_chord (R : PositiveRun) {s δ : ℝ} (hs : s ∈ Icc R.a R.g)
    (hA : R.site .short s = normal (s + δ)) (hY : R.site .long s = normal (s - δ)) :
    (R.disk s).radius * R.t s = sin δ ∧
      (R.disk s).center = Switch.centerCoeff δ (arcsin (R.t s)) • normal s := by
  have ht : 0 < R.t s := lt_trans (by norm_num) (R.strip s hs).1
  have hn : tangent s ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_tangent]; exact one_ne_zero)
  have hh := R.site_sub hs
  rw [hA, hY, normal_chord, smul_left_inj hn] at hh
  have hr := mul_left_cancel₀ two_ne_zero hh.symm
  have hc : sin δ * cot (arcsin (R.t s)) = (R.disk s).radius * cos (arcsin (R.t s)) := by
    rw [cot_eq_cos_div_sin, R.sin_angle hs, ← hr, mul_assoc, mul_div_cancel₀ _ ht.ne']
  refine ⟨hr, ?_⟩
  rw [← sub_sub_cancel (R.site .short s) (R.disk s).center, R.radial .short s hs, hA,
    RunSite.angle, normal_add, normal_add, smul_add, smul_smul, smul_smul, R.sin_angle hs, hr,
    add_sub_add_right_eq_sub, ← sub_smul, Switch.centerCoeff, hc]

end DelaunayChains.LabelExtension
