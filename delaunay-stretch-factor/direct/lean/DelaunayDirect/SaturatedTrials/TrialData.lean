import DelaunayDirect.SaturatedTrials.LocalCoordinates

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open DirectModel Real

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

abbrev left := t.val.castSucc
abbrev right := t.val.succ
abbrev slot := t.left.succ

theorem right_slot : t.right.castSucc = t.slot := Fin.castSucc_succ _

def i := P.B t.left
def j := P.A t.right
def φ := P.φ t.slot
def z := P.z t.slot
def a := ((P t.left).dst.h - cos t.φ * cos t.i) / sin t.i

theorem angles (hp : P.Strict) : 0 < t.i ∧ t.i < t.j ∧ t.j < π :=
  ⟨(hp.trial_angles t.val).1.1, hp.increase t.val, (hp.trial_angles t.val).2.2⟩

theorem sines (hp : P.Strict) : 0 < sin t.i ∧ 0 < sin t.j := hp.trial_sines t.val

theorem direction (hp : P.Strict) : t.φ ∈ Set.Ioo 0 π := hp.direction_mem t.slot

theorem φ_right (hp : P.Feasible) : t.φ = (P t.right).src.φ := by
  rw [φ, ← t.right_slot, hp.φ_castSucc]

theorem abs_z_lt : |t.z| < 1 := t.property

theorem labels (hp : P.Strict) :
    (P t.left).dst.e = t.z * sin t.i ∧ (P t.right).src.e = t.z * sin t.j := by
  refine ⟨hp.dst_label t.left, ?_⟩
  rw [hp.src_label, t.right_slot]
  rfl

theorem a_right (hp : P.Strict) :
    t.a = ((P t.right).src.h - cos t.φ * cos t.j) / sin t.j := by
  have hx : (P t.left).w * sin t.i = (P t.right).w * sin t.j := (hp.trials t.val).width
  have hh : (P t.left).w * (P t.left).dst.h - (P t.right).w * (P t.right).src.h =
      ((P t.left).w * cos t.i - (P t.right).w * cos t.j) * cos t.φ :=
    (hp.trials t.val).height
  have he : (P t.left).w * ((P t.left).dst.h - cos t.φ * cos t.i) =
      (P t.right).w * ((P t.right).src.h - cos t.φ * cos t.j) := by
    linear_combination hh
  rw [a, ← mul_div_mul_left _ _ (hp.weight_pos t.left).ne', he, hx,
    mul_div_mul_left _ _ (hp.weight_pos t.right).ne']

theorem abs_a_lt (hp : P.Strict) : |t.a| < sin t.φ := by
  have hh : cos (t.φ + t.i) < (P t.left).dst.h ∧
      (P t.left).dst.h < cos (t.φ - t.i) := (hp.interior t.val).1.2.2.2.2.2
  rw [cos_add, cos_sub] at hh
  have hs := (t.sines hp).1
  rw [a, abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_lt]
  constructor <;> linarith only [hh.1, hh.2]

def leftWeight := (P t.left).w
def weight (f : Fin (m + 1)) := (P f).w / t.leftWeight
def coeff (d : Fin (m + 2)) := P.coeff d / t.leftWeight
def r := t.weight t.right
def μ := t.coeff t.slot

theorem leftWeight_pos (hp : P.Strict) : 0 < t.leftWeight := hp.weight_pos t.left

theorem weight_pos (hp : P.Strict) (f : Fin (m + 1)) : 0 < t.weight f :=
  div_pos (hp.weight_pos f) (t.leftWeight_pos hp)

theorem weight_left (hp : P.Strict) : t.weight t.left = 1 :=
  div_self (t.leftWeight_pos hp).ne'

theorem coeff_pos (hp : P.Strict) (d : Fin (m + 2)) : 0 < t.coeff d :=
  div_pos (hp.coeff_pos d) (t.leftWeight_pos hp)

theorem coeff_trial (u : Fin m) :
    t.coeff u.castSucc.succ =
      t.weight u.castSucc * cos (P.B u.castSucc) - t.weight u.succ * cos (P.A u.succ) := by
  rw [coeff, P.coeff_trial, FaceData.μ, trialMu, sub_div, mul_div_right_comm,
    mul_div_right_comm (P u.succ).w]
  rfl

theorem r_pos (hp : P.Strict) : 0 < t.r := t.weight_pos hp t.right

theorem r_eq (hp : P.Strict) : t.r = sin t.i / sin t.j := hp.weight_ratio t.val

theorem r_mul_sin (hp : P.Strict) : t.r * sin t.j = sin t.i := by
  rw [t.r_eq hp, div_mul_cancel₀ _ (t.sines hp).2.ne']

theorem μ_pos (hp : P.Strict) : 0 < t.μ := t.coeff_pos hp t.slot

theorem μ_eq (hp : P.Strict) : t.μ = cos t.i - t.r * cos t.j := by
  rw [μ, slot, left, t.coeff_trial, t.weight_left hp, one_mul]
  rfl

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
