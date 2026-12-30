module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Wedges
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set

variable {O : Disk} {a φ b ψ e f θ χ : ℝ}

private theorem strictMono_switchGap (a : ℝ) :
    StrictMono fun t : ℝ => t - a - sin a - sin t := by
  intro s t hst
  have h := (le_abs_self _).trans_lt (abs_sin_sub_sin_lt hst)
  linarith only [h]

theorem existsUnique_switch_angle (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hgap : sin a + sin b ≤ b - a) :
    ∃! θ, θ ∈ Ioc a b ∧ θ - a = sin a + sin θ := by
  let F : ℝ → ℝ := fun t => t - a - sin a - sin t
  have hm : StrictMono F := strictMono_switchGap a
  have hc : Continuous F := ((continuous_id.sub continuous_const).sub continuous_const).sub
    continuous_sin
  have hz (t : ℝ) : F t = 0 ↔ t - a = sin a + sin t := by
    dsimp only [F]
    rw [sub_eq_zero, sub_eq_iff_eq_add']
  have h₀ : 0 ∈ Ioc (F a) (F b) := by
    have hs := sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
    constructor <;> dsimp only [F] <;> linarith only [hs, hgap]
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Ioc hab hc.continuousOn h₀
  exact ⟨θ, ⟨hθ, (hz θ).mp heq⟩, fun t ht => hm.injective (((hz t).mpr ht.2).trans heq.symm)⟩

theorem nonacute_opening_bound (hna : π / 2 ≤ a) (hab : a < b) (hbπ : b < π) :
    b - a = arcsin (sin a) - arcsin (sin b) ∧ b - a < π / 2 * sin a - sin b := by
  have hs (t : ℝ) (hl : π / 2 ≤ t) (hu : t < π) : arcsin (sin t) = π - t := by
    rw [← sin_pi_sub t, arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans
      (sub_nonneg.mpr hu.le)) (by linarith only [hl])]
  refine ⟨by rw [hs a hna (hab.trans hbπ), hs b (hna.trans hab.le) hbπ,
    sub_sub_sub_cancel_left], ?_⟩
  have h₁ := mul_le_sin (sub_nonneg.mpr (hab.trans hbπ).le) (by linarith only [hna])
  rw [sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' pi_pos] at h₁
  have h₂ := sin_lt (sub_pos.mpr hbπ)
  rw [sin_pi_sub] at h₂
  linarith only [h₁, h₂]

theorem nonacute_switch_ratio_bound (hna : π / 2 ≤ a) (hab : a < b) (hbπ : b < π)
    (hgap : sin a + sin b ≤ b - a) : sin b / sin a < (π / 2 - 1) / 2 := by
  rw [div_lt_iff₀ (sin_pos_of_pos_of_lt_pi (pi_div_two_pos.trans_le hna) (hab.trans hbπ))]
  linarith only [hgap, (nonacute_opening_bound hna hab hbπ).2]

theorem nonacute_bound_lt_two_thirds : (π / 2 - 1) / 2 < 2 / 3 := by
  linarith only [pi_lt_d2]

theorem Wedge.nonacute_ratio_bound (h : Wedge a φ b ψ e f) (hna : π / 2 ≤ a) :
    sin b / sin a < (π / 2 - 1) / 2 :=
  nonacute_switch_ratio_bound hna h.lt h.end_lt h.angle_eq.ge

theorem Wedge.nonacute_ratio_lt (h : Wedge a φ b ψ e f) (hna : π / 2 ≤ a) :
    sin b / sin a < 2 / 3 :=
  (h.nonacute_ratio_bound hna).trans nonacute_bound_lt_two_thirds

structure SwitchSplit (O : Disk) (a φ b ψ e θ χ : ℝ) : Prop where
  wedge : Wedge a φ θ χ e (-e)
  le : θ ≤ b
  gate : Gate O θ χ
  forward : |χ| < π / 2
  turn : ψ - χ = -e * sin θ - -e * sin b

theorem exists_switch_split (he : |e| = 1) (ha₀ : 0 < a) (hbπ : b < π)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - -e * sin b) (hd : |ψ - φ| ≤ b - a) :
    ∃ θ χ, SwitchSplit O a φ b ψ e θ χ := by
  have hab := sub_nonneg.mp ((abs_nonneg _).trans hd)
  have hgap : sin a + sin b ≤ b - a := by
    rw [hturn, neg_mul, sub_neg_eq_add, ← mul_add, abs_mul, he, one_mul] at hd
    exact (le_abs_self _).trans hd
  obtain ⟨θ, ⟨hθ, hz⟩, _⟩ := existsUnique_switch_angle ha₀ hab hbπ hgap
  let χ := φ + e * (θ - a)
  have hw : Wedge a φ θ χ e (-e) :=
    Wedge.of_switch ha₀ hθ.1 (hθ.2.trans_lt hbπ) he hz (add_sub_cancel_left _ _)
  have hr : ψ - χ = -e * sin θ - -e * sin b := by linarith only [hturn, hw.turn]
  suffices hg : Gate O θ χ ∧ |χ| < π / 2 from ⟨θ, χ, hw, hθ.2, hg.1, hg.2, hr⟩
  rcases hθ.2.lt_or_eq with hlt | heq
  · have ht := same_sign_turn_lt hw.sign_out hlt hr
    exact gate_between ha hb hφ hψ hw.lt hlt hw.tied.le ht.le
      (fun h => (ha₀.ne' h).elim) (fun _ => ht)
  · rw [heq, sub_self, sub_eq_zero] at hr
    rw [heq, ← hr]
    exact ⟨hb, hψ.lt_of_ne fun h => hb.cos_pos.ne' (by rw [← cos_abs ψ, h, cos_pi_div_two])⟩

variable {R : ODERootData} (C : UpperNumericCertificate R)
include C

theorem nonacute_switch_cost (he : |e| = 1) (hna : π / 2 ≤ a) (hbπ : b < π)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - -e * sin b) (hd : |ψ - φ| ≤ b - a) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ (-e) := by
  obtain ⟨θ, χ, h⟩ := exists_switch_split he (pi_div_two_pos.trans_le hna) hbπ
    ha hb hφ hψ hturn hd
  have hl := wedge_outward_cost C h.wedge ha h.gate (h.wedge.nonacute_ratio_lt hna).le
  have hr := same_sign_cost C h.wedge.sign_out (hna.trans h.wedge.lt.le) h.le
    h.gate hb h.forward.le hψ h.turn
  rw [← circleExcess_add R O a φ θ χ b ψ]
  exact (add_le_add hl hr).trans_eq (sub_add_sub_cancel _ _ _)

theorem nonacute_cost (he : a < π → |e| = 1) (hf : b < π → |f| = 1) (hna : π / 2 ≤ a)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - f * sin b) (hd : |ψ - φ| ≤ b - a) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ f := by
  have hab := sub_nonneg.mp ((abs_nonneg _).trans hd)
  rcases hb.angle.2.lt_or_eq with hbπ | rfl
  · have he' := he (hab.trans_lt hbπ)
    rcases abs_eq_abs.mp ((hf hbπ).trans he'.symm) with rfl | rfl
    · exact same_sign_cost C he' hna hab ha hb hφ hψ hturn
    · exact nonacute_switch_cost C he' hna hbπ ha hb hφ hψ hturn hd
  · rw [gatePrice_pi, sub_zero]
    rcases hab.lt_or_eq with hlt | rfl
    · exact (same_sign_terminal_cost C (he hlt) hna hlt ha hb hφ hψ (by simpa using hturn)).le
    · rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hd
      simp [circleExcess, hd]

theorem outward_cost (he : |e| = 1) (hf : b < π → |f| = 1) (ha₀ : 0 < a) (hab : a < b)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - f * sin b) (hd : |ψ - φ| ≤ b - a)
    (hshape : π / 2 ≤ a ∨ |ψ - φ| = b - a ∧ sin b / sin a ≤ 2 / 3) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ f := by
  rcases hshape with hna | ⟨htied, hy⟩
  · exact nonacute_cost C (fun _ => he) hf hna ha hb hφ hψ hturn hd
  · have hbπ : b < π := by
      refine hb.angle.2.lt_of_ne fun heq => ?_
      subst b
      exact (turn_lt_of_terminal ha hb hab hd).ne htied
    exact wedge_outward_cost C ⟨ha₀, hab, hbπ, he, hf hbπ, hturn, htied⟩ ha hb hy

end DelaunayStretch.SignedCircleCosts
