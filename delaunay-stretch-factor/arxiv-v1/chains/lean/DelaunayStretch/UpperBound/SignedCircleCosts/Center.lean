module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Wedges
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set

variable {O : Disk} {a φ b ψ e f θ χ : ℝ}

theorem center_angle_sum (ha : 0 < a) (hac : a < π / 2) (hab : a < b)
    (hw : halfWidth O b ≤ halfWidth O a) : π ≤ a + b := by
  have hs := (mul_le_mul_iff_right₀ O.radius_pos).mp hw
  have h₀ : -(π / 2) ≤ a := by linarith only [ha, hac]
  have hmid : π / 2 < b :=
    lt_of_not_ge fun h => hs.not_gt (sin_lt_sin_of_lt_of_le_pi_div_two h₀ h hab)
  by_contra! h
  have hl := sin_lt_sin_of_lt_of_le_pi_div_two h₀ (show π - b ≤ π / 2 by linarith only [hmid])
    (by linarith only [h])
  rw [sin_pi_sub] at hl
  exact hs.not_gt hl

theorem exists_center_angles (hac : a < π / 2) (hsum : π ≤ a + b)
    (hgap : sin a + sin b ≤ b - a) :
    ∃ α ∈ Ico a (π / 2), ∃ β ∈ Ioc (π / 2) b, β - α = sin α + sin β ∧
      π ≤ α + β ∧ (α + β = π ↔ a + b = π) := by
  let A (t : ℝ) := π / 2 + t * (a - π / 2)
  let B (t : ℝ) := π / 2 + t * (b - π / 2)
  let F (t : ℝ) := B t - A t - (sin (A t) + sin (B t))
  have hc : Continuous F := by unfold F A B; fun_prop
  have h₀ : 0 ∈ Ioc (F 0) (F 1) := by
    simp only [mem_Ioc, F, A, B, zero_mul, add_zero, one_mul, add_sub_cancel,
      sub_self, sin_pi_div_two]
    constructor <;> linarith only [hgap]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioc zero_le_one hc.continuousOn h₀
  have hb : π / 2 < b := by linarith only [hac, hsum]
  have hA : A t ∈ Ico a (π / 2) := by
    unfold A
    exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hac).le],
      add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr hac))⟩
  have hB : B t ∈ Ioc (π / 2) b := by
    unfold B
    exact ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.mpr hb)),
      by linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hb).le]⟩
  have hdiff : A t + B t - π = t * (a + b - π) := by unfold A B; ring
  refine ⟨_, hA, _, hB, sub_eq_zero.mp hz, sub_nonneg.mp ?_, ?_⟩
  · rw [hdiff]
    exact mul_nonneg ht.1.le (sub_nonneg.mpr hsum)
  · rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right ht.1.ne', sub_eq_zero]

private theorem gate_between_proper (ha₀ : 0 < a) (hbπ : b < π)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hl : |χ - φ| ≤ θ - a) (hr : |ψ - χ| ≤ b - θ) :
    Gate O θ χ ∧ |χ| ≤ π / 2 := by
  rcases (sub_nonneg.mp ((abs_nonneg _).trans hl)).lt_or_eq with hat | rfl
  · rcases (sub_nonneg.mp ((abs_nonneg _).trans hr)).lt_or_eq with htb | rfl
    · obtain ⟨hg, hf⟩ := gate_between ha hb hφ hψ hat htb hl hr
        (fun h => (ha₀.ne' h).elim) (fun h => (hbπ.ne h).elim)
      exact ⟨hg, hf.le⟩
    · rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hr
      exact hr ▸ And.intro hb hψ
  · rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hl
    exact hl.symm ▸ And.intro ha hφ

variable {α ξ β η : ℝ}

structure CenterSplit (O : Disk) (a φ b ψ e α ξ β η : ℝ) : Prop where
  left : α ∈ Ico a (π / 2)
  right : β ∈ Ioc (π / 2) b
  sum : π ≤ α + β
  balanced : α + β = π ↔ a + b = π
  left_gate : Gate O α ξ
  right_gate : Gate O β η
  left_forward : |ξ| ≤ π / 2
  right_forward : |η| ≤ π / 2
  left_turn : ξ - φ = e * sin a - e * sin α
  right_turn : ψ - η = -e * sin β - -e * sin b
  wedge : Wedge α ξ β η e (-e)

theorem exists_center_split (he : |e| = 1) (ha₀ : 0 < a) (hac : a < π / 2)
    (hsum : π ≤ a + b) (hbπ : b < π) (ha : Gate O a φ) (hb : Gate O b ψ)
    (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - -e * sin b) (hd : |ψ - φ| ≤ b - a) :
    ∃ α ξ β η, CenterSplit O a φ b ψ e α ξ β η := by
  have hgap : sin a + sin b ≤ b - a := by
    rw [hturn, neg_mul, sub_neg_eq_add, ← mul_add, abs_mul, he, one_mul] at hd
    exact (le_abs_self _).trans hd
  obtain ⟨α, hα, β, hβ, hz, hπ, heq⟩ := exists_center_angles hac hsum hgap
  let ξ := φ + (e * sin a - e * sin α)
  let η := ξ + e * (β - α)
  have hl : ξ - φ = e * sin a - e * sin α := add_sub_cancel_left _ _
  have hw : Wedge α ξ β η e (-e) := Wedge.of_switch (ha₀.trans_le hα.1)
    (hα.2.trans hβ.1) (hβ.2.trans_lt hbπ) he hz (add_sub_cancel_left _ _)
  have hr : ψ - η = -e * sin β - -e * sin b := by linarith only [hturn, hl, hw.turn]
  have hL := same_sign_turn_le he hα.1 hl
  have hR := same_sign_turn_le hw.sign_out hβ.2 hr
  obtain ⟨h₁, hξ⟩ := gate_between_proper ha₀ hbπ ha hb hφ hψ hL
    (by linarith only [abs_sub_le ψ η ξ, hw.tied, hR])
  obtain ⟨h₂, hη⟩ := gate_between_proper ha₀ hbπ ha hb hφ hψ
    (by linarith only [abs_sub_le η ξ φ, hw.tied, hL]) hR
  exact ⟨α, ξ, β, η, hα, hβ, hπ, heq, h₁, h₂, hξ, hη, hl, hr, hw⟩

variable {R : ODERootData} (C : UpperNumericCertificate R)
include C

theorem gatePrice_opposite_sum (ha : Gate O a φ) (hang : a ∈ Ioo 0 π) (he : |e| = 1) :
    gatePrice R O a φ e + gatePrice R O a φ (-e) < -halfWidth O a / 2000 := by
  have hw : 0 < halfWidth O a := mul_pos O.radius_pos (sin_pos_of_pos_of_lt_pi hang.1 hang.2)
  rw [gatePrice, gatePrice, neg_mul, ← mul_add]
  exact (mul_lt_mul_of_pos_left (C.opposite_sum (ha.signed_param_mem he)) hw).trans_eq (by ring)

theorem reverse_same_sign_cost (he : |e| = 1) (hab : a ≤ b) (hb₂ : b ≤ π / 2)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - e * sin b) :
    circleExcess R O a φ b ψ ≤ gatePrice R O b ψ (-e) - gatePrice R O a φ (-e) := by
  have ht : φ - ψ = e * sin (π - b) - e * sin (π - a) := by
    rw [sin_pi_sub, sin_pi_sub]
    linarith only [hturn]
  have h := same_sign_cost C he (by linarith only [hb₂]) (sub_le_sub_left hab π)
    hb.reverse ha.reverse hψ hφ ht
  rwa [circleExcess_reversed, gatePrice_reversed, gatePrice_reversed] at h

theorem diameter_split_cost (he : |e| = 1) (hac : a < π / 2) (hob : π / 2 < b)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - e * sin b) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ e <
      -O.radius / 2000 := by
  let χ := φ + (e * sin a - e * sin (π / 2))
  have hl : χ - φ = e * sin a - e * sin (π / 2) := add_sub_cancel_left _ _
  have hr : ψ - χ = e * sin (π / 2) - e * sin b := by linarith only [hturn, hl]
  have h₁ := same_sign_turn_lt he hac hl
  have h₂ := same_sign_turn_lt he hob hr
  obtain ⟨hg, hχ⟩ := gate_between ha hb hφ hψ hac hob h₁.le h₂.le (fun _ => h₁) (fun _ => h₂)
  have hL := reverse_same_sign_cost C he hac.le le_rfl ha hg hφ hχ.le hl
  have hR := same_sign_cost C he le_rfl hob.le hg hb hχ.le hψ hr
  have hd := gatePrice_opposite_sum C hg ⟨pi_div_two_pos, half_lt_self pi_pos⟩ he
  rw [halfWidth, sin_pi_div_two, mul_one] at hd
  rw [← circleExcess_add R O a φ (π / 2) χ b ψ]
  linarith only [hL, hR, hd]

theorem wedge_center_bound (h : Wedge a φ b ψ e f) (ha : Gate O a φ) (hb : Gate O b ψ)
    (hac : a < π / 2) (hsum : π ≤ a + b) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f ≤ 0 ∧
    (circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f = 0 →
      a + b = π) := by
  rcases le_total (sin b / sin a) (2 / 3) with hy | hy
  · have hc := wedge_outward_cost C h ha hb hy
    have hp := gatePrice_opposite_sum C ha ⟨h.start_pos, h.lt.trans h.end_lt⟩ h.sign_in
    have ht : circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f < 0 :=
      by linarith only [hc, hp, h.width_pos O]
    exact ⟨ht.le, fun hz => (ht.ne hz).elim⟩
  · have hlo : -(π / 2) ≤ π - b := by linarith only [h.end_lt, pi_pos]
    have hi : π - b ≤ a := by linarith only [hsum]
    have hy' : sin b / sin a ∈ Icc (2 / 3 : ℝ) 1 := by
      refine ⟨hy, (div_le_one h.sin_in_pos).mpr ?_⟩
      rw [← sin_pi_sub b]
      exact sin_le_sin_of_le_of_le_pi_div_two hlo hac.le hi
    refine ⟨wedge_central_cost C h ha hb hy', fun hz => ?_⟩
    have he := ((wedge_central_cost_eq_iff C h ha hb hy').mp hz).2.2
    have hs := (div_eq_one_iff_eq h.sin_in_pos.ne').mp he
    have heq := injOn_sin ⟨hlo, hi.trans hac.le⟩ ⟨hlo.trans hi, hac.le⟩ ((sin_pi_sub b).trans hs)
    linarith only [heq]

theorem CenterSplit.cost (h : CenterSplit O a φ b ψ e α ξ β η)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ (-e) ≤ 0 ∧
    (circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ (-e) = 0 →
      a + b = π) := by
  have hL := reverse_same_sign_cost C h.wedge.sign_in h.left.1 h.left.2.le ha h.left_gate
    hφ h.left_forward h.left_turn
  have hR := same_sign_cost C h.wedge.sign_out h.right.1.le h.right.2 h.right_gate hb
    h.right_forward hψ h.right_turn
  obtain ⟨hw, heq⟩ := wedge_center_bound C h.wedge h.left_gate h.right_gate h.left.2 h.sum
  have hle : circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ (-e) ≤
      circleExcess R O α ξ β η + gatePrice R O α ξ (-e) + gatePrice R O β η (-e) := by
    rw [← circleExcess_add R O a φ α ξ b ψ, ← circleExcess_add R O α ξ β η b ψ]
    linarith only [hL, hR]
  exact ⟨hle.trans hw, fun hz => h.balanced.mp (heq (hw.antisymm (hz.ge.trans hle)))⟩

variable (he : |e| = 1) (hf : b < π → |f| = 1) (ha₀ : 0 < a) (hac : a < π / 2)
  (hab : a < b) (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
  (hturn : ψ - φ = e * sin a - f * sin b) (hd : |ψ - φ| ≤ b - a)
include he hf ha₀ hac hab ha hb hφ hψ hturn hd

theorem center_cost_with_equality (hw : halfWidth O b ≤ halfWidth O a) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f ≤ 0 ∧
    (circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f = 0 →
      b = π - a ∧ f = -e) := by
  have hsum := center_angle_sum ha₀ hac hab hw
  by_cases hp : b = π ∨ f = e
  · obtain ⟨hs, hg⟩ : f * sin b = e * sin b ∧ gatePrice R O b ψ f = gatePrice R O b ψ e := by
      rcases hp with rfl | rfl <;> simp
    rw [hs] at hturn
    rw [hg]
    have hl := diameter_split_cost C he hac (by linarith only [hsum, hac]) ha hb hφ hψ hturn
    have ht := hl.trans (div_neg_of_neg_of_pos (neg_lt_zero.mpr O.radius_pos) (by norm_num))
    exact ⟨ht.le, fun hz => (ht.ne hz).elim⟩
  · have hbπ := hb.angle.2.lt_of_ne fun h => hp (.inl h)
    have hs := (abs_eq_abs.mp ((hf hbπ).trans he.symm)).resolve_left fun h => hp (.inr h)
    subst f
    obtain ⟨α, ξ, β, η, h⟩ := exists_center_split he ha₀ hac hsum hbπ ha hb hφ hψ hturn hd
    obtain ⟨hle, heq⟩ := h.cost C ha hb hφ hψ
    exact ⟨hle, fun hz => ⟨by linarith only [heq hz], rfl⟩⟩

end DelaunayStretch.SignedCircleCosts
