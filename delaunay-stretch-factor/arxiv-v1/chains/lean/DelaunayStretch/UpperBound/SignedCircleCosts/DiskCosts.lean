module

public import DelaunayStretch.UpperBound.SignedCircleCosts.LocalSwitches
public import DelaunayStretch.UpperBound.SignedCircleCosts.WingGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Side

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {j : Fin (n + 2)}
  {O : Disk} {a φ b ψ e f : ℝ} {R : ODERootData}

theorem GateAt.reversed_width_eq (h : GateAt A j O a φ) :
    halfWidth (reversed O) (π - a) = A.h j := by
  rw [← h.width_eq, halfWidth, sin_pi_sub]
  rfl

theorem SaturatedGates.entrance_sign (hs : SaturatedGates A i) (g : DiskGates A i a φ b ψ)
    (ha : 0 < a) : |levelSign A i.castSucc| = 1 :=
  hs.abs_sign (.inl rfl) (g.entrance.width_pos_iff.mpr ⟨ha, g.lt.trans_le g.exit.gate.angle.2⟩)

theorem SaturatedGates.exit_sign (hs : SaturatedGates A i) (g : DiskGates A i a φ b ψ)
    (hb : b < π) : |levelSign A i.succ| = 1 :=
  hs.abs_sign (.inr rfl) (g.exit.width_pos_iff.mpr ⟨g.entrance.gate.angle.1.trans_lt g.lt, hb⟩)

namespace DiskGates

variable (g : DiskGates A i a φ b ψ)
include g

theorem reverse_turn_bound : |φ - ψ| ≤ π - a - (π - b) := by
  rw [abs_sub_comm, sub_sub_sub_cancel_left]
  exact g.turn_bound

theorem entrance_sign (hs : A.IsSigned) (ha : 0 < a) : |levelSign A i.castSucc| = 1 :=
  (SaturatedGates.of_isSigned hs i).entrance_sign g ha

theorem exit_sign (hs : A.IsSigned) (hb : b < π) : |levelSign A i.succ| = 1 :=
  (SaturatedGates.of_isSigned hs i).exit_sign g hb

end DiskGates

section
variable (C : UpperNumericCertificate R) (he : 0 < a → |e| = 1) (hf : b < π → |f| = 1)
  (hab : a < b) (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
  (hturn : ψ - φ = e * sin a - f * sin b) (hd : |ψ - φ| ≤ b - a)
include C he hf hab ha hb hφ hψ hturn hd

private theorem wing_cost
    (hshape : a < π / 2 → |ψ - φ| = b - a ∧ halfWidth O b ≤ 2 * halfWidth O a / 3) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ f ∧
    (b = π → circleExcess R O a φ b ψ < gatePrice R O a φ e) := by
  rcases hb.angle.2.lt_or_eq with hbπ | rfl
  · have h : 0 < a ∧ (π / 2 ≤ a ∨ |ψ - φ| = b - a ∧ sin b / sin a ≤ 2 / 3) := by
      rcases le_or_gt (π / 2) a with hna | hac
      · exact ⟨pi_div_two_pos.trans_le hna, .inl hna⟩
      obtain ⟨ht, hw⟩ := hshape hac
      have hs : sin b ≤ 2 / 3 * sin a :=
        (mul_le_mul_iff_right₀ O.radius_pos).mp (hw.trans_eq (by unfold halfWidth; ring))
      have hsb := sin_pos_of_pos_of_lt_pi (ha.angle.1.trans_lt hab) hbπ
      have hsa : 0 < sin a := by linarith only [hs, hsb]
      exact ⟨ha.angle.1.lt_of_ne fun hz => hsa.ne' (by rw [← hz, sin_zero]),
        .inr ⟨ht, (div_le_iff₀ hsa).mpr hs⟩⟩
    exact ⟨outward_cost C (he h.1) hf h.1 hab ha hb hφ hψ hturn hd h.2,
      fun hz => (hbπ.ne hz).elim⟩
  · have hna : π / 2 ≤ a := le_of_not_gt fun hac =>
      (turn_lt_of_terminal ha hb hab hd).ne (hshape hac).1
    have ht := same_sign_terminal_cost C (he (pi_div_two_pos.trans_le hna)) hna hab
      ha hb hφ hψ (by simpa using hturn)
    rw [gatePrice_pi, sub_zero]
    exact ⟨ht.le, fun _ => ht⟩

private theorem two_prices_of_width_le (hw : halfWidth O b ≤ halfWidth O a) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f ≤ 0 ∧
    (circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f = 0 →
      0 < halfWidth O a ∧ halfWidth O b = halfWidth O a ∧ f = -e) := by
  rcases ha.angle.1.eq_or_lt with rfl | ha₀
  · have hbπ : b = π := by
      refine hb.angle.2.eq_of_not_lt fun h => ?_
      have hp := mul_pos O.radius_pos (sin_pos_of_pos_of_lt_pi hab h)
      exact hp.not_ge (by simpa [halfWidth] using hw)
    subst b
    have h := diameter_split_cost C (e := 1) (by simp) pi_div_two_pos (half_lt_self pi_pos)
      ha hb hφ hψ (by simpa using hturn)
    simp only [gatePrice_zero, gatePrice_pi] at h ⊢
    have ht := h.trans (div_neg_of_neg_of_pos (neg_lt_zero.mpr O.radius_pos) (by norm_num))
    exact ⟨ht.le, fun hz => (ht.ne hz).elim⟩
  have hang : a ∈ Set.Ioo 0 π := ⟨ha₀, hab.trans_le hb.angle.2⟩
  have hw₀ : 0 < halfWidth O a := mul_pos O.radius_pos (sin_pos_of_mem_Ioo hang)
  rcases lt_or_ge a (π / 2) with hac | hna
  · obtain ⟨hl, heq⟩ := center_cost_with_equality C (he ha₀) hf ha₀ hac hab ha hb hφ hψ hturn hd hw
    refine ⟨hl, fun hz => ⟨hw₀, ?_, (heq hz).2⟩⟩
    rw [(heq hz).1, halfWidth, sin_pi_sub]
    rfl
  · have hl := nonacute_cost C (fun _ => he ha₀) hf hna ha hb hφ hψ hturn hd
    have hp := gatePrice_opposite_sum C ha hang (he ha₀)
    have ht : circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f < 0 :=
      by linarith only [hl, hp, hw₀]
    exact ⟨ht.le, fun hz => (ht.ne hz).elim⟩

end

namespace SaturatedGates

variable (hs : SaturatedGates A i) (C : UpperNumericCertificate R)
  (hend : A.d (Fin.last (n + 1)) = 0)
include hs C hend

theorem right_wing_cost (hw : RightWingDisk A i) :
    diskExcess R A i ≤ levelPrice R A i.castSucc (levelSign A i.castSucc) -
      levelPrice R A i.succ (levelSign A i.succ) ∧
    (i = Fin.last n → diskExcess R A i < levelPrice R A i.castSucc (levelSign A i.castSucc)) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  have h := wing_cost C (hs.entrance_sign g) (hs.exit_sign g) g.lt
    g.entrance.gate g.exit.gate g.entrance.forward.le g.exit.forward.le (g.turn hend) g.turn_bound
    (by rw [g.tied_iff, g.entrance.width_eq, g.exit.width_eq]; exact hw g.entrance)
  rw [g.excess_eq, g.entrance.price_eq, g.exit.price_eq] at h
  refine ⟨h.1, fun hi => h.2 ?_⟩
  subst i
  exact (g.exit.unique (GateAt.sink A)).1

theorem left_wing_cost (hw : LeftWingDisk A i) :
    diskExcess R A i ≤ levelPrice R A i.succ (-levelSign A i.succ) -
      levelPrice R A i.castSucc (-levelSign A i.castSucc) ∧
    (i = 0 → diskExcess R A i < levelPrice R A i.succ (-levelSign A i.succ)) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  have h := wing_cost C (fun h => hs.exit_sign g (sub_pos.mp h))
    (fun h => hs.entrance_sign g ((sub_lt_self_iff π).mp h)) (sub_lt_sub_left g.lt π)
    g.exit.gate.reverse g.entrance.gate.reverse g.exit.forward.le g.entrance.forward.le
    (g.reverse_turn hend) g.reverse_turn_bound (by
      rw [abs_sub_comm, sub_sub_sub_cancel_left, g.tied_iff, g.exit.reversed_width_eq,
        g.entrance.reversed_width_eq]
      exact hw g.exit)
  rw [g.reversed_excess_eq, g.exit.reversed_price_eq, g.entrance.reversed_price_eq] at h
  refine ⟨h.1, fun hi => h.2 ?_⟩
  subst i
  rw [(g.entrance.unique (GateAt.source A)).1, sub_zero]

end SaturatedGates

variable (C : UpperNumericCertificate R) (hs : A.IsSigned)
include C hs

theorem disk_center_cost_with_equality (i : Fin (n + 1)) :
    diskExcess R A i + levelPrice R A i.castSucc (-levelSign A i.castSucc) +
      levelPrice R A i.succ (levelSign A i.succ) ≤ 0 ∧
    (diskExcess R A i + levelPrice R A i.castSucc (-levelSign A i.castSucc) +
      levelPrice R A i.succ (levelSign A i.succ) = 0 →
      0 < A.h i.castSucc ∧ A.h i.succ = A.h i.castSucc ∧
      levelSign A i.succ = -levelSign A i.castSucc) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  rcases le_total (A.h i.succ) (A.h i.castSucc) with hw | hw
  · have h := two_prices_of_width_le C (g.entrance_sign hs) (g.exit_sign hs) g.lt
      g.entrance.gate g.exit.gate g.entrance.forward.le g.exit.forward.le (g.turn hs.1) g.turn_bound
      (by rwa [g.entrance.width_eq, g.exit.width_eq])
    rwa [g.excess_eq, g.entrance.price_eq, g.exit.price_eq,
      g.entrance.width_eq, g.exit.width_eq] at h
  · have h := two_prices_of_width_le C (fun h => g.exit_sign hs (sub_pos.mp h))
      (fun h => g.entrance_sign hs ((sub_lt_self_iff π).mp h)) (sub_lt_sub_left g.lt π)
      g.exit.gate.reverse g.entrance.gate.reverse g.exit.forward.le g.entrance.forward.le
      (g.reverse_turn hs.1) g.reverse_turn_bound (by
        rwa [g.exit.reversed_width_eq, g.entrance.reversed_width_eq])
    rw [g.reversed_excess_eq, g.exit.reversed_price_eq, neg_neg, g.entrance.reversed_price_eq,
      g.exit.reversed_width_eq, g.entrance.reversed_width_eq, add_right_comm] at h
    refine ⟨h.1, fun hz => ?_⟩
    obtain ⟨hpos, heq, hsign⟩ := h.2 hz
    exact ⟨hpos.trans_eq heq.symm, heq.symm, by rw [hsign, neg_neg]⟩

theorem disk_center_cost (i : Fin (n + 1)) :
    diskExcess R A i + levelPrice R A i.castSucc (-levelSign A i.castSucc) +
      levelPrice R A i.succ (levelSign A i.succ) ≤ 0 :=
  (disk_center_cost_with_equality C hs i).1

theorem disk_center_cost_lt_of_terminal (hi : i = 0 ∨ i = Fin.last n) :
    diskExcess R A i + levelPrice R A i.castSucc (-levelSign A i.castSucc) +
      levelPrice R A i.succ (levelSign A i.succ) < 0 := by
  obtain ⟨hl, heq⟩ := disk_center_cost_with_equality C hs i
  refine hl.lt_of_ne fun hz => ?_
  obtain ⟨hpos, hw, _⟩ := heq hz
  rcases hi with rfl | rfl
  · simp [DiskChain.h] at hpos
  · rw [← hw] at hpos
    simp [DiskChain.h] at hpos

end DelaunayStretch.SignedCircleCosts
