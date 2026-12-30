import DelaunayDirect.SaturatedTrials.TrialSuffixSymmetry
import DelaunayDirect.SaturatedTrials.TrialTightUpper

namespace DelaunayDirect.SaturatedTrials.Pattern

open Real

noncomputable section

variable {m : ℕ} {P : Pattern m}

theorem Strict.reverse_z_at (hp : P.Strict) (d : Fin (m + 2)) :
    P.reverse.z d = -P.z d.rev := by
  cases d using Fin.cases with
  | zero => simp
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast j =>
      simpa only [Fin.rev_rev, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ] using
        hp.reverse_z j.rev

theorem reflect_z_at (P : Pattern m) (d : Fin (m + 2)) :
    P.reflect.z d = -P.z d := by
  cases d using Fin.cases with
  | zero => simp
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast j => exact P.reflect_z j

def endpointTerm (P : Pattern m) (v Y : ℝ) (d : Fin (m + 2)) (x : ℝ) :=
  Q v (P.φ d) * sin x + (P.suffixP v d + P.z d * Y) * cos x

theorem Strict.reverse_endpointTerm (hp : P.Strict) {v : ℝ}
    (hzero : (∑ f, (P f).w * P.b v f) = 0) (Y : ℝ) (d : Fin (m + 2)) (x : ℝ) :
    P.reverse.endpointTerm v Y d (π - x) = P.endpointTerm v Y d.rev x := by
  rw [endpointTerm, hp.reverse_φ, hp.reverse_suffixP hzero, hp.reverse_z_at,
    Q, sin_pi_sub, sin_pi_sub, cos_pi_sub, neg_mul, ← neg_add, neg_mul_neg]
  rfl

theorem reflect_endpointTerm (P : Pattern m) (v Y : ℝ) (d : Fin (m + 2)) (x : ℝ) :
    P.reflect.endpointTerm v (-Y) d x = P.endpointTerm v Y d x := by
  rw [endpointTerm, reflect_φ, reflect_suffixP, reflect_z_at, Q, sin_pi_sub, neg_mul_neg]
  rfl

namespace FreeTrial

variable (t : P.FreeTrial)

theorem reverse_left (hp : P.Strict) : (hp.reverseFree t).left.rev = t.right := by
  rw [left, hp.reverseFree_val, Fin.rev_castSucc, Fin.rev_rev]

theorem reverse_slot (hp : P.Strict) : (hp.reverseFree t).slot.rev = t.slot := by
  rw [slot, Fin.rev_succ, t.reverse_left hp, t.right_slot]

theorem reverse_φ (hp : P.Strict) : (hp.reverseFree t).φ = π - t.φ := by
  rw [φ, hp.reverse_φ, t.reverse_slot hp]
  rfl

theorem reverse_a (hp : P.Strict) : (hp.reverseFree t).a = t.a := by
  rw [t.a_right hp, t.φ_right hp.toFeasible, a, φ, slot, φ_succ, i, B,
    Pattern.reverse, t.reverse_left hp]
  exact Symmetry.reverse_a _

theorem reflect_a : (reflectFree t).a = -t.a :=
  Symmetry.reflect_a (P t.left).dst

theorem reverse_H (hp : P.Strict) (v x : ℝ) :
    (hp.reverseFree t).H v x = t.H v (π - x) := by
  simp only [H, ν, β, t.reverse_φ hp, t.reverse_a hp, cos_pi_sub, sin_pi_sub, mul_neg, neg_mul]

theorem reflect_H (v x : ℝ) : (reflectFree t).H v x = -t.H v x := by
  simp only [H, ν, β, φ, slot, left, reflectFree_val, reflect_φ, cos_pi_sub, t.reflect_a,
    mul_neg, neg_mul, neg_add]

structure RightReversal {R : Pattern m} (u : R.FreeTrial) (v σ : ℝ) : Prop where
  strict : R.Strict
  total : (∑ f, (R f).w * R.b v f) = 0
  tight : R.Tight u.left ↔ P.Tight t.right
  turn : R.p u.left = σ * P.p t.right
  angle : u.i = π - t.j
  label : u.z = -σ * t.z
  price : u.Q v = t.Q v
  height : ∀ x, u.H v x = σ * t.H v (π - x)
  suffix : u.suffixP v = -t.suffixP v
  start : ∀ Y, R.endpointTerm v (σ * Y) u.left.castSucc (R.A u.left) =
    P.endpointTerm v Y t.right.succ (P.B t.right)

variable {v Y ρ : ℝ}

theorem right_reversal (hp : P.Strict) (hzero : (∑ f, (P f).w * P.b v f) = 0) :
    t.RightReversal (hp.reverseFree t) v 1 := by
  refine ⟨hp.reverse, ?_, ?_, ?_, t.reverse_i hp, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.sum_equiv Fin.revPerm _ _ (hp.reverse_weighted_b v)).trans hzero
  · rw [reverse_tight, t.reverse_left hp]
  · rw [reverse_p, t.reverse_left hp, one_mul]
  · rw [neg_one_mul]
    exact hp.reverse_z t.val
  · simp only [Q, SaturatedTrials.Q, t.reverse_φ hp, sin_pi_sub]
  · intro x
    rw [t.reverse_H hp, one_mul]
  · rw [suffixP, hp.reverse_suffixP hzero, t.reverse_slot hp]
    rfl
  · intro Y
    rw [one_mul, reverse_A, hp.reverse_endpointTerm hzero, Fin.rev_castSucc, t.reverse_left hp]

namespace RightReversal

variable {t} {R : Pattern m} {u : R.FreeTrial}

theorem reflect {σ : ℝ} (h : t.RightReversal u v σ) :
    t.RightReversal (reflectFree u) v (-σ) := by
  refine ⟨h.strict.reflect, ?_, (R.reflect_tight u.left).trans h.tight, ?_,
    h.angle, ?_, ?_, ?_, (u.reflect_suffixP v).trans h.suffix, ?_⟩
  · simpa only [reflect_weighted_b] using h.total
  · rw [(reflect_turns u).1, h.turn, neg_mul]
  · have hz : (reflectFree u).z = -u.z := R.reflect_z u.val
    rw [hz, h.label, ← neg_mul]
  · rw [← h.price]
    simp only [Q, SaturatedTrials.Q, φ, slot, left, reflectFree_val, reflect_φ, sin_pi_sub]
  · intro x
    rw [u.reflect_H, h.height, neg_mul]
  · intro Y
    rw [neg_mul, reflect_A, reflect_endpointTerm]
    exact h.start Y

variable (h : t.RightReversal u v t.τ)
include h

theorem turn_pos (hp : P.Strict) (ht : P.Tight t.right) : 0 < R.p u.left := by
  have he : P.p t.right = t.τ * (P.A t.right - P.B t.right) := ht.turn
  rw [h.turn, he, ← mul_assoc, t.τ_mul_τ, one_mul]
  exact sub_pos.mpr (hp.decrease _)

theorem multiplier (hρ : Y = t.H v t.j + t.τ * ρ) : t.τ * Y = u.H v u.i + ρ := by
  rw [hρ, h.height, h.angle, sub_sub_cancel, mul_add, ← mul_assoc, t.τ_mul_τ, one_mul]

theorem label_mul (Y : ℝ) : u.z * (t.τ * Y) = -(t.z * Y) := by
  rw [h.label]
  linear_combination -t.z * Y * t.τ_mul_τ

theorem Z_eq (Y : ℝ) : u.Z v (t.τ * Y) = -t.Z v Y := by
  rw [Z, h.suffix, h.label_mul, ← neg_add]
  rfl

theorem end_eq (Y : ℝ) :
    u.Q v * sin u.i + u.Z v (t.τ * Y) * cos u.i =
      t.Q v * sin t.j + t.Z v Y * cos t.j := by
  rw [h.price, h.Z_eq, h.angle, sin_pi_sub, cos_pi_sub, neg_mul_neg]

theorem Li_eq (Y : ℝ) : u.Li v (t.τ * Y) = t.Lj v Y := by
  rw [Li, h.price, h.Z_eq, h.angle, sin_pi_sub, cos_pi_sub, mul_neg, neg_mul, neg_sub_neg, Lj]

theorem height_derivative : u.H' v u.i = -t.τ * t.H' v t.j := by
  have he : t.j = π - u.i := by rw [h.angle, sub_sub_cancel]
  have hd := ((t.hasDerivAt_H v t.j).comp_of_eq u.i
    ((hasDerivAt_id' u.i).const_sub π) he).const_mul t.τ
  have hu := u.hasDerivAt_H v u.i
  rw [show u.H v = fun x => t.τ * t.H v (π - x) from funext h.height] at hu
  exact (hu.unique hd).trans (by ring)

end RightReversal

theorem orient_right (hp : P.Strict) (hzero : (∑ f, (P f).w * P.b v f) = 0) :
    ∃ R : Pattern m, ∃ u : R.FreeTrial, t.RightReversal u v t.τ := by
  have h := t.right_reversal hp hzero
  rcases (abs_eq zero_le_one).mp t.abs_τ with hτ | hτ
  · rw [hτ]
    exact ⟨_, _, h⟩
  · rw [hτ]
    exact ⟨_, _, h.reflect⟩

theorem tight_right_estimate_of_stationarity (hp : P.Strict) (ht : P.Tight t.right)
    (hv : 0 < v) (hcap : v < 8 / 5) (hzero : (∑ f, (P f).w * P.b v f) = 0)
    (hY : |Y| ≤ 1) (hρ : Y = t.H v t.j + t.τ * ρ)
    (hj : 1 + ρ = t.Q v * sin t.j + t.Z v Y * cos t.j)
    (hb : 1 + ρ = P.endpointTerm v Y t.right.succ (P.B t.right)) :
    0 < t.Lj v Y - t.τ * t.H' v t.j ∧
    t.Lj v Y - t.τ * t.H' v t.j < 2 * (t.j + t.z * Y * sin t.j) ∧
    2 * (t.j + t.z * Y * sin t.j) ≤ 2 * t.N v Y := by
  obtain ⟨R, u, h⟩ := t.orient_right hp hzero
  have hy : |t.τ * Y| ≤ 1 := by rw [abs_mul, t.abs_τ, one_mul]; exact hY
  have hn : 1 + ρ + u.H v u.i = 1 + t.τ * Y := by
    rw [h.multiplier hρ, add_assoc, add_comm ρ]
  have ha := hb.trans (h.start Y).symm
  have hi := hj.trans (h.end_eq Y).symm
  obtain ⟨hpos, hlt, _⟩ := u.tight_left_estimate_of_stationarity h.strict (h.tight.mpr ht)
    (h.turn_pos hp ht) hv hcap h.total hy hn ha hi
  rw [h.Li_eq, h.height_derivative, neg_mul, ← sub_eq_add_neg] at hpos hlt
  rw [h.angle, sub_sub_cancel, h.label_mul, neg_mul, sub_neg_eq_add, sin_pi_sub] at hlt
  exact ⟨hpos, hlt, mul_le_mul_of_nonneg_left (t.N_lower hp v Y) zero_le_two⟩

end FreeTrial

end

end DelaunayDirect.SaturatedTrials.Pattern
