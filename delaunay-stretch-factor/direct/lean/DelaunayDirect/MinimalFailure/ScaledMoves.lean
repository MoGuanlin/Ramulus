import DelaunayDirect.MinimalFailure.Shortest

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

variable {s r : PhysState} {w v : ℝ}

namespace Scaled

def x (p : Endpoint) : ℝ := p.1 * sin p.2.t
def y (p : Endpoint) : ℝ := p.1 * cos p.2.t
def b (p : Endpoint) : ℝ := p.1 * p.2.h
def D (p : Endpoint) : ℝ := p.1 * p.2.e

theorem norm_sq (p : Endpoint) : x p ^ 2 + y p ^ 2 = p.1 ^ 2 := by
  rw [x, y, mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]

theorem face_rotation (w : ℝ) (hh : s.h = r.h) :
    x (w, r) = x (w, s) * cos (s.t - r.t) - y (w, s) * sin (s.t - r.t) ∧
    y (w, r) = x (w, s) * sin (s.t - r.t) + y (w, s) * cos (s.t - r.t) ∧
    b (w, r) = b (w, s) := by
  have ht : s.t - (s.t - r.t) = r.t := sub_sub_cancel _ _
  have hs := sin_sub s.t (s.t - r.t)
  have hc := cos_sub s.t (s.t - r.t)
  rw [ht] at hs hc
  refine ⟨?_, ?_, congrArg (w * ·) hh.symm⟩ <;> simp only [x, y, hs, hc] <;> ring

theorem trial_ordinate (w v : ℝ) (s r : PhysState) :
    y (v, r) = y (w, s) - trialMu w v s r := by
  simp [y, trialMu]

def a (s : PhysState) : ℝ := (s.h - cos s.φ * cos s.t) / sin s.t
def z (s : PhysState) : ℝ := s.e / sin s.t

theorem height_eq (w : ℝ) (hs : 0 < sin s.t) :
    b (w, s) - y (w, s) * cos s.φ = a s * x (w, s) := by
  simp only [a, x, y, b, mul_comm w (sin s.t), ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  ring

theorem label_eq (w : ℝ) (hs : 0 < sin s.t) : D (w, s) = z s * x (w, s) := by
  change w * s.e = s.e / sin s.t * (w * sin s.t)
  rw [mul_left_comm, div_mul_cancel₀ _ hs.ne']

theorem y_eq_cot (w : ℝ) (hs : 0 < sin s.t) : y (w, s) = x (w, s) * cot s.t := by
  simp only [y, x, cot_eq_cos_div_sin, mul_assoc, mul_div_cancel₀ _ hs.ne']

end Scaled

open Scaled

structure TrialEquations (w v : ℝ) (s r : PhysState) : Prop where
  width : x (w, s) = x (v, r)
  height : b (v, r) = b (w, s) - trialMu w v s r * cos s.φ
  label : D (w, s) = D (v, r)

theorem trialEquations_iff_weighted (hφ : s.φ = r.φ) :
    TrialEquations w v s r ↔
      w * sin s.t = v * sin r.t ∧ w * s.e = v * r.e ∧
      w * (s.h - cos s.φ * cos s.t) = v * (r.h - cos r.φ * cos r.t) := by
  constructor
  · rintro ⟨hx, hb, he⟩
    refine ⟨hx, he, ?_⟩
    simp only [b, trialMu, hφ] at hb ⊢
    linear_combination -hb
  · rintro ⟨hx, he, hb⟩
    refine ⟨hx, ?_, he⟩
    simp only [b, trialMu, hφ] at hb ⊢
    linear_combination -hb

theorem trialEquations_iff_ratios (hw : 0 < w) (ps : 0 < sin s.t) (pr : 0 < sin r.t)
    (hφ : s.φ = r.φ) :
    TrialEquations w v s r ↔ v / w = sin s.t / sin r.t ∧ a s = a r ∧ z s = z r := by
  have ratio : v / w = sin s.t / sin r.t ↔ x (w, s) = x (v, r) := by
    rw [div_eq_div_iff hw.ne' pr.ne', mul_comm (sin s.t), eq_comm]
    rfl
  have pos : 0 < x (w, s) := mul_pos hw ps
  constructor
  · intro h
    refine ⟨ratio.mpr h.width, (mul_left_inj' pos.ne').mp ?_, (mul_left_inj' pos.ne').mp ?_⟩
    · rw [← height_eq w ps, h.width, ← height_eq v pr, h.height, trial_ordinate w v s r, ← hφ]
      ring
    · rw [← label_eq w ps, h.width, ← label_eq v pr, h.label]
  · rintro ⟨hm, ha, hz⟩
    have hx := ratio.mp hm
    refine ⟨hx, ?_, ?_⟩
    · have hb := height_eq w ps
      rw [ha, hx, ← height_eq v pr, trial_ordinate w v s r, ← hφ] at hb
      linear_combination -hb
    · rw [label_eq w ps, hz, hx, ← label_eq v pr]

theorem ClosedTrial.equations (h : ClosedTrial w v s r) : TrialEquations w v s r := by
  obtain ⟨_, _, _, _, _, _, hφ, _, rest⟩ := h
  exact (trialEquations_iff_weighted hφ).mpr rest

theorem ClosedTrial.ratios (h : ClosedTrial w v s r) :
    v / w = sin s.t / sin r.t ∧ a s = a r ∧ z s = z r := by
  have eqs := h.equations
  obtain ⟨hw, _, _, _, ps, pr, hφ, _⟩ := h
  exact (trialEquations_iff_ratios hw ps pr hφ).mp eqs

theorem ClosedTrial.mu_eq_cot (h : ClosedTrial w v s r) :
    trialMu w v s r = x (w, s) * (cot s.t - cot r.t) := by
  have hx := h.equations.width
  obtain ⟨_, _, _, _, ps, pr, _⟩ := h
  change y (w, s) - y (v, r) = _
  rw [y_eq_cot w ps, y_eq_cot v pr, ← hx, mul_sub]

theorem ClosedTrial.mu_pos (h : ClosedTrial w v s r) (ht : s.t < r.t) :
    0 < trialMu w v s r := by
  rw [h.mu_eq_cot]
  obtain ⟨hw, _, hs, hr, ps, pr, _⟩ := h
  have hp : 0 < s.t := hs.t₀.lt_of_ne (fun e => by simp [← e] at ps)
  have hd := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht) ((sub_lt_self _ hp).trans_le hr.tπ)
  rw [sin_sub, sub_pos, mul_comm (sin r.t)] at hd
  refine mul_pos (mul_pos hw ps) (sub_pos.mpr ?_)
  rwa [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_lt_div_iff₀ pr ps]

theorem ClosedTrial.mu_nonneg (h : ClosedTrial w v s r) : 0 ≤ trialMu w v s r := by
  have ht : s.t ≤ r.t := by
    obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := h
    exact ht
  rcases ht.eq_or_lt with e | lt
  · rw [h.mu_eq_cot, e, sub_self, mul_zero]
  · exact (h.mu_pos lt).le

theorem ClosedTrial.weighted_gain (h : ClosedTrial w v s r) (V : ℝ) :
    w * (-V * (cos s.t - (sin s.t / sin r.t) * cos r.t) * sin s.φ) =
      -V * trialMu w v s r * sin s.φ := by
  have hv : w * (sin s.t / sin r.t) = v := by
    rw [← h.ratios.1, mul_div_cancel₀ _ h.1.ne']
  unfold trialMu
  linear_combination V * cos r.t * sin s.φ * hv

structure ScaledTrial (w v : ℝ) (s r : PhysState) : Prop extends TrialEquations w v s r where
  src_nonneg : 0 ≤ w
  dst_nonneg : 0 ≤ v
  left : ClosedState s
  right : ClosedState r
  orient : s.φ = r.φ
  order : s.t ≤ r.t
  mu_nonneg : 0 ≤ trialMu w v s r

theorem ClosedTrial.scaled (h : ClosedTrial w v s r) : ScaledTrial w v s r := by
  have eqs := h.equations
  have hm := h.mu_nonneg
  obtain ⟨hw, hv, hs, hr, _, _, hφ, ht, _⟩ := h
  exact ⟨eqs, hw.le, hv.le, hs, hr, hφ, ht, hm⟩

theorem ScaledTrial.closed (h : ScaledTrial w v s r) (hx : 0 < x (w, s)) :
    ClosedTrial w v s r := by
  have hx' := hx.trans_eq h.width
  have ps : 0 < sin s.t := pos_of_mul_pos_right hx h.src_nonneg
  have pr : 0 < sin r.t := pos_of_mul_pos_right hx' h.dst_nonneg
  exact ⟨pos_of_mul_pos_left hx ps.le, pos_of_mul_pos_left hx' pr.le, h.left, h.right,
    ps, pr, h.orient, h.order, (trialEquations_iff_weighted h.orient).mp h.toTrialEquations⟩

theorem ScaledTrial.closed_iff (h : ScaledTrial w v s r) :
    ClosedTrial w v s r ↔ x (w, s) ≠ 0 := by
  constructor
  · rintro ⟨hw, _, _, _, ps, _⟩
    exact (mul_pos hw ps).ne'
  · intro hx
    have hs : 0 ≤ sin s.t := (abs_nonneg _).trans h.left.label
    exact h.closed ((mul_nonneg h.src_nonneg hs).lt_of_ne hx.symm)

theorem ScaledTrial.weight_le (h : ScaledTrial w v s r) : v ≤ w + trialMu w v s r := by
  have hy : 0 ≤ w + y (w, s) := by
    change 0 ≤ w + w * cos s.t
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos s.t) h.src_nonneg]
  have hs : x (w, s) ^ 2 + y (w, s) ^ 2 = w ^ 2 := norm_sq _
  have hr : x (v, r) ^ 2 + y (v, r) ^ 2 = v ^ 2 := norm_sq _
  rw [← h.width, trial_ordinate w v s r] at hr
  apply (sq_le_sq₀ h.dst_nonneg (add_nonneg h.src_nonneg h.mu_nonneg)).mp
  nlinarith only [hs, hr, mul_nonneg hy h.mu_nonneg]

def ScaledMove : MoveStep → Prop
  | .face w s r => 0 ≤ w ∧ ClosedState s ∧ ClosedState r ∧ s.h = r.h ∧ |r.φ - s.φ| ≤ s.t - r.t
  | .trial w v s r => ScaledTrial w v s r

def jump : MoveStep → ℝ
  | .face .. => 0
  | .trial w v s r => trialMu w v s r

variable {m : MoveStep}

theorem ClosedMove.scaled (h : ClosedMove m) : ScaledMove m := by
  cases m with
  | face => exact ⟨h.1.le, h.2⟩
  | trial => exact ClosedTrial.scaled h

theorem ScaledMove.jump_nonneg (h : ScaledMove m) : 0 ≤ jump m := by
  cases m with
  | face => exact le_rfl
  | trial => exact ScaledTrial.mu_nonneg h

theorem ScaledMove.weight_le (h : ScaledMove m) : m.dstWeight ≤ m.srcWeight + jump m := by
  cases m with
  | face => simp [MoveStep.dstWeight, MoveStep.srcWeight, jump]
  | trial => exact ScaledTrial.weight_le h

theorem trialXContrib_eq (m : MoveStep) : m.trialXContrib = jump m * sin m.src.φ := by
  cases m <;> simp [MoveStep.trialXContrib, MoveStep.src, jump]

theorem ScaledMove.balance (h : ScaledMove m) :
    b (dst m) = b (src m) - jump m * cos m.src.φ := by
  cases m with
  | face w s r =>
    obtain ⟨_, _, _, hh, _⟩ := h
    rw [jump, zero_mul, sub_zero]
    exact (face_rotation w hh).2.2
  | trial w v s r =>
    change ScaledTrial w v s r at h
    exact h.height

end
end DelaunayDirect.MinimalFailure
