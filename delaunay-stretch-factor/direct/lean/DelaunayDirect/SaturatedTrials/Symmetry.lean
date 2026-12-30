import DelaunayDirect.SaturatedTrials.ClosedPattern

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real

noncomputable section

namespace Symmetry

def reverseState (s : PhysState) : PhysState := ⟨π - s.φ, π - s.t, -s.e, s.h⟩

def reflectState (s : PhysState) : PhysState := ⟨π - s.φ, s.t, -s.e, -s.h⟩

variable (s : PhysState)

@[simp] theorem reverse_reverse : reverseState (reverseState s) = s := by
  simp [reverseState]

@[simp] theorem reflect_reflect : reflectState (reflectState s) = s := by
  simp [reflectState]

@[simp] theorem reverse_sin_φ : sin (reverseState s).φ = sin s.φ := sin_pi_sub _
@[simp] theorem reflect_sin_φ : sin (reflectState s).φ = sin s.φ := sin_pi_sub _

@[simp] theorem reverse_sin_t : sin (reverseState s).t = sin s.t := sin_pi_sub _
@[simp] theorem reflect_sin_t : sin (reflectState s).t = sin s.t := rfl

@[simp] theorem reverse_entry : (reverseState s).IsEntry ↔ s.IsExit := by
  simp only [PhysState.IsEntry, PhysState.IsExit, reverseState, sub_pos, sub_lt_self_iff,
    sub_eq_self, neg_eq_zero, cos_pi_sub, neg_neg, and_left_comm]

@[simp] theorem reverse_exit : (reverseState s).IsExit ↔ s.IsEntry := by
  simpa only [reverse_reverse] using (reverse_entry (reverseState s)).symm

@[simp] theorem reflect_entry : (reflectState s).IsEntry ↔ s.IsEntry := by
  simp only [PhysState.IsEntry, reflectState, sub_pos, sub_lt_self_iff, neg_eq_zero,
    cos_pi_sub, neg_inj, and_left_comm]

@[simp] theorem reflect_exit : (reflectState s).IsExit ↔ s.IsExit := by
  simp only [PhysState.IsExit, reflectState, sub_pos, sub_lt_self_iff, neg_eq_zero,
    cos_pi_sub, neg_inj, and_left_comm]

private theorem reverse_lower :
    cos ((reverseState s).φ + (reverseState s).t) = cos (s.φ + s.t) := by
  simp only [reverseState, cos_add, cos_pi_sub, sin_pi_sub, neg_mul_neg]

private theorem reverse_upper :
    cos ((reverseState s).φ - (reverseState s).t) = cos (s.φ - s.t) := by
  rw [reverseState, sub_sub_sub_cancel_left, ← neg_sub, cos_neg]

private theorem reflect_lower :
    cos ((reflectState s).φ + (reflectState s).t) = -cos (s.φ - s.t) := by
  rw [reflectState, show π - s.φ + s.t = π - (s.φ - s.t) by ring, cos_pi_sub]

private theorem reflect_upper :
    cos ((reflectState s).φ - (reflectState s).t) = -cos (s.φ + s.t) := by
  rw [reflectState, ← sub_add_eq_sub_sub, cos_pi_sub]

@[simp] theorem reverse_interior : (reverseState s).IsInterior ↔ s.IsInterior := by
  simp only [PhysState.IsInterior, reverse_lower, reverse_upper]
  simp only [reverseState, sub_pos, sub_lt_self_iff, abs_neg, sin_pi_sub, and_left_comm]

@[simp] theorem reflect_interior : (reflectState s).IsInterior ↔ s.IsInterior := by
  simp only [PhysState.IsInterior, reflect_lower, reflect_upper]
  simp only [reflectState, sub_pos, sub_lt_self_iff, abs_neg, neg_lt_neg_iff,
    and_comm, and_left_comm, and_assoc]

@[simp] theorem reverse_closed : ClosedState (reverseState s) ↔ ClosedState s := by
  simp only [closedState_iff, reverse_lower, reverse_upper]
  simp only [reverseState, sub_nonneg, sub_le_self_iff, abs_neg, sin_pi_sub, and_comm]

@[simp] theorem reflect_closed : ClosedState (reflectState s) ↔ ClosedState s := by
  simp only [closedState_iff, reflect_lower, reflect_upper]
  simp only [reflectState, sub_nonneg, sub_le_self_iff, abs_neg, neg_le_neg_iff, and_comm]

@[simp] theorem reverse_saturated : (reverseState s).IsSaturated ↔ s.IsSaturated := by
  simp only [PhysState.IsSaturated, reverse_interior]
  simp only [reverseState, abs_neg, sin_pi_sub]

@[simp] theorem reflect_saturated : (reflectState s).IsSaturated ↔ s.IsSaturated := by
  simp only [PhysState.IsSaturated, reflect_interior]
  simp only [reflectState, abs_neg]

@[simp] theorem reverse_physical : (reverseState s).IsPhysical ↔ s.IsPhysical := by
  simp only [PhysState.IsPhysical, reverse_entry, reverse_exit, reverse_interior, or_left_comm]

@[simp] theorem reflect_physical : (reflectState s).IsPhysical ↔ s.IsPhysical := by
  simp only [PhysState.IsPhysical, reflect_entry, reflect_exit, reflect_interior]

@[simp] theorem reverse_priced : (reverseState s).IsPriced ↔ s.IsPriced := by
  simp only [PhysState.IsPriced, reverse_entry, reverse_exit, reverse_saturated, or_left_comm]

@[simp] theorem reflect_priced : (reflectState s).IsPriced ↔ s.IsPriced := by
  simp only [PhysState.IsPriced, reflect_entry, reflect_exit, reflect_saturated]

theorem reverse_z : (reverseState s).e / sin (reverseState s).t = -(s.e / sin s.t) := by
  rw [reverseState, sin_pi_sub, neg_div]

theorem reflect_z : (reflectState s).e / sin (reflectState s).t = -(s.e / sin s.t) :=
  neg_div _ _

theorem reverse_offset :
    (reverseState s).h - cos (reverseState s).φ * cos (reverseState s).t =
      s.h - cos s.φ * cos s.t := by
  simp only [reverseState, cos_pi_sub, neg_mul_neg]

theorem reflect_offset :
    (reflectState s).h - cos (reflectState s).φ * cos (reflectState s).t =
      -(s.h - cos s.φ * cos s.t) := by
  simp only [reflectState, cos_pi_sub, neg_mul, neg_sub_neg, neg_sub]

theorem reverse_a :
    ((reverseState s).h - cos (reverseState s).φ * cos (reverseState s).t) /
      sin (reverseState s).t = (s.h - cos s.φ * cos s.t) / sin s.t := by
  rw [reverse_offset, reverse_sin_t]

theorem reflect_a :
    ((reflectState s).h - cos (reflectState s).φ * cos (reflectState s).t) /
      sin (reflectState s).t = -((s.h - cos s.φ * cos s.t) / sin s.t) := by
  rw [reflect_offset, reflect_sin_t, neg_div]

theorem reverse_alpha : (reverseState s).alpha = π - s.alpha := by
  simp only [PhysState.alpha, reverseState, ← sub_eq_add_neg, sub_add_eq_sub_sub]

theorem reflect_alpha : (reflectState s).alpha = π - s.alpha := reverse_alpha s

variable (t : PhysState)

@[simp] theorem reverse_lt : (reverseState t).t < (reverseState s).t ↔ s.t < t.t :=
  sub_lt_sub_iff_left π

@[simp] theorem reflect_lt : (reflectState s).t < (reflectState t).t ↔ s.t < t.t := Iff.rfl

@[simp] theorem reverse_decrease : (reverseState t).t - (reverseState s).t = s.t - t.t :=
  sub_sub_sub_cancel_left _ _ _

@[simp] theorem reflect_decrease : (reflectState s).t - (reflectState t).t = s.t - t.t := rfl

@[simp] theorem reverse_turn : (reverseState s).φ - (reverseState t).φ = t.φ - s.φ :=
  sub_sub_sub_cancel_left _ _ _

@[simp] theorem reflect_turn : (reflectState t).φ - (reflectState s).φ = -(t.φ - s.φ) := by
  rw [neg_sub]
  exact sub_sub_sub_cancel_left _ _ _

@[simp] theorem reverse_residual :
    (reverseState s).alpha - (reverseState t).alpha = t.alpha - s.alpha := by
  rw [reverse_alpha, reverse_alpha, sub_sub_sub_cancel_left]

@[simp] theorem reflect_residual :
    (reflectState t).alpha - (reflectState s).alpha = -(t.alpha - s.alpha) := by
  rw [reflect_alpha, reflect_alpha, sub_sub_sub_cancel_left, neg_sub]

theorem reverse_tight :
    |(reverseState s).φ - (reverseState t).φ| = (reverseState t).t - (reverseState s).t ↔
      |t.φ - s.φ| = s.t - t.t := by rw [reverse_turn, reverse_decrease]

theorem reflect_tight :
    |(reflectState t).φ - (reflectState s).φ| = (reflectState s).t - (reflectState t).t ↔
      |t.φ - s.φ| = s.t - t.t := by rw [reflect_turn, abs_neg, reflect_decrease]

@[simp] theorem reverse_face : IsFaceStep (reverseState t) (reverseState s) ↔ IsFaceStep s t := by
  simp only [IsFaceStep, reverse_physical, reverse_turn, reverse_decrease]
  simp only [reverseState, eq_comm, and_left_comm]

@[simp] theorem reflect_face : IsFaceStep (reflectState s) (reflectState t) ↔ IsFaceStep s t := by
  simp only [IsFaceStep, reflect_physical, reflect_turn, abs_neg, reflect_decrease]
  simp only [reflectState, neg_inj]

theorem reverse_cost (w : ℝ) :
    w * |(reverseState s).alpha - (reverseState t).alpha| = w * |t.alpha - s.alpha| := by
  rw [reverse_residual]

theorem reflect_cost (w : ℝ) :
    w * |(reflectState t).alpha - (reflectState s).alpha| = w * |t.alpha - s.alpha| := by
  rw [reflect_residual, abs_neg]

@[simp] theorem reverse_gain : faceGain (reverseState t) (reverseState s) = faceGain s t := by
  rw [faceGain, reverse_decrease, reverse_residual, faceGain]

@[simp] theorem reflect_gain : faceGain (reflectState s) (reflectState t) = faceGain s t := by
  rw [faceGain, reflect_decrease, reflect_residual, abs_neg, faceGain]

variable (w w' : ℝ)

@[simp] theorem reverse_jump :
    trialMu w' w (reverseState t) (reverseState s) = trialMu w w' s t := by
  simp only [trialMu, reverseState, cos_pi_sub, mul_neg, neg_sub_neg]

@[simp] theorem reflect_jump :
    trialMu w w' (reflectState s) (reflectState t) = trialMu w w' s t := rfl

theorem reverse_trialX (hd : s.φ = t.φ) :
    trialMu w' w (reverseState t) (reverseState s) * sin (reverseState t).φ =
      trialMu w w' s t * sin s.φ := by
  rw [reverse_jump, reverse_sin_φ, hd]

theorem reflect_trialX :
    trialMu w w' (reflectState s) (reflectState t) * sin (reflectState s).φ =
      trialMu w w' s t * sin s.φ := by
  rw [reflect_jump, reflect_sin_φ]

@[simp] theorem reverse_trial :
    IsTrialStep w' w (reverseState t) (reverseState s) ↔ IsTrialStep w w' s t := by
  simp only [IsTrialStep, reverse_interior, reverse_offset]
  simp only [reverseState, sub_right_inj, sub_le_sub_iff_left, sin_pi_sub, mul_neg, neg_inj]
  simp only [eq_comm, and_comm, and_left_comm, and_assoc]

@[simp] theorem reflect_trial :
    IsTrialStep w w' (reflectState s) (reflectState t) ↔ IsTrialStep w w' s t := by
  simp only [IsTrialStep, reflect_interior, reflect_offset]
  simp only [reflectState, sub_right_inj, mul_neg, neg_inj]

end Symmetry

namespace FaceData

open Symmetry

def reverse (F : FaceData) : FaceData :=
  ofStates F.w (reverseState F.dst) (reverseState F.src)

def reflect (F : FaceData) : FaceData :=
  ofStates F.w (reflectState F.src) (reflectState F.dst)

variable (F G : FaceData)

@[simp] theorem reverse_w : F.reverse.w = F.w := rfl
@[simp] theorem reverse_src : F.reverse.src = reverseState F.dst := rfl
@[simp] theorem reverse_dst : F.reverse.dst = reverseState F.src := rfl

@[simp] theorem reflect_w : F.reflect.w = F.w := rfl
@[simp] theorem reflect_src : F.reflect.src = reflectState F.src := rfl
@[simp] theorem reflect_dst : F.reflect.dst = reflectState F.dst := rfl

@[simp] theorem reverse_reverse : F.reverse.reverse = F := by
  rw [reverse, reverse_w, reverse_dst, reverse_src, Symmetry.reverse_reverse,
    Symmetry.reverse_reverse]
  rfl

@[simp] theorem reflect_reflect : F.reflect.reflect = F := by
  rw [reflect, reflect_w, reflect_src, reflect_dst, Symmetry.reflect_reflect,
    Symmetry.reflect_reflect]
  rfl

@[simp] theorem reverse_μ : G.reverse.μ F.reverse = F.μ G :=
  reverse_jump F.dst G.src F.w G.w

@[simp] theorem reflect_μ : F.reflect.μ G.reflect = F.μ G := rfl

variable {F G}

theorem ClosedFace.reverse (hf : F.ClosedFace) : F.reverse.ClosedFace := by
  refine ⟨hf.weight, (reverse_closed _).mpr hf.finish, (reverse_closed _).mpr hf.start,
    hf.height.symm, ?_, ?_⟩
  · rw [reverse_dst, reverse_src, reverse_turn, reverse_decrease]
    exact hf.guard
  · rw [reverse_dst, reverse_src, reverse_alpha, reverse_alpha, hf.residual]

theorem ClosedFace.reflect (hf : F.ClosedFace) : F.reflect.ClosedFace := by
  refine ⟨hf.weight, (reflect_closed _).mpr hf.start, (reflect_closed _).mpr hf.finish,
    congrArg Neg.neg hf.height, ?_, ?_⟩
  · rw [reflect_dst, reflect_src, reflect_turn, abs_neg, reflect_decrease]
    exact hf.guard
  · rw [reflect_dst, reflect_src, reflect_alpha, reflect_alpha, hf.residual]

theorem ClosedTrial.reverse_width (ht : F.ClosedTrial G) :
    G.reverse.w * sin G.reverse.dst.t = F.w * sin F.dst.t := by
  rw [reverse_w, reverse_dst, reverse_sin_t, ht.width]

theorem ClosedTrial.reverse (ht : F.ClosedTrial G) : G.reverse.ClosedTrial F.reverse := by
  refine ⟨congrArg (π - ·) ht.direction.symm, sub_le_sub_left ht.order π,
    ht.nonneg.trans_eq (reverse_μ _ _).symm, ?_, ?_, ?_⟩
  · rw [ht.reverse_width, reverse_w, reverse_src, reverse_sin_t]
  · simp only [reverse_w, reverse_dst, reverse_src, reverseState, mul_neg, neg_inj]
    exact ht.label.symm
  · simp only [reverse_w, reverse_dst, reverse_src, reverse_μ, reverseState, cos_pi_sub]
    rw [← ht.direction, mul_neg, ← ht.height, neg_sub]

theorem ClosedTrial.reflect (ht : F.ClosedTrial G) : F.reflect.ClosedTrial G.reflect := by
  refine ⟨congrArg (π - ·) ht.direction, ht.order, ht.nonneg, ht.width, ?_, ?_⟩
  · simp only [reflect_w, reflect_dst, reflect_src, reflectState, mul_neg, neg_inj]
    exact ht.label
  · simp only [reflect_w, reflect_dst, reflect_src, reflect_μ, reflectState, cos_pi_sub]
    rw [mul_neg, mul_neg, mul_neg, ← ht.height, neg_sub_neg, neg_sub]

end FaceData

end

end DelaunayDirect.SaturatedTrials
