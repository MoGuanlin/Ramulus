import DelaunayDirect.MinimalFailure.ScaledWords

namespace DelaunayDirect.MinimalFailure.Coordinates
open DirectModel Real Set Scaled
noncomputable section

abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ

def encode (a : Endpoint) : Point := (a.1, a.2.φ, a.2.t, a.2.e, a.2.h)

def decode (u : Point) : Endpoint :=
  (u.1, ⟨u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2⟩)

@[simp] theorem decode_encode (a : Endpoint) : decode (encode a) = a := rfl
@[simp] theorem encode_decode (u : Point) : encode (decode u) = u := rfl

private theorem state_iff (s : PhysState) :
    ClosedState s ↔ 0 ≤ s.φ ∧ s.φ ≤ π ∧ 0 ≤ s.t ∧ s.t ≤ π ∧ |s.e| ≤ sin s.t ∧
      cos (s.φ + s.t) ≤ s.h ∧ s.h ≤ cos (s.φ - s.t) := by
  constructor <;> rintro ⟨a, b, c, d, e, f, g⟩ <;> exact ⟨a, b, c, d, e, f, g⟩

theorem isClosed_state : IsClosed {u : Point | ClosedState (decode u).2} := by
  simp only [state_iff, decode, ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

def endpoints : Set Point := {u | ScaledEndpoint (decode u) ∧ u.1 ≤ 1}

theorem isClosed_endpoints : IsClosed endpoints := by
  simp only [endpoints, ScaledEndpoint, ofPred_and]
  exact ((isClosed_le continuous_const continuous_fst).inter isClosed_state).inter
    (isClosed_le continuous_fst continuous_const)

theorem isCompact_endpoints : IsCompact endpoints := by
  have box : IsCompact (Icc ((0, 0, 0, -1, -1) : Point) (1, π, π, 1, 1)) := isCompact_Icc
  apply box.of_isClosed_subset isClosed_endpoints
  rintro u ⟨⟨hw, hs⟩, hw'⟩
  have he := abs_le.mp (hs.label.trans (sin_le_one _))
  exact ⟨⟨hw, hs.φ₀, hs.t₀, he.1, (neg_one_le_cos _).trans hs.lower⟩,
    hw', hs.φπ, hs.tπ, he.2, hs.upper.trans (cos_le_one _)⟩

def step : Bool → Point → Point → MoveStep
  | true, u, v => .face u.1 (decode u).2 (decode v).2
  | false, u, v => .trial u.1 v.1 (decode u).2 (decode v).2

theorem src_step (k : Bool) (u v : Point) : src (step k u v) = decode u := by
  cases k <;> rfl

theorem step_encode (m : MoveStep) :
    step m.isFace (encode (src m)) (encode (dst m)) = m := by
  cases m <;> rfl

def Fits (k : Bool) (u v : Point) : Prop :=
  ScaledMove (step k u v) ∧ dst (step k u v) = decode v

private theorem trial_iff (w v : ℝ) (s r : PhysState) :
    ScaledTrial w v s r ↔
      x (w, s) = x (v, r) ∧ b (v, r) = b (w, s) - trialMu w v s r * cos s.φ ∧
      D (w, s) = D (v, r) ∧ 0 ≤ w ∧ 0 ≤ v ∧ ClosedState s ∧ ClosedState r ∧
      s.φ = r.φ ∧ s.t ≤ r.t ∧ 0 ≤ trialMu w v s r := by
  constructor
  · rintro ⟨⟨a, b, c⟩, d, e, f, g, h, i, j⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j⟩
    exact ⟨⟨a, b, c⟩, d, e, f, g, h, i, j⟩

theorem isClosed_move (k : Bool) :
    IsClosed {z : Point × Point | ScaledMove (step k z.1 z.2)} := by
  have left : IsClosed {z : Point × Point | ClosedState (decode z.1).2} :=
    isClosed_state.preimage continuous_fst
  have right : IsClosed {z : Point × Point | ClosedState (decode z.2).2} :=
    isClosed_state.preimage continuous_snd
  cases k <;> simp only [step, ScaledMove, trial_iff, ofPred_and,
    x, b, D, trialMu, decode]
  all_goals repeat' apply IsClosed.inter
  all_goals first | exact left | exact right | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

theorem isClosed_fits (k : Bool) :
    IsClosed {z : Point × Point | Fits k z.1 z.2} := by
  simp only [Fits, ofPred_and]
  refine (isClosed_move k).inter ?_
  cases k <;> simp [step, dst, MoveStep.dstWeight, MoveStep.dst, decode]
  exact isClosed_eq continuous_fst.fst continuous_snd.fst

theorem continuous_faceGain :
    Continuous (fun z : Point × Point => faceGain (decode z.1).2 (decode z.2).2) := by
  simp only [faceGain, PhysState.alpha, decode]
  fun_prop

theorem continuous_faceContrib (k : Bool) :
    Continuous (fun z : Point × Point => (step k z.1 z.2).faceContrib) := by
  cases k
  · exact continuous_const
  · exact continuous_fst.fst.mul continuous_faceGain

theorem continuous_jump (k : Bool) :
    Continuous (fun z : Point × Point => jump (step k z.1 z.2)) := by
  cases k <;> simp only [step, jump, trialMu, decode] <;> fun_prop

theorem continuous_trialXContrib (k : Bool) :
    Continuous (fun z : Point × Point => (step k z.1 z.2).trialXContrib) := by
  simp only [trialXContrib_eq]
  refine (continuous_jump k).mul ?_
  cases k <;> simp only [step, MoveStep.src, decode] <;> fun_prop

theorem continuous_jump_sq (k : Bool) :
    Continuous (fun z : Point × Point => jump (step k z.1 z.2) ^ 2) :=
  (continuous_jump k).pow 2

end
end DelaunayDirect.MinimalFailure.Coordinates
