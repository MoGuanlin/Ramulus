import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace DelaunayDirect.DirectModel

open Set

noncomputable section

def P_pi2 : ℝ := Real.pi / 2

def boxI : Set ℝ := Icc (159349860 / 10 ^ 8) (159349861 / 10 ^ 8)

def domR : Set ℝ := Icc (82 / 100) (135 / 100)

def domExt (a0 : ℝ) : Set ℝ := Icc (P_pi2 - a0) (204 / 100)

def boxE : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ boxI ∧
       p.2.1 ∈ Icc (128688 / 10 ^ 5) (128690 / 10 ^ 5) ∧
       p.2.2 ∈ Icc (117180 / 10 ^ 5) (117182 / 10 ^ 5)}

def C_lo15 : ℝ := 1593498601845181 / 10 ^ 15
def C_hi15 : ℝ := 1593498601847181 / 10 ^ 15

def U0_cap : ℝ := 79742997 / 50000000

def IsCosineRoot (a0 : ℝ) : Prop :=
  7 / 10 < a0 ∧ a0 < 75 / 100 ∧ Real.cos a0 = a0

def r0_of (a0 : ℝ) : ℝ := P_pi2 - a0

def odeObj (c r v j : ℝ) : ℝ :=
  v / Real.sin j - (Real.tan (j / 2) / (2 * Real.cos j)) * (1 + c * Real.cos (r + j))

def odeRHS (c r v : ℝ) : ℝ :=
  sInf {y | ∃ j ∈ Ioo (0 : ℝ) P_pi2, y = odeObj c r v j}

def IsRegularODE (a0 c : ℝ) (J : Set ℝ) (V : ℝ → ℝ) : Prop :=
  V (r0_of a0) = c * Real.cos (r0_of a0) - 1 ∧
  ∀ r ∈ J, 0 < V r ∧ HasDerivWithinAt V (odeRHS c r (V r)) J r

def R_b (b : ℝ) : ℝ := Real.arcsin (b / (2 * Real.cos (b / 2))) - b / 2
def T_b (b : ℝ) : ℝ := b + R_b b
def d_ratio (b : ℝ) : ℝ := Real.sin (R_b b) / Real.sin (T_b b)
def G_of (c : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ := 1 - c * Real.cos y + V y
def M_of (c : ℝ) (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  V x - d_ratio (Real.pi - x - y) * G_of c V y

def IsMatchTriple (a0 c x y : ℝ) (V : ℝ → ℝ) : Prop :=
  (c, x, y) ∈ boxE ∧
  IsRegularODE a0 c domR V ∧
  M_of c V x y = 0 ∧
  HasDerivAt (fun x' => M_of c V x' y) 0 x ∧
  HasDerivAt (fun y' => M_of c V x y') 0 y

structure PhysState where
  φ : ℝ
  t : ℝ
  e : ℝ
  h : ℝ

def PhysState.alpha (s : PhysState) : ℝ := s.φ + s.e

def PhysState.IsEntry (s : PhysState) : Prop :=
  0 < s.φ ∧ s.φ < Real.pi ∧ s.t = Real.pi ∧ s.e = 0 ∧ s.h = -Real.cos s.φ

def PhysState.IsExit (s : PhysState) : Prop :=
  0 < s.φ ∧ s.φ < Real.pi ∧ s.t = 0 ∧ s.e = 0 ∧ s.h = Real.cos s.φ

def PhysState.IsInterior (s : PhysState) : Prop :=
  0 < s.φ ∧ s.φ < Real.pi ∧
  0 < s.t ∧ s.t < Real.pi ∧
  |s.e| ≤ Real.sin s.t ∧
  Real.cos (s.φ + s.t) < s.h ∧ s.h < Real.cos (s.φ - s.t)

def PhysState.IsPhysical (s : PhysState) : Prop :=
  s.IsEntry ∨ s.IsExit ∨ s.IsInterior

def PhysState.IsSaturated (s : PhysState) : Prop :=
  s.IsInterior ∧ |s.e| = Real.sin s.t

def PhysState.IsClosedPriced (s : PhysState) : Prop :=
  (0 ≤ s.φ ∧ s.φ ≤ Real.pi ∧ s.t = Real.pi ∧ s.e = 0 ∧ s.h = -Real.cos s.φ) ∨
  (0 ≤ s.φ ∧ s.φ ≤ Real.pi ∧ s.t = 0 ∧ s.e = 0 ∧ s.h = Real.cos s.φ) ∨
  (0 ≤ s.φ ∧ s.φ ≤ Real.pi ∧ 0 < s.t ∧ s.t < Real.pi ∧
   |s.e| = Real.sin s.t ∧
   Real.cos (s.φ + s.t) ≤ s.h ∧ s.h ≤ Real.cos (s.φ - s.t))

def PhysState.IsPriced (s : PhysState) : Prop :=
  s.IsEntry ∨ s.IsExit ∨ s.IsSaturated

theorem PhysState.IsPriced.isClosedPriced {s : PhysState} (hs : s.IsPriced) :
    s.IsClosedPriced := by
  rcases hs with h | h | ⟨hi, hsat⟩
  · exact Or.inl ⟨h.1.le, h.2.1.le, h.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1.le, h.2.1.le, h.2.2⟩)
  · exact Or.inr (Or.inr ⟨hi.1.le, hi.2.1.le, hi.2.2.1, hi.2.2.2.1, hsat,
      hi.2.2.2.2.2.1.le, hi.2.2.2.2.2.2.le⟩)

def IsFaceStep (s s' : PhysState) : Prop :=
  s.IsPhysical ∧ s'.IsPhysical ∧ s.h = s'.h ∧ |s'.φ - s.φ| ≤ s.t - s'.t

def faceGain (s s' : PhysState) : ℝ :=
  (s.t - s'.t) - |s'.alpha - s.alpha|

def IsTrialStep (w w' : ℝ) (s s' : PhysState) : Prop :=
  0 < w ∧ 0 < w' ∧ s.IsInterior ∧ s'.IsInterior ∧
  s.φ = s'.φ ∧ s.t ≤ s'.t ∧
  w * Real.sin s.t = w' * Real.sin s'.t ∧
  w * s.e = w' * s'.e ∧
  w * (s.h - Real.cos s.φ * Real.cos s.t) = w' * (s'.h - Real.cos s'.φ * Real.cos s'.t)

def trialMu (w w' : ℝ) (s s' : PhysState) : ℝ :=
  w * Real.cos s.t - w' * Real.cos s'.t

inductive MoveStep where
  | face (w : ℝ) (s s' : PhysState)
  | trial (w w' : ℝ) (s s' : PhysState)

def MoveStep.src : MoveStep → PhysState
  | .face _ s _ => s
  | .trial _ _ s _ => s

def MoveStep.dst : MoveStep → PhysState
  | .face _ _ s' => s'
  | .trial _ _ _ s' => s'

def MoveStep.srcWeight : MoveStep → ℝ
  | .face w _ _ => w
  | .trial w _ _ _ => w

def MoveStep.dstWeight : MoveStep → ℝ
  | .face w _ _ => w
  | .trial _ w' _ _ => w'

def MoveStep.IsValid : MoveStep → Prop
  | .face w s s' => 0 < w ∧ IsFaceStep s s'
  | .trial w w' s s' => IsTrialStep w w' s s'

def MoveStep.isFace : MoveStep → Bool
  | .face _ _ _ => true
  | .trial _ _ _ _ => false

def MoveStep.faceContrib : MoveStep → ℝ
  | .face w s s' => w * faceGain s s'
  | .trial _ _ _ _ => 0

def MoveStep.trialXContrib : MoveStep → ℝ
  | .face _ _ _ => 0
  | .trial w w' s s' => trialMu w w' s s' * Real.sin s.φ

def IsComposable : List MoveStep → Prop
  | [] => False
  | [m] => m.IsValid
  | m1 :: m2 :: rest =>
      m1.IsValid ∧ m1.dst = m2.src ∧ m1.dstWeight = m2.srcWeight ∧ IsComposable (m2 :: rest)

def totalFaceGain : List MoveStep → ℝ
  | [] => 0
  | m :: rest => m.faceContrib + totalFaceGain rest

def totalTrialX : List MoveStep → ℝ
  | [] => 0
  | m :: rest => m.trialXContrib + totalTrialX rest

def faceCount : List MoveStep → ℕ
  | [] => 0
  | m :: rest => (if m.isFace then 1 else 0) + faceCount rest

structure PhysWord where
  moves : List MoveStep
  hcomp : IsComposable moves
  hhead : ∃ m, moves.head? = some m ∧ m.src.IsEntry
  hlast : ∃ m, moves.getLast? = some m ∧ m.dst.IsExit

def PhysWord.w_in (W : PhysWord) : ℝ :=
  match W.moves.head? with | some m => m.srcWeight | none => 0

def PhysWord.φ_in (W : PhysWord) : ℝ :=
  match W.moves.head? with | some m => m.src.φ | none => 0

def PhysWord.w_out (W : PhysWord) : ℝ :=
  match W.moves.getLast? with | some m => m.dstWeight | none => 0

def PhysWord.φ_out (W : PhysWord) : ℝ :=
  match W.moves.getLast? with | some m => m.dst.φ | none => 0

def PhysWord.X_denom (W : PhysWord) : ℝ :=
  W.w_in * Real.sin W.φ_in + totalTrialX W.moves + W.w_out * Real.sin W.φ_out

def PhysWord.PassesAt (W : PhysWord) (C : ℝ) : Prop :=
  totalFaceGain W.moves ≤ C * W.X_denom

def IsAlternating : List MoveStep → Prop
  | [] => True
  | [_] => True
  | m1 :: m2 :: rest => m1.isFace ≠ m2.isFace ∧ IsAlternating (m2 :: rest)

def PhysWord.IsReduced (W : PhysWord) : Prop :=
  IsAlternating W.moves ∧
  ∀ m ∈ W.moves, match m with
    | .face _ s s' => s'.t < s.t ∧ s'.alpha = s.alpha ∧ s.IsPriced ∧ s'.IsPriced
    | .trial _ _ s s' => s.t < s'.t ∧ s.IsSaturated ∧ s'.IsSaturated

end

end DelaunayDirect.DirectModel
