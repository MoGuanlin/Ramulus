module

public import DelaunayDirect.LowerGP.BlockStep
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

namespace BlockBounds

def stage (R : ODERootData) : ℕ → BlockBounds R
  | 0 => initial R
  | i + 1 => (stage R i).next

variable (R : ODERootData)

@[simp] theorem stage_zero : stage R 0 = initial R := rfl

theorem stage_succ (i : ℕ) : stage R (i + 1) = (stage R i).next := rfl

theorem stage_phase {i : ℕ} (hi : 0 < i) : (stage R i).z₀ = R.q := by
  cases i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ => rfl

theorem stage_width (i : ℕ) : (stage R i).width = R.D * (R.t_star / R.s) ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ i ih =>
    rw [stage_succ, next, pow_succ, ← mul_assoc]
    exact congrArg (· * (R.t_star / R.s)) ih

variable {R} {h : ℝ} {b : BlockBounds R}

structure State (b : BlockBounds R) (h : ℝ) where
  L : ℝ
  path : OrdinaryPath (b.run h L)
  entry : b.Entry path
  previous : Point
  strict : path.P₀.oppositeAngle previous + path.P₀.oppositeAngle (path.points 1).B < π

namespace State

variable (S : b.State h)

def precedingAngle : ℝ := S.path.P₀.oppositeAngle S.previous

def exchange (T : Transition S.entry) : b.next.State h where
  L := (ContactFan.nextRun S.path).L₀
  path := ContactFan.nextPath S.path S.entry.valid T.small
  entry := T.entry
  previous := (ContactFan.points S.path (ContactFan.stop S.path - 1)).B
  strict := T.next_strict

theorem exchange_sign (T : Transition S.entry) : (S.exchange T).path.ν = -S.path.ν :=
  ContactFan.nextPath_sign S.path S.entry.valid T.small

end State

end BlockBounds

open BlockBounds

structure FixedBlocks (R : ODERootData) (h : ℝ) (K : ℕ) : Prop where
  mesh : h ∈ Ioc 0 (1 / 2)
  first : (initial R).Entry (InitialFan.firstPath R mesh)
  first_strict :
    let W := InitialFan.firstPath R mesh
    W.P₀.oppositeAngle (InitialFan.points h (InitialFan.stop h - 1)).A +
      W.P₀.oppositeAngle (W.points 1).B < π
  step : ∀ i < K, ∀ S : (stage R i).State h, Transition S.entry

namespace FixedBlocks

variable {R : ODERootData} {h : ℝ} {K i : ℕ}

theorem eventually (C : DirectLowerNumericCert R) (K : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, FixedBlocks R h K := by
  induction K with
  | zero =>
    filter_upwards [InitialFan.eventually_firstPath R C] with h hf
    obtain ⟨hh, H, hs⟩ := hf
    exact ⟨hh, H, hs, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ K ih =>
    filter_upwards [ih, eventually_transition C (stage R K)] with h F ht
    refine ⟨F.mesh, F.first, F.first_strict, ?_⟩
    intro i hi S
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact F.step i hi S
    · exact ht S.entry

variable (F : FixedBlocks R h K)

def state : ∀ i, i ≤ K → (stage R i).State h
  | 0, _ => ⟨_, InitialFan.firstPath R F.mesh, F.first,
      (InitialFan.points h (InitialFan.stop h - 1)).A, F.first_strict⟩
  | i + 1, hi =>
    let S := state i (Nat.le_of_succ_le hi)
    S.exchange (F.step i hi S)

@[simp] theorem path_zero :
    (F.state 0 (Nat.zero_le K)).path = InitialFan.firstPath R F.mesh := rfl

theorem transition (hi : i < K) : Transition (F.state i hi.le).entry :=
  F.step i hi _

theorem state_succ (hi : i < K) :
    F.state (i + 1) hi = (F.state i hi.le).exchange (F.transition hi) := rfl

theorem state_sign (hi : i ≤ K) : (F.state i hi).path.ν = (-1 : ℝ) ^ i := by
  induction i with
  | zero => rw [path_zero, InitialFan.firstPath_sign, pow_zero]
  | succ i ih =>
    rw [F.state_succ hi, State.exchange_sign, ih (Nat.le_of_succ_le hi), pow_succ, mul_neg_one]

def last : (stage R K).State h := F.state K le_rfl

local notation "L" => dist F.last.path.P₀.A F.last.path.P₀.B

theorem last_sign : F.last.path.ν = (-1 : ℝ) ^ K := F.state_sign le_rfl

theorem last_sign_of_even (he : Even K) : F.last.path.ν = 1 :=
  F.last_sign.trans he.neg_one_pow

theorem active_of_even (he : Even K) : F.last.path.P₀.Active L F.last.path.θ₀ 1 := by
  rw [F.last.path.active₀.dist_eq, ← F.last_sign_of_even he]
  exact F.last.path.active₀

theorem length_bounds : 0 < (stage R K).ℓ₀ ∧ L ∈ Icc (stage R K).ℓ₀ 2 := by
  rw [F.last.path.active₀.dist_eq]
  exact ⟨(stage R K).scale_pos, F.last.entry.valid.length₀⟩

theorem slack_mem : F.last.path.H₀.slack L ∈ Ico 0 (2 * h) := by
  rw [F.last.path.active₀.dist_eq]
  exact F.last.path.slack₀

theorem label_bounds : F.last.path.H₀.A - F.last.path.H₀.B ∈ Ioc 0 L := by
  rw [F.last.path.active₀.dist_eq]
  exact F.last.path.label_bounds F.last.entry.valid (Nat.zero_le _)

theorem abs_angle_sub_q_le (hK : 0 < K) :
    |F.last.path.θ₀ - R.q| ≤ (stage R K).angleCoeff * h := by
  rw [← stage_phase R hK]
  exact F.last.entry.angle

theorem precedingAngle_bounds (hK : 0 < K) :
    let b := stage R (K - 1)
    F.last.precedingAngle < 0.68 ∧
      |F.last.precedingAngle - arcsin R.t_star| < 5 * (h / OrdinaryRun.scale R b.ℓ₀ b.z₀) := by
  cases K with
  | zero => exact (Nat.not_lt_zero _ hK).elim
  | succ i =>
    have T := F.transition (Nat.lt_succ_self i)
    let S := F.state i (Nat.le_succ i)
    exact ⟨T.below_limit, ContactFan.abs_precedingAngle_sub_lt S.path S.entry.valid T.small⟩

theorem finite_bounds (hK : 0 < K) :
    |F.last.path.H₀.mean - R.U_star * F.last.path.P₀.midX + L / 2 * R.f R.q| ≤
      (stage R K).energyCoeff * h ∧
    L / 2 ≤ R.D * (R.t_star / R.s) ^ K + (stage R K).widthCoeff * h ∧
    R.D - h < F.last.path.H₀.mean := by
  rw [F.last.path.active₀.dist_eq, ← stage_phase R hK, ← stage_width]
  exact ⟨F.last.entry.energy, F.last.entry.width, F.last.entry.mean⟩

end FixedBlocks

end DelaunayDirect.LowerGP
