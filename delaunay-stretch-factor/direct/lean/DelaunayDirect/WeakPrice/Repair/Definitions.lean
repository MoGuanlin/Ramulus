module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped ENNReal

abbrev Reading := ℝ → ℝ → ℝ → ℝ
abbrev Triple := ℝ × ℝ × ℝ

structure Jet where
  val : ℝ
  d₁ : ℝ
  d₂ : ℝ
  d₃ : ℝ

def jet (f : Reading) (t k z : ℝ) : Jet :=
  ⟨f t k z, deriv (fun y => f y k z) t, deriv (fun y => f t y z) k, deriv (f t k) z⟩

def Q : Set Triple := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

structure Input (f : Reading) (p : ℝ) : Prop where
  price : p ∈ Icc 1 2
  ends : ∀ t ∈ Icc 0 1, ∀ k ∈ Icc (-1) 1, f t k 0 = 0 ∧ f t k 1 = k
  reverse : ∀ t ∈ Icc 0 1, ∀ k ∈ Icc (-1) 1, ∀ z ∈ Icc 0 1,
    f t k z = k + f t (-k) (1 - z)
  label : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1, ∀ k ∈ Icc (-1) 1, ∀ l ∈ Icc k 1,
    f t l z - f t k z ∈ Icc 0 (l - k)
  position : ∀ t ∈ Icc 0 1, ∀ k ∈ Icc (-1) 1, ∀ y ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
    |f t k y - f t k z| ≤ p * |y - z|
  regular : LocallyLipschitzOn (Ioo 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1)
    (fun y : Triple => f y.1 y.2.1 y.2.2)

def φ (t : ℝ) := if t = 1 then Real.pi else 2 * Real.arctan (t / (1 - t))
def lambda (t : ℝ) := (1 - t) ^ 2 + t ^ 2
def ell (t : ℝ) := 2 * t * (1 - t) / lambda t
def cosPhi (t : ℝ) := (1 - 2 * t) / lambda t

def cone (a b : ℝ) := Real.sqrt (a ^ 2 + (max b 0) ^ 2)
def Bf (t k z : ℝ) (J : Jet) :=
  t * (1 - t) * J.d₁ + cosPhi t * (J.val - k * J.d₂ - z * J.d₃) + J.d₂
def M (J : Jet) := max (-J.d₁) 0
def E (p t k z : ℝ) (J : Jet) :=
  max (cone (ell t * z * J.d₃) (Bf t k z J) - ell t * z * p) 0

def A (f : Reading) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Q, ENNReal.ofReal (E p y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2) +
    M (jet f y.1 y.2.1 y.2.2))

def WeakReading (f : Reading) (p : ℝ) : Prop :=
  Input f p ∧ ∀ᵐ y ∂volume.restrict Q,
    E p y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2) = 0 ∧ M (jet f y.1 y.2.1 y.2.2) = 0

def V_W : ℝ := sInf {p | ∃ f, WeakReading f p}

theorem WeakReading.A_zero {f : Reading} {p : ℝ} (hf : WeakReading f p) : A f p = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hf.2] with y hy
  simp only [hy.1, hy.2, add_zero, ENNReal.ofReal_zero]

def a (t : ℝ) := Real.pi - φ t
def w (a : ℝ) := Real.tan (a / 2)
def t (w : ℝ) := 1 / (1 + w)
def x (w : ℝ) := 2 * w / (1 + w ^ 2)
def c (w : ℝ) := (1 - w ^ 2) / (1 + w ^ 2)
def r (z : ℝ) := 2 * z - 1
def z (r : ℝ) := (1 + r) / 2
def u (r : ℝ) := Real.artanh r
def d (r : ℝ) := 1 - r ^ 2

def symmReading (f : Reading) : Reading := fun t k z => (f t k z - f (1 - t) (-k) z) / 2
def H (f : Reading) (t k R : ℝ) := 2 * f t k (z R) - k
def P (f : Reading) (W k U : ℝ) :=
  (H f (t W) k (Real.tanh U) - Real.tanh U * k) / d (Real.tanh U)

def IsSign (τ : ℝ) : Prop := τ = -1 ∨ τ = 1
def v (k r : ℝ) (Y : Jet) := k - 2 * r * Y.val + Y.d₃
def G (τ r : ℝ) (Y : Jet) := 1 - τ * (1 + τ * r) * Y.d₂
def C (τ w k r : ℝ) (Y : Jet) :=
  G τ r Y - (1 + τ * r) * (c w * (Y.val - k * Y.d₂) + w * Y.d₁) - τ * c w * v k r Y

structure Level where
  b : ℕ
  large : 32 ≤ b

def Level.ε (l : Level) : ℝ := (2 ^ l.b)⁻¹
def Level.s (l : Level) := l.ε ^ 5
def Level.T (l : Level) := (l.ε ^ 3)⁻¹
def Level.h (l : Level) := l.ε ^ 48
def Level.B (l : Level) := (l.ε ^ 11)⁻¹
def Level.ρ (l : Level) := l.ε ^ 7
def Level.α (l : Level) := l.ε ^ 21
def Level.nw (l : Level) : ℕ := 2 ^ (48 * l.b) - 2 ^ (43 * l.b)
def Level.nk (l : Level) : ℕ := 2 * 2 ^ (48 * l.b)
def Level.nu (l : Level) : ℕ := 2 * 2 ^ (51 * l.b)

abbrev Cell (l : Level) := Fin l.nw × Fin l.nk × Fin l.nu
abbrev Node (l : Level) := Fin (l.nw + 1) × Fin (l.nk + 1) × Fin (l.nu + 1)
abbrev Nodal (l : Level) := Node l → ℝ

variable {l : Level}

def center (i : Cell l) : Triple :=
  (l.s + (i.1.val + 1/2 : ℝ) * l.h, -1 + (i.2.1.val + 1/2 : ℝ) * l.h,
    -l.T + (i.2.2.val + 1/2 : ℝ) * l.h)

structure Rounding (l : Level) where
  rhat : Cell l → ℝ
  bound : ∀ i, |rhat i| ≤ 1
  lattice : ∀ i, ∃ j : ℤ, rhat i = j * (l.h / 4)
  close : ∀ i, |rhat i - Real.tanh (center i).2.2| ≤ l.h

def corner {n : ℕ} (i : Fin n) (b : Bool) : Fin (n + 1) := if b then i.succ else i.castSucc

def sample (F : Nodal l) (i : Cell l) (a : Bool × Bool × Bool) (b e g : Bool × Bool) : Jet :=
  let f := fun p q r => F (corner i.1 p, corner i.2.1 q, corner i.2.2 r)
  ⟨f a.1 a.2.1 a.2.2, (f true b.1 b.2 - f false b.1 b.2) / l.h,
    (f e.1 true e.2 - f e.1 false e.2) / l.h, (f g.1 g.2 true - f g.1 g.2 false) / l.h⟩

def Direction (l : Level) (q : ℝ) : Prop := |q| ≤ 1 ∧ ∃ j : ℤ, q = j * l.ε ^ 20
def l₁ (q : ℝ) := 2 * q / (1 + q ^ 2)
def l₂ (q : ℝ) := (1 - q ^ 2) / (1 + q ^ 2)

def CellTests (l : Level) (V w k r : ℝ) (Y : Jet) : Prop :=
  |Y.d₁| ≤ l.B ∧ Y.d₁ ≤ 0 ∧ |Y.d₂| ≤ l.B ∧ |Y.d₃| ≤ l.B ∧
  ∀ τ, IsSign τ → -l.ρ ≤ G τ r Y ∧ ∀ q, Direction l q →
    l₁ q * x w * v k r Y + l₂ q * C τ w k r Y ≤ x w * V + l.ρ

structure Feasible (R : Rounding l) (F : Nodal l) (V : ℝ) : Prop where
  price : V ∈ Icc (3/2) (8/5)
  bound : ∀ i, |F i| ≤ 4
  reverse : ∀ i j k, F (i, j.rev, k.rev) = F (i, j, k)
  odd : ∀ j k, F (Fin.last l.nw, j.rev, k) = -F (Fin.last l.nw, j, k)
  tests : ∀ i a b e g, CellTests l V (center i).1 (center i).2.1 (R.rhat i) (sample F i a b e g)

def L_b (R : Rounding l) : ℝ := sInf {V | ∃ F, Feasible R F V}

end DelaunayDirect.WeakPrice.Repair
