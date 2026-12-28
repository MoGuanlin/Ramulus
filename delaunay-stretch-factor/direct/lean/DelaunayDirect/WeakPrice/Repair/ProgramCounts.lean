module

public import DelaunayDirect.WeakPrice.Repair.NodalSampling
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set

variable {l : Level}

theorem Level.ε_pow_eq_inv_pow (l : Level) (n : ℕ) :
    l.ε ^ n = ((2 : ℝ) ^ (n * l.b))⁻¹ := by
  rw [ε, inv_pow, ← pow_mul, Nat.mul_comm]

theorem abs_dyadic_le_one_iff (j : ℤ) (n : ℕ) :
    |(j : ℝ) * (2 ^ n)⁻¹| ≤ 1 ↔ j ∈ Icc (-(2 ^ n) : ℤ) (2 ^ n) := by
  rw [← div_eq_mul_inv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
    div_le_one (by positivity), mem_Icc, ← abs_le]
  norm_cast

abbrev DirectionIndex (l : Level) :=
  Icc (-(2 ^ (20 * l.b)) : ℤ) (2 ^ (20 * l.b))

theorem Level.direction_bound_iff (l : Level) (j : ℤ) :
    |(j : ℝ) * l.ε ^ 20| ≤ 1 ↔ j ∈ DirectionIndex l := by
  rw [l.ε_pow_eq_inv_pow, abs_dyadic_le_one_iff]

def Level.directionEquiv (l : Level) : DirectionIndex l ≃ {q : ℝ // Direction l q} := by
  refine Equiv.ofBijective (fun j => ⟨j.val * l.ε ^ 20,
    (l.direction_bound_iff j.val).mpr j.property, j.val, rfl⟩) ⟨?_, ?_⟩
  · intro i j hij
    apply Subtype.ext
    have h : (i.val : ℝ) * l.ε ^ 20 = j.val * l.ε ^ 20 := congrArg Subtype.val hij
    exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ (pow_pos l.ε_pos 20).ne' h)
  · rintro ⟨q, hq, j, rfl⟩
    exact ⟨⟨j, (l.direction_bound_iff j).mp hq⟩, rfl⟩

theorem Level.directionEquiv_val (l : Level) (j : DirectionIndex l) :
    (l.directionEquiv j).val = j.val * l.ε ^ 20 := rfl

instance (l : Level) : Fintype {q : ℝ // Direction l q} :=
  Fintype.ofEquiv _ l.directionEquiv

def testSignEquiv : Bool ≃ {τ : ℝ // IsSign τ} := by
  refine Equiv.ofBijective (fun b => if b then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩) ⟨?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> first | rfl | norm_num [Subtype.ext_iff] at h
  · rintro ⟨τ, hτ⟩
    rcases hτ with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

theorem testSignEquiv_val (b : Bool) : (testSignEquiv b).val = if b then 1 else -1 := by
  cases b <;> rfl

abbrev SampleChoice := (Bool × Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)

abbrev SampleIndex (l : Level) := Cell l × SampleChoice
abbrev SignedSampleIndex (l : Level) := SampleIndex l × Bool
abbrev DirectionTestIndex (l : Level) := SignedSampleIndex l × DirectionIndex l

def SampleIndex.data (s : SampleIndex l) (F : Nodal l) : Jet :=
  let (i, a, b, e, g) := s
  sample F i a b e g

def SampleIndex.slopeTests (s : SampleIndex l) (F : Nodal l) : Prop :=
  let Y := s.data F
  |Y.d₁| ≤ l.B ∧ Y.d₁ ≤ 0 ∧ |Y.d₂| ≤ l.B ∧ |Y.d₃| ≤ l.B

def SignedSampleIndex.labelTest (s : SignedSampleIndex l) (R : Rounding l) (F : Nodal l) : Prop :=
  -l.ρ ≤ G (testSignEquiv s.2) (R.rhat s.1.1) (s.1.data F)

def DirectionTestIndex.coneTest (d : DirectionTestIndex l) (R : Rounding l)
    (F : Nodal l) (V : ℝ) : Prop :=
  let ((s, b), j) := d
  let (w, k, _) := center s.1
  let r := R.rhat s.1
  let q := (l.directionEquiv j).val
  let Y := s.data F
  l₁ q * x w * v k r Y + l₂ q * C (testSignEquiv b) w k r Y ≤ x w * V + l.ρ

theorem cellTests_iff_indexed (R : Rounding l) (F : Nodal l) (V : ℝ) :
    (∀ i a b e g, CellTests l V (center i).1 (center i).2.1 (R.rhat i) (sample F i a b e g)) ↔
      (∀ s : SampleIndex l, s.slopeTests F) ∧
      (∀ s : SignedSampleIndex l, s.labelTest R F) ∧
      ∀ d : DirectionTestIndex l, d.coneTest R F V := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, a, b, e, g⟩
      obtain ⟨hw, hw', hk, hu, _⟩ := h i a b e g
      exact ⟨hw, hw', hk, hu⟩
    · rintro ⟨⟨i, a, b, e, g⟩, σ⟩
      exact ((h i a b e g).2.2.2.2 _ (testSignEquiv σ).property).1
    · rintro ⟨⟨⟨i, a, b, e, g⟩, σ⟩, j⟩
      exact ((h i a b e g).2.2.2.2 _ (testSignEquiv σ).property).2 _ (l.directionEquiv j).property
  · rintro ⟨hs, hg, hd⟩ i a b e g
    obtain ⟨hw, hw', hk, hu⟩ := hs (i, a, b, e, g)
    refine ⟨hw, hw', hk, hu, ?_⟩
    intro τ hτ
    obtain ⟨σ, hσ⟩ := testSignEquiv.surjective ⟨τ, hτ⟩
    rw [← show (testSignEquiv σ).val = τ from congrArg Subtype.val hσ]
    refine ⟨hg ((i, a, b, e, g), σ), ?_⟩
    intro q hq
    obtain ⟨j, hj⟩ := l.directionEquiv.surjective ⟨q, hq⟩
    rw [← show (l.directionEquiv j).val = q from congrArg Subtype.val hj]
    exact hd (((i, a, b, e, g), σ), j)

end DelaunayDirect.WeakPrice.Repair
