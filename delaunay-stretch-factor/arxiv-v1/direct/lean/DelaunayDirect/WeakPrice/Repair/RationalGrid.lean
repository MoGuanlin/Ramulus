module

public import DelaunayDirect.WeakPrice.Repair.ProgramRows

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

open Set

variable {l : Level}

namespace Level
def sRat (l : Level) : ℚ := (2 ^ (5 * l.b))⁻¹
def TRat (l : Level) : ℚ := 2 ^ (3 * l.b)
def invHRat (l : Level) : ℚ := 2 ^ (48 * l.b)
def hRat (l : Level) : ℚ := l.invHRat⁻¹
def BRat (l : Level) : ℚ := 2 ^ (11 * l.b)
def ρRat (l : Level) : ℚ := (2 ^ (7 * l.b))⁻¹

theorem invHRat_pos (l : Level) : 0 < l.invHRat := by unfold invHRat; positivity

theorem hRat_pos (l : Level) : 0 < l.hRat := inv_pos.mpr l.invHRat_pos

@[simp] theorem cast_sRat (l : Level) : (l.sRat : ℝ) = l.s := by
  simp [sRat, s, l.ε_pow_eq_inv_pow]

@[simp] theorem cast_TRat (l : Level) : (l.TRat : ℝ) = l.T := by
  simp [TRat, l.T_eq_pow]

@[simp] theorem cast_invHRat (l : Level) : (l.invHRat : ℝ) = l.h⁻¹ := by
  simp [invHRat, h, l.ε_pow_eq_inv_pow]

@[simp] theorem cast_hRat (l : Level) : (l.hRat : ℝ) = l.h := by
  simp [hRat]

@[simp] theorem cast_BRat (l : Level) : (l.BRat : ℝ) = l.B := by
  simp [BRat, B, l.ε_pow_eq_inv_pow]

@[simp] theorem cast_ρRat (l : Level) : (l.ρRat : ℝ) = l.ρ := by
  simp [ρRat, ρ, l.ε_pow_eq_inv_pow]

theorem cast_invHRat_mul (l : Level) (y : ℝ) : (l.invHRat : ℝ) * y = y / l.h := by
  rw [cast_invHRat, inv_mul_eq_div]

end Level

def centerRat (i : Cell l) : ℚ × ℚ × ℚ :=
  (l.sRat + (i.1.val + 1/2 : ℚ) * l.hRat, -1 + (i.2.1.val + 1/2 : ℚ) * l.hRat,
    -l.TRat + (i.2.2.val + 1/2 : ℚ) * l.hRat)

theorem cast_centerRat (i : Cell l) :
    (((centerRat i).1, (centerRat i).2.1, (centerRat i).2.2) : Triple) = center i := by
  simp [centerRat, center]

@[simp] theorem cast_centerRat_w (i : Cell l) : ((centerRat i).1 : ℝ) = (center i).1 :=
  congrArg Prod.fst (cast_centerRat i)

@[simp] theorem cast_centerRat_k (i : Cell l) : ((centerRat i).2.1 : ℝ) = (center i).2.1 :=
  congrArg (fun y => y.2.1) (cast_centerRat i)

@[simp] theorem cast_centerRat_u (i : Cell l) : ((centerRat i).2.2 : ℝ) = (center i).2.2 :=
  congrArg (fun y => y.2.2) (cast_centerRat i)

def testSignRat (b : Bool) : ℚ := if b then 1 else -1

@[simp] theorem cast_testSignRat (b : Bool) : (testSignRat b : ℝ) = (testSignEquiv b).val := by
  cases b <;> simp [testSignRat, testSignEquiv_val]

def directionRat (j : DirectionIndex l) : ℚ := j.val / 2 ^ (20 * l.b)

@[simp] theorem cast_directionRat (j : DirectionIndex l) :
    (directionRat j : ℝ) = (l.directionEquiv j).val := by
  rw [Level.directionEquiv_val, l.ε_pow_eq_inv_pow, ← div_eq_mul_inv]
  simp [directionRat]

def xRat (w : ℚ) : ℚ := 2 * w / (1 + w ^ 2)
def cRat (w : ℚ) : ℚ := (1 - w ^ 2) / (1 + w ^ 2)
def l₁Rat (q : ℚ) : ℚ := xRat q
def l₂Rat (q : ℚ) : ℚ := cRat q

@[simp] theorem cast_xRat (w : ℚ) : (xRat w : ℝ) = x w := by simp [xRat, x]

@[simp] theorem cast_cRat (w : ℚ) : (cRat w : ℝ) = c w := by simp [cRat, c]

@[simp] theorem cast_l₁Rat (q : ℚ) : (l₁Rat q : ℝ) = l₁ q := cast_xRat q

@[simp] theorem cast_l₂Rat (q : ℚ) : (l₂Rat q : ℝ) = l₂ q := cast_cRat q

abbrev RoundingIndex (l : Level) :=
  Icc (-(2 ^ (48 * l.b + 2)) : ℤ) (2 ^ (48 * l.b + 2))

theorem Level.h_div_four_eq_inv_pow (l : Level) :
    l.h / 4 = ((2 : ℝ) ^ (48 * l.b + 2))⁻¹ := by
  rw [h, l.ε_pow_eq_inv_pow, pow_add, mul_inv, div_eq_mul_inv]
  norm_num

theorem Level.rounding_bound_iff (l : Level) (j : ℤ) :
    |(j : ℝ) * (l.h / 4)| ≤ 1 ↔ j ∈ RoundingIndex l := by
  rw [l.h_div_four_eq_inv_pow, abs_dyadic_le_one_iff]

def roundingRat (j : RoundingIndex l) : ℚ := j.val / 2 ^ (48 * l.b + 2)

@[simp] theorem cast_roundingRat (j : RoundingIndex l) :
    (roundingRat j : ℝ) = j.val * (l.h / 4) := by
  rw [l.h_div_four_eq_inv_pow, ← div_eq_mul_inv]
  simp [roundingRat]

namespace Rounding

theorem existsUnique_index (R : Rounding l) (i : Cell l) :
    ∃! j : RoundingIndex l, R.rhat i = j.val * (l.h / 4) := by
  obtain ⟨n, hn⟩ := R.lattice i
  have hbound := R.bound i
  rw [hn, l.rounding_bound_iff] at hbound
  refine ⟨⟨n, hbound⟩, hn, ?_⟩
  intro j hj
  apply Subtype.ext
  exact Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ (div_pos l.h_pos (by norm_num : (0 : ℝ) < 4)).ne' (hj.symm.trans hn))

noncomputable def index (R : Rounding l) (i : Cell l) : RoundingIndex l :=
  (R.existsUnique_index i).choose

theorem index_eq_iff (R : Rounding l) (i : Cell l) (j : RoundingIndex l) :
    R.index i = j ↔ R.rhat i = j.val * (l.h / 4) :=
  (R.existsUnique_index i).choose_eq_iff

noncomputable def rhatRat (R : Rounding l) (i : Cell l) : ℚ := roundingRat (R.index i)

@[simp] theorem cast_rhatRat (R : Rounding l) (i : Cell l) :
    (R.rhatRat i : ℝ) = R.rhat i := by
  rw [rhatRat, cast_roundingRat]
  exact ((R.index_eq_iff i _).mp rfl).symm

def IndicesClose (J : Cell l → RoundingIndex l) : Prop :=
  ∀ i, |(roundingRat (J i) : ℝ) - Real.tanh (center i).2.2| ≤ l.h

noncomputable def ofIndices (J : Cell l → RoundingIndex l) (h : IndicesClose J) : Rounding l where
  rhat i := roundingRat (J i)
  bound i := by
    rw [cast_roundingRat]
    exact (l.rounding_bound_iff _).mpr (J i).property
  lattice i := ⟨(J i).val, cast_roundingRat (J i)⟩
  close := h

theorem ext {R S : Rounding l} (h : R.rhat = S.rhat) : R = S := by
  cases R
  cases S
  congr

end Rounding

end DelaunayDirect.WeakPrice.Repair
