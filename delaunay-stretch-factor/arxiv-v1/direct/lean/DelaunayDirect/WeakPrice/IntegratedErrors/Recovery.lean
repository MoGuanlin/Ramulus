module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryCoefficientError
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryAngularErrorMean

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

variable {n m : ℕ}

namespace Grid

abbrev TestChoice (n : ℕ) :=
  Corner × EdgeChoice × EdgeChoice × EdgeChoice × Fin (2 * n + 1)

variable (G : Node n → ℝ) (V : ℝ) (C : Cell n)

def sampledTest : TestChoice n → ℝ
  | (a, b, d, e, r) => H (sampleDirection r) (cellCenter C) (G (corner C a))
      (cellT G C b) (cellK G C d) (cellZ G C e) V

def testSlack : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (sampledTest G V C))

theorem testSlack_nonneg : 0 ≤ testSlack G V C :=
  le_max_left _ _

theorem H_le_testSlack (a : Corner) (b d e : EdgeChoice) (r : Fin (2 * n + 1)) :
    H (sampleDirection r) (cellCenter C) (G (corner C a))
      (cellT G C b) (cellK G C d) (cellZ G C e) V ≤ testSlack G V C :=
  (Finset.le_sup' (sampledTest G V C) (Finset.mem_univ (a, b, d, e, r))).trans (le_max_right _ _)

theorem testSlack_le_iff {s : ℝ} :
    testSlack G V C ≤ s ↔ 0 ≤ s ∧ ∀ a b d e (r : Fin (2 * n + 1)),
      H (sampleDirection r) (cellCenter C) (G (corner C a))
        (cellT G C b) (cellK G C d) (cellZ G C e) V ≤ s := by
  constructor
  · exact fun h => ⟨(testSlack_nonneg G V C).trans h,
      fun a b d e r => (H_le_testSlack G V C a b d e r).trans h⟩
  · rintro ⟨hs, h⟩
    refine max_le hs (Finset.sup'_le _ _ ?_)
    rintro ⟨a, b, d, e, r⟩ _
    exact h a b d e r

end Grid

open Grid

namespace IsWeakReading

variable {f : Params → ℝ} {V : ℝ}

theorem testSlack_recoveryNodes_le (hf : IsWeakReading f V) (C : Cell n) :
    testSlack (recoveryNodes f) V C ≤
      18 * cellLawVariation C + cellAngularError f C + 200 / Real.sqrt n := by
  refine (testSlack_le_iff _ _ _).mpr ⟨?_, fun a b d e r =>
    hf.H_recoveryNodes_le C a b d e (sampleDirection_mem C.1.pos r)⟩
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (cellLawVariation_nonneg C))
    (hf.cellAngularError_nonneg C)) (by positivity)

theorem cellMean_testSlack_recoveryNodes_le (hf : IsWeakReading f V) (hn : 0 < n) :
    cellMean (testSlack (n := n) (recoveryNodes f) V) ≤ 664 / Real.sqrt n := by
  refine (cellMean_mono hf.testSlack_recoveryNodes_le).trans ?_
  rw [cellMean_add, cellMean_add, cellMean_const_mul, cellMean_const hn]
  calc
    _ ≤ 18 * (24 / Real.sqrt n) + 32 / Real.sqrt n + 200 / Real.sqrt n :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cellMean_cellLawVariation_le hn)
        (by norm_num)) (hf.cellMean_cellAngularError_le hn)) le_rfl
    _ = _ := by ring

end IsWeakReading

def recoveryTrial (f : Params → ℝ) (V : ℝ) (m : ℕ) : Trial m where
  V := V
  values := recoveryNodes f
  s := testSlack (recoveryNodes f) V
  monoSlack := fun _ => 0

theorem J_recoveryTrial (f : Params → ℝ) (V : ℝ) (m : ℕ) :
    (recoveryTrial f V m).J = 2 * cellMean (testSlack (n := m ^ 2) (recoveryNodes f) V) :=
  (recoveryTrial f V m).J_eq_two_mul_cellMean (fun _ => rfl)

namespace IsWeakReading

variable {f : Params → ℝ} {V : ℝ}

theorem feasible_recoveryTrial (hf : IsWeakReading f V) (hm : 2 ≤ m) :
    (recoveryTrial f V m).Feasible where
  toNodalLaws := hf.nodalLaws_recoveryNodes (pow_pos (by omega : 0 < m) 2)
  level := hm
  s_nonneg := testSlack_nonneg (recoveryNodes f) V
  monoSlack_nonneg := fun _ => le_rfl
  neg_t_le := hf.neg_cellT_recoveryNodes_le_zero
  test := H_le_testSlack (recoveryNodes f) V

theorem J_recoveryTrial_le (hf : IsWeakReading f V) (hm : 0 < m) :
    (recoveryTrial f V m).J ≤ 1328 / (m : ℝ) := by
  rw [J_recoveryTrial]
  refine (mul_le_mul_of_nonneg_left (hf.cellMean_testSlack_recoveryNodes_le (pow_pos hm 2))
    zero_le_two).trans_eq ?_
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

theorem capped_recoveryTrial (hf : IsWeakReading f V) (hm : 2 ≤ m) :
    (recoveryTrial f V m).Capped where
  toFeasible := hf.feasible_recoveryTrial hm
  cap := (hf.J_recoveryTrial_le (by omega : 0 < m)).trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m))

theorem assertion_two (hf : IsWeakReading f V) (hm : 2 ≤ m) :
    ∃ p : Trial m, p.Capped ∧ p.V = V :=
  ⟨recoveryTrial f V m, hf.capped_recoveryTrial hm, rfl⟩

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
