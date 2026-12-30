import DelaunayDirect.SaturatedTrials.Maximizer

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real FaceData

noncomputable section

variable {m : ℕ}

def withApices (a : ℝ) (u : Fin m → ℝ) (b : ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons a (Fin.snoc u b)

@[simp] theorem withApices_zero (a : ℝ) (u : Fin m → ℝ) (b : ℝ) :
    withApices a u b 0 = a := by simp [withApices]

@[simp] theorem withApices_trial (a : ℝ) (u : Fin m → ℝ) (b : ℝ) (j : Fin m) :
    withApices a u b j.castSucc.succ = u j := by simp [withApices]

@[simp] theorem withApices_last (a : ℝ) (u : Fin m → ℝ) (b : ℝ) :
    withApices a u b (Fin.last (m + 1)) = b := by
  rw [← Fin.succ_last, withApices, Fin.cons_succ, Fin.snoc_last]

theorem sum_with_apices (g : Fin (m + 2) → ℝ) :
    ∑ i, g i = g 0 + (∑ j : Fin m, g j.castSucc.succ) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, ← add_assoc (g 0)]

def coefficients (A B w : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  withApices (w 0) (fun j : Fin m =>
    w j.castSucc * cos (B j.castSucc) - w j.succ * cos (A j.succ)) (w (Fin.last m))

def vectorSum {n : ℕ} (c φ : Fin n → ℝ) : ℝ × ℝ :=
  (∑ i, c i * sin (φ i), ∑ i, c i * cos (φ i))

def faceResidual (A B p : Fin (m + 1) → ℝ) (z : Fin (m + 2) → ℝ) (f : Fin (m + 1)) :=
  p f + z f.succ * sin (B f) - z f.castSucc * sin (A f)

namespace Pattern

def A (P : Pattern m) (f : Fin (m + 1)) := (P f).src.t
def B (P : Pattern m) (f : Fin (m + 1)) := (P f).dst.t
def p (P : Pattern m) (f : Fin (m + 1)) := (P f).dst.φ - (P f).src.φ

def φ (P : Pattern m) : Fin (m + 2) → ℝ :=
  Fin.cons (P 0).src.φ (fun f => (P f).dst.φ)

def z (P : Pattern m) : Fin (m + 2) → ℝ :=
  withApices 0 (fun j : Fin m => (P j.castSucc).dst.e / sin (P.B j.castSucc)) 0

abbrev Tight (P : Pattern m) (f : Fin (m + 1)) := |P.p f| = P.A f - P.B f

def ε (P : Pattern m) (f : Fin (m + 1)) : ℝ := if 0 ≤ P.p f then 1 else -1

theorem abs_ε (P : Pattern m) (f : Fin (m + 1)) : |P.ε f| = 1 := by
  unfold ε
  split <;> simp

abbrev FreeTrial (P : Pattern m) := {j : Fin m // |P.z j.castSucc.succ| < 1}

def coeff (P : Pattern m) := coefficients P.A P.B (fun f => (P f).w)

@[simp] theorem φ_zero (P : Pattern m) : P.φ 0 = (P 0).src.φ := by simp [φ]

@[simp] theorem φ_succ (P : Pattern m) (f : Fin (m + 1)) : P.φ f.succ = (P f).dst.φ := by
  simp [φ]

@[simp] theorem φ_last (P : Pattern m) :
    P.φ (Fin.last (m + 1)) = (P (Fin.last m)).dst.φ := by
  rw [← Fin.succ_last, φ_succ]

@[simp] theorem z_zero (P : Pattern m) : P.z 0 = 0 := by simp [z]

@[simp] theorem z_last (P : Pattern m) : P.z (Fin.last (m + 1)) = 0 := by simp [z]

theorem z_trial (P : Pattern m) (j : Fin m) :
    P.z j.castSucc.succ = (P j.castSucc).dst.e / sin (P.B j.castSucc) := by simp [z]

@[simp] theorem coeff_zero (P : Pattern m) : P.coeff 0 = (P 0).w := by
  simp [coeff, coefficients]

@[simp] theorem coeff_trial (P : Pattern m) (j : Fin m) :
    P.coeff j.castSucc.succ = (P j.castSucc).μ (P j.succ) := by
  rw [coeff, coefficients, withApices_trial]
  rfl

@[simp] theorem coeff_last (P : Pattern m) :
    P.coeff (Fin.last (m + 1)) = (P (Fin.last m)).w := by simp [coeff, coefficients]

variable {P : Pattern m}

theorem Tight.turn {f : Fin (m + 1)} (ht : P.Tight f) : P.p f = P.ε f * (P.A f - P.B f) := by
  rw [← ht, ε]
  split
  · rename_i hp
    rw [one_mul, abs_of_nonneg hp]
  · rename_i hp
    rw [neg_one_mul, abs_of_neg (lt_of_not_ge hp), neg_neg]

theorem Feasible.apex_angles (h : P.Feasible) : P.A 0 = π ∧ P.B (Fin.last m) = 0 :=
  ⟨h.entry.1, h.exit.1⟩

theorem Feasible.φ_castSucc (h : P.Feasible) (f : Fin (m + 1)) :
    P.φ f.castSucc = (P f).src.φ := by
  cases f using Fin.cases with
  | zero => rw [Fin.castSucc_zero, φ_zero]
  | succ j => rw [Fin.castSucc_succ, φ_succ, (h.trials j).direction]

theorem Feasible.turn (h : P.Feasible) (f : Fin (m + 1)) :
    P.φ f.succ - P.φ f.castSucc = P.p f := by
  rw [φ_succ, h.φ_castSucc]
  rfl

theorem Strict.trial_angles (h : P.Strict) (j : Fin m) :
    P.B j.castSucc ∈ Set.Ioo 0 π ∧ P.A j.succ ∈ Set.Ioo 0 π := by
  obtain ⟨hi, hj⟩ := h.interior j
  exact ⟨⟨hi.2.2.1, hi.2.2.2.1⟩, hj.2.2.1, hj.2.2.2.1⟩

theorem Strict.trial_sines (h : P.Strict) (j : Fin m) :
    0 < sin (P.B j.castSucc) ∧ 0 < sin (P.A j.succ) :=
  ⟨sin_pos_of_mem_Ioo (h.trial_angles j).1, sin_pos_of_mem_Ioo (h.trial_angles j).2⟩

theorem Strict.weight_recurrence (h : P.Strict) (j : Fin m) :
    (P j.succ).w = (P j.castSucc).w * sin (P.B j.castSucc) / sin (P.A j.succ) :=
  (eq_div_iff (h.trial_sines j).2.ne').mpr (h.trials j).width.symm

theorem Strict.weight_ratio (h : P.Strict) (j : Fin m) :
    (P j.succ).w / (P j.castSucc).w = sin (P.B j.castSucc) / sin (P.A j.succ) := by
  rw [div_eq_div_iff (h.weight_pos _).ne' (h.trial_sines j).2.ne', mul_comm (sin _)]
  exact (h.trials j).width.symm

theorem Strict.z_trial_right (h : P.Strict) (j : Fin m) :
    P.z j.castSucc.succ = (P j.succ).src.e / sin (P.A j.succ) := by
  rw [z_trial, B, A]
  calc
    _ = (P j.castSucc).w * (P j.castSucc).dst.e /
        ((P j.castSucc).w * sin (P j.castSucc).dst.t) :=
      (mul_div_mul_left _ _ (h.weight_pos _).ne').symm
    _ = _ := by
      rw [(h.trials j).label, (h.trials j).width, mul_div_mul_left _ _ (h.weight_pos _).ne']

theorem Strict.z_bound (h : P.Strict) (i : Fin (m + 2)) : |P.z i| ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp
    | cast j =>
      have hs := (h.trial_sines j).1
      rw [z_trial, abs_div, abs_of_pos hs, div_le_one hs]
      exact (h.faces j.castSucc).finish.label

theorem Strict.src_label (h : P.Strict) (f : Fin (m + 1)) :
    (P f).src.e = P.z f.castSucc * sin (P.A f) := by
  cases f using Fin.cases with
  | zero => rw [Fin.castSucc_zero, z_zero, zero_mul, h.entry.2.1]
  | succ j =>
    rw [Fin.castSucc_succ, h.z_trial_right, div_mul_cancel₀ _ (h.trial_sines j).2.ne']

theorem Strict.dst_label (h : P.Strict) (f : Fin (m + 1)) :
    (P f).dst.e = P.z f.succ * sin (P.B f) := by
  cases f using Fin.lastCases with
  | last => rw [Fin.succ_last, z_last, zero_mul, h.exit.2.1]
  | cast j => rw [z_trial, div_mul_cancel₀ _ (h.trial_sines j).1.ne']

theorem Strict.saturated_iff (h : P.Strict) (j : Fin m) :
    |P.z j.castSucc.succ| = 1 ↔
      (P j.castSucc).dst.IsSaturated ∧ (P j.succ).src.IsSaturated := by
  obtain ⟨hi, hj⟩ := h.trial_sines j
  constructor
  · intro hz
    refine ⟨⟨(h.interior j).1, ?_⟩, (h.interior j).2, ?_⟩
    · rw [h.dst_label, abs_mul, hz, one_mul, abs_of_pos hi]
      rfl
    · rw [h.src_label, Fin.castSucc_succ, abs_mul, hz, one_mul, abs_of_pos hj]
      rfl
  · rintro ⟨⟨_, he⟩, _⟩
    rw [h.dst_label, abs_mul, abs_of_pos hi] at he
    exact mul_right_cancel₀ hi.ne' (he.trans (one_mul _).symm)

theorem residual_eq (P : Pattern m) (z : Fin (m + 2) → ℝ) (f : Fin (m + 1))
    (ha : (P f).src.e = z f.castSucc * sin (P.A f))
    (hb : (P f).dst.e = z f.succ * sin (P.B f)) :
    faceResidual P.A P.B P.p z f = (P f).dst.alpha - (P f).src.alpha := by
  rw [faceResidual, ← ha, ← hb, p, PhysState.alpha, PhysState.alpha]
  ring

theorem Strict.residual_zero (h : P.Strict) (f : Fin (m + 1)) :
    faceResidual P.A P.B P.p P.z f = 0 := by
  rw [P.residual_eq P.z f (h.src_label f) (h.dst_label f), (h.faces f).residual, sub_self]

theorem Strict.direction_mem (h : P.Strict) (i : Fin (m + 2)) : P.φ i ∈ Set.Ioo 0 π := by
  cases i using Fin.cases with
  | zero => rw [φ_zero]; exact (h.directions 0).1
  | succ f => rw [φ_succ]; exact (h.directions f).2

theorem Strict.coeff_pos (h : P.Strict) (i : Fin (m + 2)) : 0 < P.coeff i := by
  cases i using Fin.cases with
  | zero => rw [coeff_zero]; exact h.weight_pos _
  | succ f =>
    cases f using Fin.lastCases with
    | last => rw [Fin.succ_last, coeff_last]; exact h.weight_pos _
    | cast j => rw [coeff_trial]; exact h.jump_pos j

theorem Strict.coeff_sin_pos (h : P.Strict) (i : Fin (m + 2)) :
    0 < P.coeff i * sin (P.φ i) :=
  mul_pos (h.coeff_pos i) (sin_pos_of_mem_Ioo (h.direction_mem i))

theorem sum_coeff (P : Pattern m) : ∑ i, P.coeff i = P.S := by
  rw [sum_with_apices]
  simp only [coeff_zero, coeff_trial, coeff_last, S]

theorem sin_sum (P : Pattern m) : ∑ i, P.coeff i * sin (P.φ i) = P.X := by
  rw [sum_with_apices]
  simp only [coeff_zero, coeff_trial, coeff_last, φ_zero, φ_succ, φ_last, X]

theorem Strict.X_pos (h : P.Strict) : 0 < P.X := by
  rw [← P.sin_sum]
  exact Finset.sum_pos (fun i _ => h.coeff_sin_pos i) Finset.univ_nonempty

theorem Feasible.cos_sum (h : P.Feasible) : ∑ i, P.coeff i * cos (P.φ i) = 0 := by
  rw [sum_with_apices]
  simp only [coeff_zero, coeff_trial, coeff_last, φ_zero, φ_succ, φ_last]
  exact h.balance

theorem Feasible.vector_eq (h : P.Feasible) : vectorSum P.coeff P.φ = (P.X, 0) :=
  Prod.ext P.sin_sum h.cos_sum

theorem Feasible.suffix_eq (h : P.Feasible) (f : Fin (m + 1)) :
    (P f).w * (P f).src.h =
      ∑ i : Fin (m + 2) with f.castSucc < i, P.coeff i * cos (P.φ i) := by
  rw [h.suffix, Finset.sum_filter, Finset.sum_filter, sum_with_apices]
  simp only [Fin.not_lt_zero, ite_false, zero_add, Fin.castSucc_lt_succ_iff,
    Fin.castSucc_lt_last, ite_true, coeff_trial, φ_succ, coeff_last, φ_last]

end Pattern

theorem Attainment.comparison_coords {k : ℕ} {V v : ℝ} {P Q : Pattern (k - 1)}
    {W U : PhysWord} (h : Attainment V k v P W) (hu : Q.moves = U.moves)
    (z : Fin (k - 1 + 2) → ℝ)
    (ha : ∀ f, (Q f).src.e = z f.castSucc * sin (Q.A f))
    (hb : ∀ f, (Q f).dst.e = z f.succ * sin (Q.B f)) :
    Q.D - v * (vectorSum Q.coeff Q.φ).1 -
      (∑ f, (Q f).w * |faceResidual Q.A Q.B Q.p z f|) ≤ 0 := by
  have he (f) := Q.residual_eq z f (ha f) (hb f)
  simp only [vectorSum, Q.sin_sum, he]
  exact h.comparison hu

end

end DelaunayDirect.SaturatedTrials
