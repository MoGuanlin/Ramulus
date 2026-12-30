import DelaunayDirect.SaturatedTrials.LocalCoordinates

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

theorem continuous_vectorSum {n : ℕ} :
    Continuous (fun a : (Fin n → ℝ) × (Fin n → ℝ) => vectorSum a.1 a.2) := by
  unfold vectorSum
  fun_prop

abbrev Variables (m : ℕ) :=
  (Fin m → ℝ) × (Fin m → ℝ) × (Fin (m + 1) → ℝ) × ℝ

namespace Variables

variable (q : Variables m)

def A : Fin (m + 1) → ℝ := Fin.cons π q.1
def B : Fin (m + 1) → ℝ := Fin.snoc q.2.1 0
def p : Fin (m + 1) → ℝ := q.2.2.1
def initialDir : ℝ := q.2.2.2

@[simp] theorem A_zero : q.A 0 = π := by simp [A]
@[simp] theorem A_succ (j : Fin m) : q.A j.succ = q.1 j := by simp [A]
@[simp] theorem B_castSucc (j : Fin m) : q.B j.castSucc = q.2.1 j := by simp [B]
@[simp] theorem B_last : q.B (Fin.last m) = 0 := by simp [B]

def weight (w₀ : ℝ) : Fin (m + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) w₀
    (fun j w => w * sin (q.B j.castSucc) / sin (q.A j.succ))

@[simp] theorem weight_zero (w₀ : ℝ) : q.weight w₀ 0 = w₀ := by simp [weight]

theorem weight_succ (w₀ : ℝ) (j : Fin m) :
    q.weight w₀ j.succ = q.weight w₀ j.castSucc * sin (q.B j.castSucc) / sin (q.A j.succ) :=
  Fin.induction_succ ..

theorem width (w₀ : ℝ) (j : Fin m) (ha : sin (q.A j.succ) ≠ 0) :
    q.weight w₀ j.castSucc * sin (q.B j.castSucc) =
      q.weight w₀ j.succ * sin (q.A j.succ) :=
  ((eq_div_iff ha).mp (q.weight_succ w₀ j)).symm

theorem weight_eq (w : Fin (m + 1) → ℝ)
    (hw : ∀ j : Fin m, w j.succ = w j.castSucc * sin (q.B j.castSucc) / sin (q.A j.succ)) :
    q.weight (w 0) = w := by
  funext f
  induction f using Fin.induction with
  | zero => rw [weight_zero]
  | succ j ih => rw [weight_succ, ih, ← hw j]

def dir : Fin (m + 2) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) q.initialDir (fun f ψ => ψ + q.p f)

@[simp] theorem dir_zero : q.dir 0 = q.initialDir := by simp [dir]

theorem dir_succ (f : Fin (m + 1)) : q.dir f.succ = q.dir f.castSucc + q.p f :=
  Fin.induction_succ ..

theorem turn (f : Fin (m + 1)) : q.dir f.succ - q.dir f.castSucc = q.p f := by
  rw [dir_succ, add_sub_cancel_left]

theorem dir_eq (φ : Fin (m + 2) → ℝ) (h₀ : φ 0 = q.initialDir)
    (hp : ∀ f : Fin (m + 1), φ f.succ - φ f.castSucc = q.p f) : q.dir = φ := by
  funext i
  induction i using Fin.induction with
  | zero => rw [dir_zero, h₀]
  | succ f ih => rw [dir_succ, ih, ← sub_eq_iff_eq_add'.mp (hp f)]

def coeff (w₀ : ℝ) := coefficients q.A q.B (q.weight w₀)

@[simp] theorem coeff_zero (w₀ : ℝ) : q.coeff w₀ 0 = w₀ := by
  simp [coeff, coefficients]

theorem coeff_trial (w₀ : ℝ) (j : Fin m) :
    q.coeff w₀ j.castSucc.succ = q.weight w₀ j.castSucc * cos (q.B j.castSucc) -
      q.weight w₀ j.succ * cos (q.A j.succ) := by
  rw [coeff, coefficients, withApices_trial]

@[simp] theorem coeff_last (w₀ : ℝ) :
    q.coeff w₀ (Fin.last (m + 1)) = q.weight w₀ (Fin.last m) := by
  simp [coeff, coefficients]

def vector (w₀ : ℝ) := vectorSum (q.coeff w₀) q.dir

theorem continuous_A (f : Fin (m + 1)) : Continuous (fun r : Variables m => r.A f) := by
  cases f using Fin.cases with
  | zero => simp only [A_zero]; exact continuous_const
  | succ j => simp only [A_succ]; fun_prop

theorem continuous_B (f : Fin (m + 1)) : Continuous (fun r : Variables m => r.B f) := by
  cases f using Fin.lastCases with
  | last => simp only [B_last]; exact continuous_const
  | cast j => simp only [B_castSucc]; fun_prop

theorem continuous_p (f : Fin (m + 1)) : Continuous (fun r : Variables m => r.p f) := by
  unfold p
  fun_prop

theorem continuous_dir (i : Fin (m + 2)) : Continuous (fun r : Variables m => r.dir i) := by
  induction i using Fin.induction with
  | zero => simp only [dir_zero, initialDir]; fun_prop
  | succ f ih =>
    simp only [dir_succ]
    exact ih.add (continuous_p f)

variable (w₀ : ℝ) (ha : ∀ j : Fin m, sin (q.A j.succ) ≠ 0)
include ha

theorem continuousAt_weight (f : Fin (m + 1)) :
    ContinuousAt (fun r : Variables m => r.weight w₀ f) q := by
  induction f using Fin.induction with
  | zero => simp only [weight_zero]; exact continuousAt_const
  | succ j ih =>
    simp only [weight_succ]
    exact (ih.mul (continuous_sin.comp (continuous_B j.castSucc)).continuousAt).div₀
      (continuous_sin.comp (continuous_A j.succ)).continuousAt (ha j)

theorem continuousAt_coeff (i : Fin (m + 2)) :
    ContinuousAt (fun r : Variables m => r.coeff w₀ i) q := by
  have hw := q.continuousAt_weight w₀ ha
  cases i using Fin.cases with
  | zero => simp only [coeff_zero]; exact continuousAt_const
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp only [Fin.succ_last, coeff_last]; exact hw _
    | cast j =>
      simp only [coeff_trial]
      exact ((hw _).mul (continuous_cos.comp (continuous_B j.castSucc)).continuousAt).sub
        ((hw _).mul (continuous_cos.comp (continuous_A j.succ)).continuousAt)

theorem continuousAt_vector : ContinuousAt (fun r : Variables m => r.vector w₀) q := by
  have hc : ContinuousAt (fun r : Variables m => r.coeff w₀) q :=
    continuousAt_pi.mpr (q.continuousAt_coeff w₀ ha)
  have hd : Continuous (dir (m := m)) := continuous_pi continuous_dir
  have hv := (continuous_vectorSum (n := m + 2)).continuousAt.comp (hc.prodMk hd.continuousAt)
  exact hv

end Variables

namespace Pattern

def coords (P : Pattern m) : Variables m :=
  (fun j => P.A j.succ, fun j => P.B j.castSucc, P.p, P.φ 0)

variable {P : Pattern m}

theorem Feasible.coords_A (h : P.Feasible) : P.coords.A = P.A := by
  funext f
  cases f using Fin.cases with
  | zero => rw [Variables.A_zero, h.apex_angles.1]
  | succ j => rw [Variables.A_succ]; rfl

theorem Feasible.coords_B (h : P.Feasible) : P.coords.B = P.B := by
  funext f
  cases f using Fin.lastCases with
  | last => rw [Variables.B_last, h.apex_angles.2]
  | cast j => rw [Variables.B_castSucc]; rfl

@[simp] theorem coords_p (P : Pattern m) : P.coords.p = P.p := rfl

theorem Feasible.coords_dir (h : P.Feasible) : P.coords.dir = P.φ :=
  P.coords.dir_eq P.φ rfl h.turn

theorem Strict.coords_weight (h : P.Strict) :
    P.coords.weight (P 0).w = fun f => (P f).w := by
  apply P.coords.weight_eq (fun f => (P f).w)
  rw [h.coords_A, h.coords_B]
  exact h.weight_recurrence

theorem Strict.coords_coeff (h : P.Strict) : P.coords.coeff (P 0).w = P.coeff := by
  rw [Variables.coeff, h.coords_A, h.coords_B, h.coords_weight]
  rfl

theorem Strict.coords_vector (h : P.Strict) : P.coords.vector (P 0).w = (P.X, 0) := by
  rw [Variables.vector, h.coords_coeff, h.coords_dir, h.vector_eq]

theorem Strict.coords_sine_ne (h : P.Strict) (j : Fin m) : sin (P.coords.A j.succ) ≠ 0 := by
  rw [h.coords_A]
  exact (h.trial_sines j).2.ne'

theorem Strict.continuousAt_vector (h : P.Strict) :
    ContinuousAt (fun q : Variables m => q.vector (P 0).w) P.coords :=
  P.coords.continuousAt_vector _ h.coords_sine_ne

theorem Strict.eventually_X_pos (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, 0 < (q.vector (P 0).w).1 := by
  apply continuousAt_const.eventually_lt h.continuousAt_vector.fst
  rw [h.coords_vector]
  exact h.X_pos

theorem Strict.eventually_weight_pos (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ f, 0 < q.weight (P 0).w f := by
  refine eventually_all.mpr fun f => continuousAt_const.eventually_lt
    (P.coords.continuousAt_weight (P 0).w h.coords_sine_ne f) ?_
  rw [h.coords_weight]
  exact h.weight_pos f

theorem Strict.eventually_coeff_pos (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ i, 0 < q.coeff (P 0).w i := by
  refine eventually_all.mpr fun i => continuousAt_const.eventually_lt
    (P.coords.continuousAt_coeff (P 0).w h.coords_sine_ne i) ?_
  rw [h.coords_coeff]
  exact h.coeff_pos i

theorem Strict.eventually_trial_sines (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ j : Fin m, 0 < sin (q.B j.castSucc) ∧ 0 < sin (q.A j.succ) := by
  refine eventually_all.mpr fun j => ?_
  have hs := h.trial_sines j
  rw [← h.coords_B, ← h.coords_A] at hs
  exact (continuousAt_const.eventually_lt
    (continuous_sin.comp (Variables.continuous_B j.castSucc)).continuousAt hs.1).and
    (continuousAt_const.eventually_lt
      (continuous_sin.comp (Variables.continuous_A j.succ)).continuousAt hs.2)

theorem Strict.eventually_width (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ j : Fin m,
      0 < q.weight (P 0).w j.castSucc * sin (q.B j.castSucc) ∧
      q.weight (P 0).w j.castSucc * sin (q.B j.castSucc) =
        q.weight (P 0).w j.succ * sin (q.A j.succ) := by
  filter_upwards [h.eventually_weight_pos, h.eventually_trial_sines] with q hw hs j
  exact ⟨mul_pos (hw _) (hs j).1, q.width _ j (hs j).2.ne'⟩

end Pattern

end

end DelaunayDirect.SaturatedTrials
