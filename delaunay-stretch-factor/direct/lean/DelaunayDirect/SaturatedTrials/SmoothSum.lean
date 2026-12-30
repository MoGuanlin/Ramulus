import DelaunayDirect.SaturatedTrials.Variations

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

def Q (v ψ : ℝ) := v * sin ψ

def faceTerm (v A B ψ ψ' : ℝ) :=
  A - B + Q v ψ * cos A - Q v ψ' * cos B

theorem collect_cosines (A B w : Fin (m + 1) → ℝ) (ha : A 0 = π)
    (hb : B (Fin.last m) = 0) (g : Fin (m + 2) → ℝ) :
    (∑ f, w f * cos (A f) * g f.castSucc) - (∑ f, w f * cos (B f) * g f.succ) =
      -(∑ i, coefficients A B w i * g i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun f => w f * cos (B f) * g f.succ)]
  conv_rhs => rw [sum_with_apices]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, ha, hb, cos_pi, cos_zero,
    coefficients, withApices_zero, withApices_trial, withApices_last, sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem sum_faceTerm (A B w : Fin (m + 1) → ℝ) (φ : Fin (m + 2) → ℝ)
    (ha : A 0 = π) (hb : B (Fin.last m) = 0) (v : ℝ) :
    (∑ f, w f * faceTerm v (A f) (B f) (φ f.castSucc) (φ f.succ)) =
      (∑ f, w f * (A f - B f)) - v * ∑ i, coefficients A B w i * sin (φ i) := by
  calc
    _ = (∑ f, w f * (A f - B f)) +
        ((∑ f, w f * cos (A f) * Q v (φ f.castSucc)) -
         (∑ f, w f * cos (B f) * Q v (φ f.succ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      unfold faceTerm
      ring
    _ = _ := by
      rw [collect_cosines A B w ha hb (fun i => Q v (φ i)), ← sub_eq_add_neg]
      simp only [Q, Finset.mul_sum, mul_left_comm v]

namespace Variables

def b (q : Variables m) (w₀ v : ℝ) (f : Fin (m + 1)) :=
  faceTerm v (q.A f) (q.B f) (q.φ w₀ f.castSucc) (q.φ w₀ f.succ)

theorem Balanced.sum_b {q : Variables m} {w₀ : ℝ} (h : q.Balanced w₀) (v : ℝ) :
    (∑ f, q.weight w₀ f * q.b w₀ v f) = q.smoothPart w₀ v := by
  have hx : ∑ i, q.coeff w₀ i * sin (q.φ w₀ i) = q.X w₀ := congrArg Prod.fst h.vector_eq
  rw [smoothPart, ← hx]
  exact sum_faceTerm q.A q.B (q.weight w₀) (q.φ w₀) q.A_zero q.B_last v

end Variables

namespace Pattern

def b (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) :=
  faceTerm v (P.A f) (P.B f) (P.φ f.castSucc) (P.φ f.succ)

def H (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) := v * (P f).src.h

variable {P : Pattern m}

theorem Feasible.weight_mul_H (h : P.Feasible) (v : ℝ) (f : Fin (m + 1)) :
    (P f).w * P.H v f = v * ∑ i with f.castSucc < i, P.coeff i * cos (P.φ i) := by
  rw [H, mul_left_comm, h.suffix_eq]

theorem Strict.coords_b (h : P.Strict) (v : ℝ) : P.coords.b (P 0).w v = P.b v := by
  funext f
  rw [Variables.b, h.coords_A, h.coords_B, h.coords_φ]
  rfl

theorem Strict.eventually_sum_b (h : P.Strict) (v : ℝ) :
    (fun q : Variables m => ∑ f, q.weight (P 0).w f * q.b (P 0).w v f) =ᶠ[𝓝 P.coords]
      fun q => q.smoothPart (P 0).w v := by
  filter_upwards [h.eventually_balanced] with q hq
  exact hq.sum_b v

end Pattern

theorem Attainment.sum_b_zero {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}
    (h : Attainment V k v P W) : (∑ f, (P f).w * P.b v f) = 0 := by
  simpa only [h.strict.coords_weight, h.strict.coords_b, h.smoothPart_zero] using
    (h.strict.eventually_sum_b v).eq_of_nhds

namespace Pattern

def trialWidth (P : Pattern m) (j : Fin m) := (P j.castSucc).w * sin (P.B j.castSucc)

theorem Feasible.trialWidth_eq {P : Pattern m} (h : P.Feasible) (j : Fin m) :
    P.trialWidth j = (P j.succ).w * sin (P.A j.succ) :=
  (h.trials j).width

theorem Strict.trialWidth_pos {P : Pattern m} (h : P.Strict) (j : Fin m) :
    0 < P.trialWidth j := h.width_pos j

def suffixP (P : Pattern m) (v : ℝ) : Fin (m + 2) → ℝ :=
  withApices 0 (fun j : Fin m =>
    (∑ f with j.succ ≤ f, (P f).w * P.b v f) / P.trialWidth j) 0

@[simp] theorem suffixP_zero (P : Pattern m) (v : ℝ) : P.suffixP v 0 = 0 := by
  rw [suffixP, withApices_zero]

@[simp] theorem suffixP_last (P : Pattern m) (v : ℝ) :
    P.suffixP v (Fin.last (m + 1)) = 0 := by
  rw [suffixP, withApices_last]

variable {P : Pattern m}

theorem Strict.width_mul_suffixP (h : P.Strict) (v : ℝ) (j : Fin m) :
    P.trialWidth j * P.suffixP v j.castSucc.succ =
      ∑ f with j.succ ≤ f, (P f).w * P.b v f := by
  rw [suffixP, withApices_trial, mul_div_cancel₀ _ (h.trialWidth_pos j).ne']

theorem Strict.suffix_after (h : P.Strict) (v : ℝ) (f : Fin (m + 1)) :
    (P f).w * sin (P.B f) * P.suffixP v f.succ =
      ∑ g with f < g, (P g).w * P.b v g := by
  cases f using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, suffixP_last, mul_zero,
      Finset.filter_false_of_mem (fun i _ => not_lt.mpr (Fin.le_last i)), Finset.sum_empty]
  | cast j =>
    simp only [Fin.castSucc_lt_iff_succ_le]
    exact h.width_mul_suffixP v j

theorem Strict.suffix_before (h : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0)
    (f : Fin (m + 1)) :
    (P f).w * sin (P.A f) * P.suffixP v f.castSucc =
      ∑ g with f ≤ g, (P g).w * P.b v g := by
  cases f using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, suffixP_zero, mul_zero, Fin.zero_le, Finset.filter_true, ht]
  | succ j =>
    rw [Fin.castSucc_succ, ← h.trialWidth_eq j, h.width_mul_suffixP]

theorem Strict.suffix_recurrence (h : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0)
    (f : Fin (m + 1)) :
    sin (P.A f) * P.suffixP v f.castSucc = P.b v f + sin (P.B f) * P.suffixP v f.succ := by
  apply mul_left_cancel₀ (h.weight_pos f).ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc (P f).w (sin (P.B f)), h.suffix_before ht f,
    h.suffix_after v f, sum_from_eq]

end Pattern

theorem Attainment.suffix_recurrence {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}
    (h : Attainment V k v P W) (f : Fin (k - 1 + 1)) :
    sin (P.A f) * P.suffixP v f.castSucc =
      P.A f - P.B f + Q v (P.φ f.castSucc) * cos (P.A f) -
        Q v (P.φ f.succ) * cos (P.B f) + sin (P.B f) * P.suffixP v f.succ :=
  h.strict.suffix_recurrence h.sum_b_zero f

end

end DelaunayDirect.SaturatedTrials
