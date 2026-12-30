import DelaunayDirect.SaturatedTrials.Reconstruction

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

structure Rates (m : ℕ) where
  start : Fin m → ℝ
  finish : Fin m → ℝ
  p : Fin (m + 1) → ℝ
  initialDir : ℝ

namespace Rates

variable (d : Rates m)

def A : Fin (m + 1) → ℝ := Fin.cons 0 d.start
def B : Fin (m + 1) → ℝ := Fin.snoc d.finish 0

@[simp] theorem A_zero : d.A 0 = 0 := by simp [A]
@[simp] theorem A_succ (j : Fin m) : d.A j.succ = d.start j := by simp [A]
@[simp] theorem B_castSucc (j : Fin m) : d.B j.castSucc = d.finish j := by simp [B]
@[simp] theorem B_last : d.B (Fin.last m) = 0 := by simp [B]

end Rates

private theorem sum_prefix_succ {n : ℕ} (g : Fin n → ℝ) (k : Fin n) :
    (∑ i : Fin n with i.succ ≤ k.succ, g i) =
      (∑ i : Fin n with i.succ ≤ k.castSucc, g i) + g k := by
  simp only [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
  have hs : Finset.univ.filter (fun i => i ≤ k) =
      insert k (Finset.univ.filter (fun i => i < k)) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [hs, Finset.sum_insert (by simp), add_comm]

namespace Pattern

def trialRate (P : Pattern m) (d : Rates m) (j : Fin m) :=
  cos (P.B j.castSucc) * d.B j.castSucc / sin (P.B j.castSucc) -
    cos (P.A j.succ) * d.A j.succ / sin (P.A j.succ)

structure HasRates (P : Pattern m) (q : ℝ → Variables m) (d : Rates m) : Prop where
  base : q 0 = P.coords
  start : ∀ j : Fin m, HasDerivAt (fun t => (q t).A j.succ) (d.start j) 0
  finish : ∀ j : Fin m, HasDerivAt (fun t => (q t).B j.castSucc) (d.finish j) 0
  p : ∀ f, HasDerivAt (fun t => (q t).p f) (d.p f) 0
  initialDir : HasDerivAt (fun t => (q t).initialDir) d.initialDir 0

def affineVariation (P : Pattern m) (d : Rates m) (t : ℝ) : Variables m :=
  (fun j => P.A j.succ + t * d.start j, fun j => P.B j.castSucc + t * d.finish j,
    fun f => P.p f + t * d.p f, P.φ 0 + t * d.initialDir)

theorem hasRates_affineVariation (P : Pattern m) (d : Rates m) :
    P.HasRates (P.affineVariation d) d := by
  have lin (a b : ℝ) : HasDerivAt (fun t => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  refine ⟨?_, ?_, ?_, fun f => lin (P.p f) (d.p f), lin (P.φ 0) d.initialDir⟩
  · simp only [affineVariation, zero_mul, add_zero, coords]
  · intro j
    simp only [Variables.A_succ]
    exact lin _ _
  · intro j
    simp only [Variables.B_castSucc]
    exact lin _ _

namespace HasRates

variable {P : Pattern m} {q : ℝ → Variables m} {d : Rates m}

theorem hasDerivAt (h : P.HasRates q d) :
    HasDerivAt q (d.start, d.finish, d.p, d.initialDir) 0 := by
  have ha : HasDerivAt (fun t => (q t).1) d.start 0 := by
    apply hasFDerivAt_pi'.mpr
    simpa only [Variables.A_succ] using! h.start
  have hb : HasDerivAt (fun t => (q t).2.1) d.finish 0 := by
    apply hasFDerivAt_pi'.mpr
    simpa only [Variables.B_castSucc] using! h.finish
  have hp : HasDerivAt (fun t => (q t).p) d.p 0 := hasFDerivAt_pi'.mpr h.p
  exact ha.hasFDerivAt.prodMk
    (hb.hasFDerivAt.prodMk (hp.hasFDerivAt.prodMk h.initialDir.hasFDerivAt))

theorem tendsto (h : P.HasRates q d) : Tendsto q (𝓝 0) (𝓝 P.coords) := by
  rw [← h.base]
  exact h.hasDerivAt.continuousAt

theorem A (h : P.HasRates q d) (f : Fin (m + 1)) :
    HasDerivAt (fun t => (q t).A f) (d.A f) 0 := by
  cases f using Fin.cases with
  | zero => simp only [Variables.A_zero, Rates.A_zero]; exact hasDerivAt_const _ _
  | succ j => rw [Rates.A_succ]; exact h.start j

theorem B (h : P.HasRates q d) (f : Fin (m + 1)) :
    HasDerivAt (fun t => (q t).B f) (d.B f) 0 := by
  cases f using Fin.lastCases with
  | last => simp only [Variables.B_last, Rates.B_last]; exact hasDerivAt_const _ _
  | cast j => rw [Rates.B_castSucc]; exact h.finish j

theorem sin_A (h : P.HasRates q d) (hp : P.Feasible) (f : Fin (m + 1)) :
    HasDerivAt (fun t => sin ((q t).A f)) (cos (P.A f) * d.A f) 0 := by
  simpa only [h.base, hp.coords_A] using (h.A f).sin

theorem sin_B (h : P.HasRates q d) (hp : P.Feasible) (f : Fin (m + 1)) :
    HasDerivAt (fun t => sin ((q t).B f)) (cos (P.B f) * d.B f) 0 := by
  simpa only [h.base, hp.coords_B] using (h.B f).sin

theorem cos_A (h : P.HasRates q d) (hp : P.Feasible) (f : Fin (m + 1)) :
    HasDerivAt (fun t => cos ((q t).A f)) (-sin (P.A f) * d.A f) 0 := by
  simpa only [h.base, hp.coords_A] using (h.A f).cos

theorem cos_B (h : P.HasRates q d) (hp : P.Feasible) (f : Fin (m + 1)) :
    HasDerivAt (fun t => cos ((q t).B f)) (-sin (P.B f) * d.B f) 0 := by
  simpa only [h.base, hp.coords_B] using (h.B f).cos

theorem weight_succ (h : P.HasRates q d) (hp : P.Strict) (j : Fin m) {r : ℝ}
    (hw : HasDerivAt (fun t => (q t).weight (P 0).w j.castSucc) ((P j.castSucc).w * r) 0) :
    HasDerivAt (fun t => (q t).weight (P 0).w j.succ)
      ((P j.succ).w * (r + P.trialRate d j)) 0 := by
  obtain ⟨hb, ha⟩ := hp.trial_sines j
  have hn : sin ((q 0).A j.succ) ≠ 0 := by rw [h.base, hp.coords_A]; exact ha.ne'
  simp only [Variables.weight_succ]
  refine ((hw.fun_mul (h.sin_B hp.toFeasible j.castSucc)).fun_div
    (h.sin_A hp.toFeasible j.succ) hn).congr_deriv ?_
  rw [h.base, hp.coords_weight, hp.coords_A, hp.coords_B, hp.weight_recurrence j, trialRate]
  field_simp
  ring

theorem weight (h : P.HasRates q d) (hp : P.Strict) (f : Fin (m + 1)) :
    HasDerivAt (fun t => (q t).weight (P 0).w f)
      ((P f).w * ∑ j : Fin m with j.succ ≤ f, P.trialRate d j) 0 := by
  induction f using Fin.induction with
  | zero =>
    simp only [Variables.weight_zero, ← Fin.castSucc_lt_iff_succ_le, Fin.not_lt_zero,
      Finset.filter_false, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const _ _
  | succ j ih =>
    rw [sum_prefix_succ]
    exact h.weight_succ hp j ih

theorem dir (h : P.HasRates q d) (i : Fin (m + 2)) :
    HasDerivAt (fun t => (q t).dir i)
      (d.initialDir + ∑ f : Fin (m + 1) with f.castSucc < i, d.p f) 0 := by
  induction i using Fin.induction with
  | zero =>
    simp only [Variables.dir_zero, Fin.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      add_zero]
    exact h.initialDir
  | succ f ih =>
    simp only [Variables.dir_succ, Fin.castSucc_lt_iff_succ_le, sum_prefix_succ,
      ← add_assoc] at ih ⊢
    exact ih.fun_add (h.p f)

end HasRates

end Pattern

end

end DelaunayDirect.SaturatedTrials
