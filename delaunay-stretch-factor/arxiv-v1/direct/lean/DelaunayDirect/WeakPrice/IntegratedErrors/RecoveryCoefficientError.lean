module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryDataComparison
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryDensity

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open MeasureTheory

variable {n : ℕ}

namespace Grid

theorem integral_abs_sub_mean_edgeLaw_le (i : Fin n) :
    ∫ x, |x - (∫ y, y ∂edgeLaw i)| ∂edgeLaw i ≤ 1 / (2 * Real.sqrt (n + 2 : ℝ)) := by
  have hi := memLp_id_edgeLaw i 2
  have hv := variance_edgeLaw_le i
  rw [ProbabilityTheory.variance_eq_integral hi.aemeasurable] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (sq_integral_abs_le_integral_sq (hi.sub (memLp_const (∫ y, y ∂edgeLaw i)))).trans hv

theorem integral_abs_sub_unitCenter_edgeLaw_le (i : Fin n) :
    ∫ x, |x - unitCenter i| ∂edgeLaw i ≤ 1 / Real.sqrt n := by
  let a := ∫ x, x ∂edgeLaw i
  have hi (b : ℝ) : Integrable (fun x => |x - b|) (edgeLaw i) :=
    (((memLp_id_edgeLaw i 2).integrable one_le_two).sub (integrable_const b)).abs
  have hn := i.pos
  calc
    _ ≤ ∫ x, |x - a| + |a - unitCenter i| ∂edgeLaw i :=
      integral_mono (hi _) ((hi a).add (integrable_const _)) (fun x => abs_sub_le x a _)
    _ ≤ 1 / (2 * Real.sqrt (n + 2 : ℝ)) + 1 / (2 * (n : ℝ)) := by
      rw [integral_add (hi a) (integrable_const _), integral_const, probReal_univ, one_smul]
      exact add_le_add (integral_abs_sub_mean_edgeLaw_le i)
        (abs_integral_id_edgeLaw_sub_unitCenter_le i)
    _ ≤ 1 / (2 * Real.sqrt n) + 1 / (2 * Real.sqrt n) := by
      refine add_le_add (one_div_le_one_div_of_le (by positivity) ?_)
        (one_div_le_one_div_of_le (by positivity) ?_)
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_two))
          zero_le_two
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr (Nat.one_le_cast.mpr hn)))
          zero_le_two
    _ = _ := by ring

theorem edgeAverage_abs_sub_cellCenter_le (C : Cell n) :
    edgeAverage (fun P => |P.1 - (cellCenter C).1|) C ≤ 2 / Real.sqrt n ∧
    edgeAverage (fun P => |P.2.1 - (cellCenter C).2.1|) C ≤ 2 / Real.sqrt n ∧
    edgeAverage (fun P => |P.2.2 - (cellCenter C).2.2|) C ≤ 2 / Real.sqrt n := by
  have unit (i : Fin n) : ∫ x, |x - unitCenter i| ∂edgeLaw i ≤ 2 / Real.sqrt n :=
    (integral_abs_sub_unitCenter_edgeLaw_le i).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _))
  simp only [edgeAverage, edgeProduct, physicalParams, cellCenter, sub_sub_sub_cancel_right,
    ← mul_sub, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [integral_fun_fst (fun t => |t - unitCenter C.1|), integral_const_mul,
    integral_fun_snd (fun q : ℝ × ℝ => |q.1 - unitCenter C.2.1|),
    integral_fun_fst (fun y => |y - unitCenter C.2.1|),
    integral_fun_snd (fun q : ℝ × ℝ => |q.2 - unitCenter C.2.2|),
    integral_fun_snd (fun z => |z - unitCenter C.2.2|)]
  simp only [probReal_univ, one_smul]
  refine ⟨unit _, ?_, unit _⟩
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (integral_abs_sub_unitCenter_edgeLaw_le _) zero_le_two

theorem abs_edgeAverage_sub_le_of_displacement (C : Cell n) {F G : Params → ℝ}
    (hF : Integrable (fun u => F (physicalParams u)) (edgeProduct C))
    (hG : Integrable (fun u => G (physicalParams u)) (edgeProduct C))
    (h : ∀ P ∈ Q, |F P - G P| ≤ 36 * |P.1 - (cellCenter C).1| +
      |P.2.1 - (cellCenter C).2.1| + 6 * |P.2.2 - (cellCenter C).2.2|) :
    |edgeAverage F C - edgeAverage G C| ≤ 2 * (36 + 1 + 6) / Real.sqrt n := by
  let T := fun P : Params => |P.1 - (cellCenter C).1|
  let K := fun P : Params => |P.2.1 - (cellCenter C).2.1|
  let Z := fun P : Params => |P.2.2 - (cellCenter C).2.2|
  have hQ := ae_physicalParams_mem_Q_edgeProduct C
  have ht := integrable_physicalParams hQ (f := T) (by unfold T; fun_prop)
  have hk := integrable_physicalParams hQ (f := K) (by unfold K; fun_prop)
  have hz := integrable_physicalParams hQ (f := Z) (by unfold Z; fun_prop)
  have htk := (ht.const_mul 36).fun_add hk
  rw [edgeAverage, edgeAverage, ← integral_sub hF hG]
  calc
    _ ≤ ∫ u, 36 * T (physicalParams u) + K (physicalParams u) + 6 * Z (physicalParams u)
        ∂edgeProduct C := by
      refine abs_integral_le_integral_abs.trans
        (integral_mono_ae (hF.sub hG).abs (htk.add (hz.const_mul 6)) ?_)
      exact hQ.mono fun _ hu => h _ hu
    _ = 36 * edgeAverage T C + edgeAverage K C + 6 * edgeAverage Z C := by
      rw [integral_add htk (hz.const_mul 6), integral_add (ht.const_mul 36) hk,
        integral_const_mul, integral_const_mul]
      rfl
    _ ≤ 36 * (2 / Real.sqrt n) + 2 / Real.sqrt n + 6 * (2 / Real.sqrt n) := by
      obtain ⟨ht', hk', hz'⟩ := edgeAverage_abs_sub_cellCenter_le C
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht' (by norm_num)) hk')
        (mul_le_mul_of_nonneg_left hz' (by norm_num))
    _ = _ := by ring

end Grid

open Grid

namespace IsWeakReading

variable {f : Params → ℝ} {V : ℝ} {v : ℝ × ℝ}

theorem abs_edgeAverage_weightedH_sub_readingH_le (hf : IsWeakReading f V) (C : Cell n)
    (hv : v ∈ upperSemicircle) :
    let g := recoveryReading f
    let G := fun P : Params =>
      weightedH v (cellCenter C) (g P) (w P.1 * dt g P) (dk g P) (dz g P) V
    |edgeAverage G C - edgeAverage (readingH v f V) C| ≤ 200 / Real.sqrt n := by
  have hg := hf.isWeakReading_recoveryReading
  dsimp only
  rw [← edgeAverage_readingH_recoveryReading C v f V]
  refine (abs_edgeAverage_sub_le_of_displacement C (hf.edgeAverage_weightedH C v (cellCenter C)).1
    (hg.integrable_readingH_edgeProduct C v) ?_).trans
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  intro P hP
  obtain ⟨-, hK, hZ⟩ := hg.line_partial_bounds hP
  rw [abs_sub_comm]
  exact abs_weightedH_sub_le hv hP (cellCenter C) hf.price (hg.toReadingLaws.abs_le_two hP)
    hK hZ (w P.1 * dt (recoveryReading f) P)

theorem abs_H_recoveryNodes_sub_edgeAverage_readingH_le (hf : IsWeakReading f V)
    (C : Cell n) (a : Corner) (b d e : EdgeChoice) (hv : v ∈ upperSemicircle) :
    |H v (cellCenter C) (recoveryNodes f (corner C a)) (cellT (recoveryNodes f) C b)
        (cellK (recoveryNodes f) C d) (cellZ (recoveryNodes f) C e) V -
      edgeAverage (readingH v f V) C| ≤
        18 * cellLawVariation C + cellAngularError f C + 200 / Real.sqrt n :=
  (abs_sub_le _ _ _).trans (add_le_add (hf.abs_H_recoveryNodes_sub_edgeAverage_le C a b d e hv)
    (hf.abs_edgeAverage_weightedH_sub_readingH_le C hv))

theorem H_recoveryNodes_le (hf : IsWeakReading f V) (C : Cell n) (a : Corner)
    (b d e : EdgeChoice) (hv : v ∈ upperSemicircle) :
    H v (cellCenter C) (recoveryNodes f (corner C a)) (cellT (recoveryNodes f) C b)
      (cellK (recoveryNodes f) C d) (cellZ (recoveryNodes f) C e) V ≤
        18 * cellLawVariation C + cellAngularError f C + 200 / Real.sqrt n := by
  have h := hf.abs_H_recoveryNodes_sub_edgeAverage_readingH_le C a b d e hv
  exact (sub_le_iff_le_add.mp (le_of_abs_le h)).trans (add_le_of_nonpos_right
    (hf.edgeAverage_H_nonpos C hv))

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
