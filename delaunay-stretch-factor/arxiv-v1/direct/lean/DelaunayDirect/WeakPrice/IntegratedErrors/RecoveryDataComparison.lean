module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryVariation

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory Grid

variable {n : ℕ} {f : Params → ℝ} {V : ℝ}

namespace IsWeakReading

theorem abs_recoveryNodes_sub_edgeAverage_le (hf : IsWeakReading f V) (C : Cell n) (a : Corner) :
    |recoveryNodes f (corner C a) - edgeAverage (recoveryReading f) C| ≤
      2 * cellLawVariation C :=
  abs_integral_sub_edgeAverage_le C (ae_physicalParams_mem_Q_nodeProduct C.1.pos (corner C a))
    (tvDist_nodeProduct_edgeProduct_le C a) (hf.integrable_recoveryReading_nodeProduct C.1.pos _)
    (hf.integrable_recoveryReading_edgeProduct C)
    (fun _ hP => hf.isWeakReading_recoveryReading.toReadingLaws.abs_le_two hP)

theorem abs_cellK_sub_edgeAverage_le (hf : IsWeakReading f V) (C : Cell n) (d : EdgeChoice) :
    |cellK (recoveryNodes f) C d - edgeAverage (dk (recoveryReading f)) C| ≤
      2 * cellLawVariation C := by
  rw [hf.cellK_recoveryNodes]
  refine abs_integral_sub_edgeAverage_le C (ae_physicalParams_mem_Q_kEdgeProduct _ _ _)
    (tvDist_kEdgeProduct_edgeProduct_le C d) (hf.integrable_dk_kEdgeProduct _ _ _)
    (hf.integrable_dk_edgeProduct C) fun P hP => ?_
  have hk := hf.isWeakReading_recoveryReading.toReadingLaws.dk_mem hP
  rw [abs_of_nonneg hk.1]
  exact hk.2.trans one_le_two

theorem abs_cellZ_sub_edgeAverage_le (hf : IsWeakReading f V) (C : Cell n) (e : EdgeChoice) :
    |cellZ (recoveryNodes f) C e - edgeAverage (dz (recoveryReading f)) C| ≤
      2 * cellLawVariation C := by
  rw [hf.cellZ_recoveryNodes]
  exact abs_integral_sub_edgeAverage_le C (ae_physicalParams_mem_Q_zEdgeProduct _ _ _)
    (tvDist_zEdgeProduct_edgeProduct_le C e) (hf.integrable_dz_zEdgeProduct _ _ _)
    (hf.integrable_dz_edgeProduct C) (fun _ hP =>
      (hf.isWeakReading_recoveryReading.line_partial_bounds hP).2.2)

end IsWeakReading

namespace Grid

def angularErrorIntegrand (f : Params → ℝ) (i : Fin n) (P : Params) : ℝ :=
  |w (unitCenter i) - w P.1| * dt (recoveryReading f) P

def edgeAngularError (f : Params → ℝ) (C : Cell n) (b : EdgeChoice) : ℝ :=
  ∫ u, angularErrorIntegrand f C.1 (physicalParams u)
    ∂tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)

def cellAngularError (f : Params → ℝ) (C : Cell n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (edgeAngularError f C)

theorem edgeAngularError_le_cellAngularError (f : Params → ℝ) (C : Cell n) (b : EdgeChoice) :
    edgeAngularError f C b ≤ cellAngularError f C :=
  Finset.le_sup' (edgeAngularError f C) (Finset.mem_univ b)

end Grid

namespace IsWeakReading

theorem angularErrorIntegrand_eq_abs (hf : IsWeakReading f V) (i : Fin n) {P : Params}
    (hP : P ∈ Q) :
    angularErrorIntegrand f i P =
      |w (unitCenter i) * dt (recoveryReading f) P - w P.1 * dt (recoveryReading f) P| := by
  rw [angularErrorIntegrand, ← sub_mul, abs_mul,
    abs_of_nonneg (hf.isWeakReading_recoveryReading.dt_nonneg hP.2 P.1)]

theorem angularErrorIntegrand_nonneg (hf : IsWeakReading f V) (i : Fin n) {P : Params}
    (hP : P ∈ Q) : 0 ≤ angularErrorIntegrand f i P :=
  mul_nonneg (abs_nonneg _) (hf.isWeakReading_recoveryReading.dt_nonneg hP.2 P.1)

theorem integrable_angularErrorIntegrand (hf : IsWeakReading f V) (i : Fin n)
    (j h : Fin (n + 1)) :
    Integrable (fun u => angularErrorIntegrand f i (physicalParams u)) (tEdgeProduct i j h) := by
  have hQ := ae_physicalParams_mem_Q_tEdgeProduct i j h
  have ht := (hf.integrable_dt_tEdgeProduct i j h).const_mul (w (unitCenter i))
  exact (ht.sub (hf.integrable_weighted_dt_physicalParams hQ)).abs.congr
    (hQ.mono fun _ hu => (hf.angularErrorIntegrand_eq_abs i hu).symm)

theorem edgeAngularError_eq_integral (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    edgeAngularError f C b =
      ∫ q, ∫ t, angularErrorIntegrand f C.1 (t, 2 * q.1 - 1, q.2) ∂edgeLaw C.1
        ∂(nodeLaw (endpoint C.2.1 b.1)).prod (nodeLaw (endpoint C.2.2 b.2)) :=
  integral_prod_symm _ (hf.integrable_angularErrorIntegrand C.1 _ _)

theorem edgeAngularError_nonneg (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    0 ≤ edgeAngularError f C b := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_physicalParams_mem_Q_tEdgeProduct C.1
    (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)] with u hu
  exact hf.angularErrorIntegrand_nonneg C.1 hu

theorem cellAngularError_nonneg (hf : IsWeakReading f V) (C : Cell n) :
    0 ≤ cellAngularError f C :=
  (hf.edgeAngularError_nonneg C (false, false)).trans (edgeAngularError_le_cellAngularError f C _)

theorem cellAngularError_le_sum (hf : IsWeakReading f V) (C : Cell n) :
    cellAngularError f C ≤ ∑ b, edgeAngularError f C b :=
  Finset.sup'_le _ _ fun _ hb =>
    Finset.single_le_sum (fun d _ => hf.edgeAngularError_nonneg C d) hb

theorem abs_weighted_cellT_sub_integral_le (hf : IsWeakReading f V) (C : Cell n)
    (b : EdgeChoice) :
    |w (cellCenter C).1 * cellT (recoveryNodes f) C b -
      ∫ u, w (physicalParams u).1 * dt (recoveryReading f) (physicalParams u)
        ∂tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)| ≤ edgeAngularError f C b := by
  have hQ := ae_physicalParams_mem_Q_tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)
  rw [hf.cellT_recoveryNodes, ← integral_const_mul, ← integral_sub
    ((hf.integrable_dt_tEdgeProduct _ _ _).const_mul _) (hf.integrable_weighted_dt_physicalParams hQ)]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
  exact hQ.mono fun _ hu => (hf.angularErrorIntegrand_eq_abs C.1 hu).symm

theorem abs_weighted_cellT_sub_edgeAverage_le (hf : IsWeakReading f V) (C : Cell n)
    (b : EdgeChoice) :
    |w (cellCenter C).1 * cellT (recoveryNodes f) C b -
      edgeAverage (fun P => w P.1 * dt (recoveryReading f) P) C| ≤
        cellAngularError f C + 8 * cellLawVariation C := by
  have hQ := ae_physicalParams_mem_Q_tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)
  have hm := (hf.abs_weighted_cellT_sub_integral_le C b).trans
    (edgeAngularError_le_cellAngularError f C b)
  refine (abs_sub_le _ _ _).trans (add_le_add hm ?_)
  refine abs_integral_sub_edgeAverage_le C (g := fun P => w P.1 * dt (recoveryReading f) P)
    hQ (tvDist_tEdgeProduct_edgeProduct_le C b)
    (hf.integrable_weighted_dt_physicalParams hQ) (hf.integrable_weighted_dt_edgeProduct C)
    fun P hP => ?_
  have ht := (hf.isWeakReading_recoveryReading.line_partial_bounds hP).1
  rw [abs_of_nonneg ht.1]
  exact ht.2

end IsWeakReading

theorem abs_weightedH_sub_data_le {v : ℝ × ℝ} {P : Params} (hv : v ∈ upperSemicircle)
    (hP : P ∈ Q) (F W K Z F' W' K' Z' V : ℝ) :
    |weightedH v P F W K Z V - weightedH v P F' W' K' Z' V| ≤
      |F - F'| + |W - W'| + 2 * |K - K'| + 2 * |Z - Z'| := by
  obtain ⟨hv₁, hv₂⟩ := upperSemicircle_bounds hv
  have hw : |v.2| ≤ 1 := (abs_of_nonneg hv₂.1).le.trans hv₂.2
  have hz : |P.2.2| ≤ 1 := (abs_of_nonneg hP.2.2.1).le.trans hP.2.2.2
  have prod {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
  have diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x - y| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add hx hy).trans_eq one_add_one_eq_two)
  have hF := prod (abs_c_le P.1) hw
  have hK := diff hw (prod hF (abs_le.mpr hP.2.1))
  have hZ := diff (prod (prod (abs_l_le P.1) hv₁) hz) (prod hF hz)
  calc
    _ = |c P.1 * v.2 * (F - F') + v.2 * (W - W') +
        (v.2 - c P.1 * v.2 * P.2.1) * (K - K') +
        (l P.1 * v.1 * P.2.2 - c P.1 * v.2 * P.2.2) * (Z - Z')| := by
      congr 1
      unfold weightedH
      ring
    _ ≤ _ := by
      grw [abs_add_le, abs_add_le, abs_add_le, abs_mul _ (F - F'), abs_mul _ (W - W'),
        abs_mul _ (K - K'), abs_mul _ (Z - Z'), hF, hw, hK, hZ, one_mul, one_mul]

theorem IsWeakReading.abs_H_recoveryNodes_sub_edgeAverage_le (hf : IsWeakReading f V)
    (C : Cell n) (a : Corner) (b d e : EdgeChoice) {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) :
    let g := recoveryReading f
    let G := fun P : Params =>
      weightedH v (cellCenter C) (g P) (w P.1 * dt g P) (dk g P) (dz g P) V
    |H v (cellCenter C) (recoveryNodes f (corner C a)) (cellT (recoveryNodes f) C b)
        (cellK (recoveryNodes f) C d) (cellZ (recoveryNodes f) C e) V - edgeAverage G C| ≤
      18 * cellLawVariation C + cellAngularError f C := by
  dsimp only
  rw [H_eq_weightedH, (hf.edgeAverage_weightedH C v (cellCenter C)).2]
  refine (abs_weightedH_sub_data_le hv (cellCenter_mem_Q C) ..).trans ?_
  linarith only [hf.abs_recoveryNodes_sub_edgeAverage_le C a,
    hf.abs_weighted_cellT_sub_edgeAverage_le C b, hf.abs_cellK_sub_edgeAverage_le C d,
    hf.abs_cellZ_sub_edgeAverage_le C e]

end DelaunayDirect.WeakPrice.IntegratedErrors
