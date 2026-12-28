module

public import DelaunayDirect.WeakPrice.IntegratedErrors.AngularComparison
public import DelaunayDirect.WeakPrice.IntegratedErrors.CellCenterTest

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

variable {P R : Params} {v : ℝ × ℝ} {F K Z V : ℝ}

theorem abs_w_sub_le {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    |w t - w u| ≤ |t - u| := by
  rw [show w t - w u = (t - u) * (1 - t - u) by unfold w; ring, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2]

theorem abs_data_remainder_le (hP : P ∈ Q) (hF : |F| ≤ 2) (hK : K ∈ Icc 0 1)
    (hZ : |Z| ≤ 2) : |F - P.2.1 * K - P.2.2 * Z| ≤ 5 := by
  calc
    _ ≤ |F| + |P.2.1 * K| + |P.2.2 * Z| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 + 1 + 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK.1, abs_of_nonneg hP.2.2.1]
      exact add_le_add (add_le_add hF
        ((mul_le_of_le_one_left hK.1 (abs_le.mpr hP.2.1)).trans hK.2))
        ((mul_le_of_le_one_left (abs_nonneg _) hP.2.2.2).trans hZ)
    _ = 5 := by norm_num

theorem abs_H_sub_transverse_le (hv : v ∈ upperSemicircle) (hV : V ∈ Icc 1 2)
    (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2) (t k z k' z' F T : ℝ) :
    |H v (t, k, z) F T K Z V - H v (t, k', z') F T K Z V| ≤
      |k - k'| + 6 * |z - z'| := by
  obtain ⟨hv₁, hv₂⟩ := upperSemicircle_bounds hv
  have hl : |l t * (Z * v.1 - V)| ≤ 4 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_l_le t)).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hV.1)]
    linarith only [(mul_le_of_le_one_right (abs_nonneg Z) hv₁).trans hZ, hV.2]
  have hc : |c t * v.2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv₂.1]
    exact (mul_le_of_le_one_left hv₂.1 (abs_c_le t)).trans hv₂.2
  calc
    _ = |l t * (Z * v.1 - V) * (z - z') -
        c t * v.2 * (K * (k - k') + Z * (z - z'))| := by
      congr 1
      simp only [H, angular]
      ring
    _ ≤ 4 * |z - z'| + (|k - k'| + 2 * |z - z'|) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      · rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans
          ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [abs_mul, abs_of_nonneg hK.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hK.2
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hZ (abs_nonneg _)
    _ = _ := by ring

theorem abs_H_sub_zero_angular_le (hv : v ∈ upperSemicircle) (hP : P ∈ Q) (R : Params)
    (hV : V ∈ Icc 1 2) (hF : |F| ≤ 2) (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2) :
    |H v P F 0 K Z V - H v R F 0 K Z V| ≤
      36 * |P.1 - R.1| + |P.2.1 - R.2.1| + 6 * |P.2.2 - R.2.2| := by
  have hb : |Z| + V + |F - P.2.1 * K - P.2.2 * Z| ≤ 9 := by
    linarith only [hZ, hV.2, abs_data_remainder_le hP hF hK hZ]
  have ht : |H v P F 0 K Z V - H v (R.1, P.2) F 0 K Z V| ≤ 36 * |P.1 - R.1| :=
    (abs_H_zero_sub_le hv hP.2.2 (zero_le_one.trans hV.1) (abs_l_sub_le P.1 R.1)
      (abs_c_sub_le P.1 R.1) P.2.1 F K Z).trans
        ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  rw [add_assoc]
  exact (abs_sub_le _ (H v (R.1, P.2) F 0 K Z V) _).trans (add_le_add ht
    (abs_H_sub_transverse_le hv hV hK hZ R.1 P.2.1 P.2.2 R.2.1 R.2.2 F 0))

def weightedH (v : ℝ × ℝ) (P : Params) (F W K Z V : ℝ) : ℝ :=
  l P.1 * P.2.2 * Z * v.1 + (W + c P.1 * (F - P.2.1 * K - P.2.2 * Z) + K) * v.2 -
    l P.1 * P.2.2 * V

theorem H_eq_weightedH (v : ℝ × ℝ) (P : Params) (F T K Z V : ℝ) :
    H v P F T K Z V = weightedH v P F (w P.1 * T) K Z V := rfl

theorem weightedH_eq_H_zero_add (v : ℝ × ℝ) (P : Params) (F W K Z V : ℝ) :
    weightedH v P F W K Z V = H v P F 0 K Z V + W * v.2 := by
  unfold weightedH H angular
  ring

theorem abs_weightedH_sub_le (hv : v ∈ upperSemicircle) (hP : P ∈ Q) (R : Params)
    (hV : V ∈ Icc 1 2) (hF : |F| ≤ 2) (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2) (W : ℝ) :
    |weightedH v P F W K Z V - weightedH v R F W K Z V| ≤
      36 * |P.1 - R.1| + |P.2.1 - R.2.1| + 6 * |P.2.2 - R.2.2| := by
  rw [weightedH_eq_H_zero_add, weightedH_eq_H_zero_add, add_sub_add_right_eq_sub]
  exact abs_H_sub_zero_angular_le hv hP R hV hF hK hZ

theorem abs_H_sub_le (hv : v ∈ upperSemicircle) (hP : P ∈ Q) (hR : R ∈ Q)
    (hV : V ∈ Icc 1 2) (hF : |F| ≤ 2) (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2) (T : ℝ) :
    |H v P F T K Z V - H v R F T K Z V| ≤
      (36 + |T|) * |P.1 - R.1| + |P.2.1 - R.2.1| + 6 * |P.2.2 - R.2.2| := by
  have hv₂ := (upperSemicircle_bounds hv).2
  have hw : |(w P.1 - w R.1) * T * v.2| ≤ |P.1 - R.1| * |T| := by
    rw [abs_mul, abs_of_nonneg hv₂.1, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hv₂.2).trans
      (mul_le_mul_of_nonneg_right (abs_w_sub_le hP.1 hR.1) (abs_nonneg _))
  rw [H_eq_weightedH, H_eq_weightedH, weightedH_eq_H_zero_add, weightedH_eq_H_zero_add,
    add_sub_add_comm, ← sub_mul, ← sub_mul]
  exact (abs_add_le _ _).trans ((add_le_add (abs_H_sub_zero_angular_le hv hP R hV hF hK hZ)
    hw).trans_eq (by ring))

theorem ReadingLaws.abs_H_sub_le {f : Params → ℝ} (hf : ReadingLaws f V)
    (hP : P ∈ Q) (hR : R ∈ Q) (hv : v ∈ upperSemicircle) :
    |H v P (f P) (dt f P) (dk f P) (dz f P) V -
      H v R (f P) (dt f P) (dk f P) (dz f P) V| ≤
      (36 + |dt f P|) * |P.1 - R.1| + |P.2.1 - R.2.1| + 6 * |P.2.2 - R.2.2| :=
  IntegratedErrors.abs_H_sub_le hv hP hR hf.price (hf.abs_le_two hP) (hf.dk_mem hP)
    ((hf.abs_dz_le hP).trans hf.price.2) _

open Grid

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m} {C : Cell (m ^ 2)}

theorem abs_H_interpolant_sub_cellCenter_le (hp : p.Feasible) (hP : P ∈ interior (cellBox C))
    (hv : v ∈ upperSemicircle) :
    |H v P (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P) (dz p.interpolant P) p.V -
      H v (cellCenter C) (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P)
        (dz p.interpolant P) p.V| ≤
      (36 + cellMaxT p.values C) * |P.1 - (cellCenter C).1| +
        |P.2.1 - (cellCenter C).2.1| + 6 * |P.2.2 - (cellCenter C).2.2| := by
  refine (hp.readingLaws.abs_H_sub_le (cellBox_subset_Q C (interior_subset hP))
    (cellCenter_mem_Q C) hv).trans ?_
  gcongr
  exact p.abs_dt_interpolant_le_cellMaxT hP

theorem H_interpolant_sampleDirection_le (hp : p.Feasible) (hP : P ∈ interior (cellBox C))
    (r : Fin (2 * m ^ 2 + 1)) :
    H (sampleDirection r) P (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P)
      (dz p.interpolant P) p.V ≤ p.s C +
        ((36 + cellMaxT p.values C) * |P.1 - (cellCenter C).1| +
          |P.2.1 - (cellCenter C).2.1| + 6 * |P.2.2 - (cellCenter C).2.2|) := by
  have h := hp.abs_H_interpolant_sub_cellCenter_le hP (sampleDirection_mem hp.grid_pos r)
  exact (sub_le_iff_le_add'.mp (le_of_abs_le h)).trans
    (add_le_add (hp.H_interpolant_cellCenter_le hP r) le_rfl)

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
