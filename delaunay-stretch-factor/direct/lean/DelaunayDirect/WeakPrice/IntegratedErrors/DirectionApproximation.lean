module

public import DelaunayDirect.WeakPrice.IntegratedErrors.CoefficientComparison
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

variable {n : ℕ} {v : ℝ × ℝ}

namespace Grid

open WithLp

theorem direction_preimage (hv : v ∈ upperSemicircle) :
    v.1 / (1 + v.2) ∈ Icc (-1 : ℝ) 1 ∧ direction (v.1 / (1 + v.2)) = v := by
  have hd : 0 < 1 + v.2 := add_pos_of_pos_of_nonneg zero_lt_one hv.2
  constructor
  · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hd]
    exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right hv.2)).trans
      (upperSemicircle_bounds hv).1
  · have hsq : v.1 ^ 2 = 1 - v.2 ^ 2 := eq_sub_of_add_eq hv.1
    apply Prod.ext <;> dsimp only [direction] <;> field_simp <;> rw [hsq] <;> ring

theorem dist_direction_sq (u t : ℝ) :
    dist (toLp 2 (direction u)) (toLp 2 (direction t)) ^ 2 =
      (2 * (u - t)) ^ 2 / ((1 + u ^ 2) * (1 + t ^ 2)) := by
  rw [prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  simp only [toLp_fst, toLp_snd, Real.dist_eq, sq_abs, direction]
  field_simp
  ring

theorem dist_direction_le (u t : ℝ) :
    dist (toLp 2 (direction u)) (toLp 2 (direction t)) ≤ 2 * |u - t| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_direction_sq, mul_pow 2 |u - t|, sq_abs, ← mul_pow]
  exact div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))

theorem sampleParam_eq_labelNode (hn : 0 < n) (r : Fin (2 * n + 1)) :
    sampleParam r = labelNode r := by
  unfold sampleParam labelNode unitNode
  push_cast
  field_simp

theorem exists_sampleParam (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    ∃ r : Fin (2 * n + 1), |u - sampleParam r| ≤ 1 / (n : ℝ) := by
  have hn' : 0 < 2 * n := by positivity
  obtain ⟨i, hi⟩ := exists_interval hn' (strictMono_labelNode _).monotone u
    (by simpa only [labelNode_zero, labelNode_last hn'] using hu)
  refine ⟨i.castSucc, ?_⟩
  rw [sampleParam_eq_labelNode hn, abs_of_nonneg (sub_nonneg.mpr hi.1)]
  refine (sub_le_sub_right hi.2 _).trans_eq ?_
  rw [labelNode_step]
  push_cast
  ring

theorem exists_sampleDirection (hn : 0 < n) (hv : v ∈ upperSemicircle) :
    ∃ r : Fin (2 * n + 1),
      dist (toLp 2 v) (toLp 2 (sampleDirection r)) ≤ 2 / (n : ℝ) ∧
      |v.1 - (sampleDirection r).1| ≤ 2 / (n : ℝ) ∧
      |v.2 - (sampleDirection r).2| ≤ 2 / (n : ℝ) := by
  obtain ⟨hu, he⟩ := direction_preimage hv
  obtain ⟨r, hr⟩ := exists_sampleParam hn hu
  have hd := (dist_direction_le _ _).trans (mul_le_mul_of_nonneg_left hr zero_le_two)
  rw [he, ← sampleDirection, mul_one_div] at hd
  refine ⟨r, hd, ?_, ?_⟩
  · simpa only [toLp_fst, Real.dist_eq] using (dist_fst_le _ _).trans hd
  · simpa only [toLp_snd, Real.dist_eq] using (dist_snd_le _ _).trans hd

end Grid

variable {P : Params} {F T K Z U : ℝ}

theorem abs_radial_le (hP : P ∈ Q) (hZ : |Z| ≤ 2) : |l P.1 * P.2.2 * Z| ≤ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg hP.2.2.1]
  have hlz := (mul_le_of_le_one_left hP.2.2.1 (abs_l_le P.1)).trans hP.2.2.2
  exact (mul_le_of_le_one_left (abs_nonneg _) hlz).trans hZ

theorem abs_angular_le (hP : P ∈ Q) (hF : |F| ≤ 2) (hT : |T| ≤ U)
    (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2) : |angular P F T K Z| ≤ 6 + U / 4 := by
  have ht : |w P.1 * T| ≤ 1 / 4 * U := by
    rw [abs_mul, abs_of_nonneg (w_nonneg hP.1)]
    exact mul_le_mul (w_le_quarter _) hT (abs_nonneg _) (by norm_num)
  have hc : |c P.1 * (F - P.2.1 * K - P.2.2 * Z)| ≤ 5 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_le _)).trans
      (abs_data_remainder_le hP hF hK hZ)
  have hk : |K| ≤ 1 := (abs_of_nonneg hK.1).le.trans hK.2
  calc
    _ ≤ 1 / 4 * U + 5 + 1 :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hc)) hk)
    _ = _ := by ring

theorem abs_H_sub_direction_le {v' : ℝ × ℝ} {δ : ℝ}
    (hP : P ∈ Q) (hF : |F| ≤ 2) (hT : |T| ≤ U) (hK : K ∈ Icc 0 1) (hZ : |Z| ≤ 2)
    (h₁ : |v.1 - v'.1| ≤ δ) (h₂ : |v.2 - v'.2| ≤ δ) (V : ℝ) :
    |H v P F T K Z V - H v' P F T K Z V| ≤ δ * (8 + U / 4) := by
  have ha := abs_radial_le hP hZ
  have hb := abs_angular_le hP hF hT hK hZ
  rw [H, H, sub_sub_sub_cancel_right, add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul _ (v.1 - v'.1), abs_mul _ (v.2 - v'.2)]
  calc
    _ ≤ 2 * δ + (6 + U / 4) * δ := add_le_add
      (mul_le_mul ha h₁ (abs_nonneg _) zero_le_two)
      (mul_le_mul hb h₂ (abs_nonneg _) ((abs_nonneg _).trans hb))
    _ = _ := by ring

open Grid

theorem Grid.exists_sampleDirection_H (hn : 0 < n) (hv : v ∈ upperSemicircle) :
    ∃ r : Fin (2 * n + 1), ∀ {R : Params} {F T K Z U : ℝ}, R ∈ Q → |F| ≤ 2 → |T| ≤ U →
      K ∈ Icc 0 1 → |Z| ≤ 2 → ∀ V : ℝ,
        |H v R F T K Z V - H (sampleDirection r) R F T K Z V| ≤
          2 / (n : ℝ) * (8 + U / 4) := by
  obtain ⟨r, -, h₁, h₂⟩ := exists_sampleDirection hn hv
  refine ⟨r, ?_⟩
  intro R F T K Z U hR hF hT hK hZ
  exact abs_H_sub_direction_le hR hF hT hK hZ h₁ h₂

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m} {C : Cell (m ^ 2)}

theorem exists_sampleDirection_interpolant (hp : p.Feasible) (hv : v ∈ upperSemicircle) :
    ∃ r : Fin (2 * m ^ 2 + 1), ∀ {C : Cell (m ^ 2)} {P : Params}, P ∈ interior (cellBox C) →
      ∀ {R : Params}, R ∈ Q →
        |H v R (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P) (dz p.interpolant P) p.V -
          H (sampleDirection r) R (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P)
            (dz p.interpolant P) p.V| ≤ 2 / (m : ℝ) ^ 2 * (8 + cellMaxT p.values C / 4) := by
  obtain ⟨r, hr⟩ := exists_sampleDirection_H hp.grid_pos hv
  refine ⟨r, ?_⟩
  intro C P hP R hR
  have hQ := cellBox_subset_Q C (interior_subset hP)
  have hf := hp.readingLaws
  simpa only [Nat.cast_pow] using hr hR (hf.abs_le_two hQ) (p.abs_dt_interpolant_le_cellMaxT hP)
    (hf.dk_mem hQ) ((hf.abs_dz_le hQ).trans hf.price.2) p.V

theorem H_interpolant_le_add_direction_error (hp : p.Feasible) (hP : P ∈ interior (cellBox C))
    (hv : v ∈ upperSemicircle) :
    H v P (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P) (dz p.interpolant P) p.V ≤
      p.s C + ((36 + cellMaxT p.values C) * |P.1 - (cellCenter C).1| +
        |P.2.1 - (cellCenter C).2.1| + 6 * |P.2.2 - (cellCenter C).2.2|) +
        2 / (m : ℝ) ^ 2 * (8 + cellMaxT p.values C / 4) := by
  obtain ⟨r, hr⟩ := hp.exists_sampleDirection_interpolant hv
  have h := hr hP (cellBox_subset_Q C (interior_subset hP))
  exact (sub_le_iff_le_add'.mp (le_of_abs_le h)).trans
    (add_le_add (hp.H_interpolant_sampleDirection_le hP r) le_rfl)

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
