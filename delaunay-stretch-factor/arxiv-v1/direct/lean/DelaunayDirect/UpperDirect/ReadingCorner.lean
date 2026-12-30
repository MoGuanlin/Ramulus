module

public import DelaunayDirect.UpperDirect.ReadingDifferential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ProfileMatch

def cornerRadicand (a b r s : ℝ) : ℝ :=
  let p := sin a * (1 - r)
  let q := sin b * (1 - s)
  p ^ 2 + q ^ 2 - 2 * p * q * cos (b - a)

theorem cornerRadicand_eq_sq (a b r s : ℝ) :
    cornerRadicand a b r s = cornerDistance a b (-r) s ^ 2 := by
  have h : Complex.normSq (Complex.exp ((b - a : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [cornerDistance, ← sub_eq_add_neg, Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_mul, h, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.re_ofReal_mul, Complex.conj_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, cornerRadicand]
  ring

theorem cornerDistance_eq_sqrt (a b r s : ℝ) :
    cornerDistance a b (-r) s = √(cornerRadicand a b r s) := by
  rw [cornerRadicand_eq_sq, Real.sqrt_sq (show 0 ≤ cornerDistance a b (-r) s from norm_nonneg _)]

end ProfileMatch

namespace ODERootData

def cornerTables (R : ODERootData) : Set (ℝ × ℝ) :=
  (Icc 0.6 1.1 ×ˢ Icc 0 R.profileD) ∪
    ((Icc 1.1 (π / 2) ×ˢ Icc 0 (R.rho R.p)) ∪ (Icc (π / 2) R.profileEnd ×ˢ Icc 0 R.profileD))

theorem cornerTables_angle (R : ODERootData) {b t : ℝ} (h : (b, t) ∈ R.cornerTables) :
    b ∈ Ioo 0 π := by
  rcases h with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · exact ⟨lt_of_lt_of_le (by norm_num) hb.1, hb.2.trans_lt (by linarith only [pi_gt_three])⟩
  · exact ⟨lt_of_lt_of_le (by norm_num) hb.1, hb.2.trans_lt (half_lt_self pi_pos)⟩
  · exact R.profileMatch_subset ⟨pi_div_two_pos.trans_le hb.1, hb.2⟩

end ODERootData

namespace DirectUpperNumericCert

open ODERootData ProfileMatch

variable {R : ODERootData} (C : DirectUpperNumericCert R) {a b u v t r s : ℝ}
include C

theorem w_corner_phase_neg (hb : b ∈ Ioc 0 R.profileEnd) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ Icc (-R.D) R.D, 1 - R.w b (-t) ≤ R.profileCornerLHS b (-t) z := by
  obtain ⟨z, hz, h⟩ := C.exists_profileCornerLHS_neg hb ht.1
    (fun hd => R.profileQ_eq_poly hd) (C.profileQ_le_line ht) (C.profileQ_le_mul ht)
  have hw := (C.w_neg_mem (Ioo_subset_Icc_self (R.profileMatch_subset hb)) ht).1
  exact ⟨z, hz, le_trans (by linarith only [hw]) h⟩

theorem w_corner_neg (hb : b ∈ Ioc 0 R.profileEnd) (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerValue R.w (e b) b u (-t) ≤ R.U_star * cornerDistance (e b) b u (-t) := by
  obtain ⟨z, hz, h⟩ := C.w_corner_phase_neg hb ht
  have hbπ := R.profileMatch_subset hb
  exact C.profileCorner_of_phase hbπ hu (C.w_le_h (Ioo_subset_Icc_self (e_mem_Ioo hbπ)) hu) hz h

theorem rho_p_mem_profile : R.rho R.p ∈ Icc R.profileD 1 := by
  rw [← R.combinedRho_eq_rho R.p_mem]
  exact C.combinedRho_mem (R.trace_subset_combined R.p_mem)

theorem w_corner_table_phase (h : (b, t) ∈ R.cornerTables) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - R.w b t) := by
  rcases h with ⟨hb, ht⟩ | ⟨hb, ht⟩ | ⟨hb, ht⟩
  · have hA : b ≤ π / 2 := hb.2.trans (by linarith only [pi_gt_three])
    rw [R.w_first_pos hA ht.1, R.profileQ_eq_poly ht.2]
    exact C.profileCornerLHS_table1 hb ht
  · rw [R.w_first_pos hb.2 ht.1]
    have hQ := C.concaveOn_profileQ.subset
      (Icc_subset_Icc le_rfl C.rho_p_mem_profile.2) (convex_Icc _ _)
    exact C.profileCornerLHS_table2 hQ C.profileQ_profileKnot hb ht
  · rw [R.w_second_pos hb.1 ht.1, R.profileQ_eq_poly ht.2]
    exact C.profileCornerLHS_table3 hb ht

theorem w_corner_table_gap (hu : u ∈ Icc (-1 : ℝ) 1) (h : (b, t) ∈ R.cornerTables) :
    sin b * 0.0001 < R.U_star * cornerDistance (e b) b u t - cornerValue R.w (e b) b u t := by
  have hb := R.cornerTables_angle h
  obtain ⟨i, hi⟩ := C.w_corner_table_phase h
  have hw := C.w_le_h (Ioo_subset_Icc_self (e_mem_Ioo hb)) hu
  exact (mul_lt_mul_of_pos_left hi (sin_b_pos hb)).trans_le
    (C.profileCorner_gap hb hu hw (R.profilePhase_mem i))

theorem w_corner_table_lt (hu : u ∈ Icc (-1 : ℝ) 1) (h : (b, t) ∈ R.cornerTables) :
    cornerValue R.w (e b) b u t < R.U_star * cornerDistance (e b) b u t :=
  sub_pos.mp ((mul_pos (sin_b_pos (R.cornerTables_angle h)) (by norm_num)).trans
    (C.w_corner_table_gap hu h))

theorem one_le_h_of_rho_p_le (ht : t ∈ Icc (R.rho R.p) 1) : 1 ≤ R.h t :=
  (le_min C.one_lt_h_rho_p.le C.h_one.ge).trans
    (C.concaveOn_h.min_le_of_mem_Icc (R.profileD_subset_positions C.rho_p_mem_profile)
      (right_mem_Icc.mpr (neg_le_self zero_le_one)) ht)

theorem w_corner_phase_middle (hb : b ∈ Icc 1.1 (π / 2)) (ht : t ∈ Icc (R.rho R.p) 1) :
    1 - R.w b t ≤ R.profileCornerLHS b t (-R.D) := by
  have hd := C.rho_p_mem_profile.1.trans ht.1
  rw [R.w_first_pos hb.2 (R.profileD_pos.le.trans hd), C.profileQ_eq_h hd]
  exact C.profileCornerLHS_pos_middle hb ht.2 (C.one_le_h_of_rho_p_le ht)

theorem w_corner_phase_right (hb : b ∈ Icc (π / 2) R.profileEnd) (ht : t ∈ Icc R.profileD 1) :
    0.14 * (1 - t) ≤ R.profileCornerLHS b t (-R.D) - (1 - R.w b t) := by
  rw [R.w_second_pos hb.1 (R.profileD_pos.le.trans ht.1)]
  exact C.profileCornerLHS_pos_right hb ht.2 (C.le_profileExcess ht)

theorem w_corner_pos (hb : b ∈ Ioc 0 R.profileEnd) (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerValue R.w (e b) b u t ≤ R.U_star * cornerDistance (e b) b u t := by
  have hbπ := R.profileMatch_subset hb
  have hw := C.w_le_h (Ioo_subset_Icc_self (e_mem_Ioo hbπ)) hu
  have hD := neg_le_self R.D_mem.1.le
  rcases le_total b 1.1 with hl | hl
  · rcases le_total R.profileD t with hd | hd
    · have hA : b ≤ π / 2 := by linarith only [hl, pi_gt_three]
      exact C.profileCorner_high_left ⟨hb.1, hl⟩ hu ⟨hd, ht.2⟩ hw
        ((R.w_first_pos hA ht.1).trans (C.profileQ_eq_h hd))
    rcases le_total b 0.6 with hs | hs
    · have h := C.profileCornerLHS_pos_left ⟨hb.1, hs⟩ hd (C.w_pos_mem (Ioo_subset_Icc_self hbπ) ht).1
      exact C.profileCorner_of_phase hbπ hu hw (right_mem_Icc.mpr hD) h.le
    · exact (C.w_corner_table_lt hu (Or.inl ⟨⟨hs, hl⟩, ⟨ht.1, hd⟩⟩)).le
  rcases le_total b (π / 2) with hm | hm
  · rcases le_total t (R.rho R.p) with hp | hp
    · exact (C.w_corner_table_lt hu (Or.inr (Or.inl ⟨⟨hl, hm⟩, ⟨ht.1, hp⟩⟩))).le
    · exact C.profileCorner_of_phase hbπ hu hw (left_mem_Icc.mpr hD)
        (C.w_corner_phase_middle ⟨hl, hm⟩ ⟨hp, ht.2⟩)
  rcases le_total t R.profileD with hd | hd
  · exact (C.w_corner_table_lt hu (Or.inr (Or.inr ⟨⟨hm, hb.2⟩, ⟨ht.1, hd⟩⟩))).le
  · have h := C.w_corner_phase_right ⟨hm, hb.2⟩ ⟨hd, ht.2⟩
    exact C.profileCorner_of_phase hbπ hu hw (left_mem_Icc.mpr hD)
      (sub_nonneg.mp ((mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)).trans h))

theorem w_corner_reduced (hb : b ∈ Ioc 0 R.profileEnd) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    cornerValue R.w (e b) b u v ≤ R.U_star * cornerDistance (e b) b u v := by
  rcases le_total 0 v with h | h
  · exact C.w_corner_pos hb hu ⟨h, hv.2⟩
  · simpa only [neg_neg] using C.w_corner_neg hb hu ⟨neg_nonneg.mpr h, neg_le.mp hv.1⟩

theorem w_corner (ha : 0 < a) (hab : a < b) (hb : b < π) (hm : a + sin a = b - sin b)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    cornerValue R.w a b u v ≤ R.U_star * cornerDistance a b u v :=
  R.profileCorner_of_reduced (fun x _ y _ => R.w_reflect x y)
    (fun _ hy _ hx _ hs => C.w_corner_reduced hy hx hs) ha hab hb hm hu hv

theorem w_saturated_corner (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo a π)
    (hm : b - sin b = a + sin a) (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    let p := sin a * (1 - r)
    let q := sin b * (1 - s)
    sin a * (1 + R.w a (-r)) + sin b * (1 - R.w b s) ≤
      R.U_star * √(p ^ 2 + q ^ 2 - 2 * p * q * cos (b - a)) := by
  have h := C.w_corner ha.1 hb.1 hb.2 hm.symm ⟨neg_le_neg hr.2, neg_le.mp hr.1⟩ hs
  rw [cornerDistance_eq_sqrt] at h
  exact h

end DirectUpperNumericCert

end DelaunayDirect
