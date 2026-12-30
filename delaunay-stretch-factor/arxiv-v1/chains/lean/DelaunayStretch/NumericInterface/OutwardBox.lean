module

public import DelaunayStretch.NumericInterface.CentralSecond
public import DelaunayStretch.NumericInterface.OutwardSmall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Set.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

variable {n : ℤ}

theorem strictMono_outwardAngle : StrictMono outwardAngle := by
  intro i j hij
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr hij) (by norm_num)

theorem outwardAngle_lower : outwardAngle (-31000000) = -0.31 := by
  norm_num [outwardAngle]

theorem outwardAngle_upper : outwardAngle 80600000 = 0.806 := by
  norm_num [outwardAngle]

theorem ValidOutwardAngle.domain (hn : ValidOutwardAngle n) : |outwardAngle n| ≤ π / 2 :=
  abs_le.mpr (Ioo_subset_Icc_self hn.1)

theorem wboxSlope_eq {w : ℝ} (hw : w ∈ Ioo 0 (opening 1)) :
    wboxSlope w (openingB w) (openingR w) = deriv openingY w :=
  congrArg Prod.fst (outwardJet_eq hw)

end Calibration

namespace ODERootData

variable (R : ODERootData) {n : ℤ} {a b w l : ℝ}

theorem outwardEnvelope_eq (hn : ValidOutwardAngle n) :
    R.outwardEnvelope n = R.A (outwardAngle n) := by
  unfold outwardEnvelope
  split_ifs with h
  · exact (R.A_eq_smoothA ⟨outwardAngle_lower.symm.trans_le
      (strictMono_outwardAngle.monotone h),
      (strictMono_outwardAngle.monotone hn.2).trans_eq outwardAngle_upper⟩).symm
  · exact (R.A_eq_left ⟨hn.1.1.le,
      (strictMono_outwardAngle (lt_of_not_ge h)).le.trans_eq outwardAngle_lower⟩).symm

include R in
theorem wbox_hulls (hsub : Icc a b ⊆ outwardOpenings) (hw : w ∈ Icc a b) :
    openingB w ∈ Icc (openingB a) (openingB b) ∧
    openingR w ∈ Icc (openingR b) (openingR a) ∧
    openingY w ∈ Icc (openingY a) (openingY b) := by
  have ho := (hsub.trans R.outwardOpenings_subset).trans Ioo_subset_Icc_self
  have hb := ho.trans (Icc_subset_Icc le_rfl (opening_mem (right_mem_Icc.mpr zero_le_one)).2)
  exact ⟨(strictMonoOn_openingB.monotoneOn.mono hb).mapsTo_Icc hw,
    (strictAntiOn_openingR.antitoneOn.mono ho).mapsTo_Icc hw,
    (strictMonoOn_openingY.monotoneOn.mono ho).mapsTo_Icc hw⟩

def fixedH (P : ℝ → ℝ) (l w z : ℝ) : ℝ :=
  R.outwardValue l (P l) w z (R.A z)

theorem fixedH_eq_H {P : ℝ → ℝ} (hp : R.g l = P l) (hw : w ∈ outwardOpenings) (z : ℝ) :
    R.fixedH P l w z = R.H l (openingY w) z := by
  rw [fixedH, outwardValue, H, hp,
    opening_openingY (Ioo_subset_Icc_self (R.outwardOpenings_subset hw))]

theorem hasDerivAt_fixedH {P x s : ℝ → ℝ} {t dx ds d : ℝ}
    (hx : HasDerivAt x dx t) (hs : HasDerivAt s ds t) (hp : HasDerivAt P d (x t))
    (hw : s t ∈ outwardOpenings) (z : ℝ) :
    HasDerivAt (fun u => R.fixedH P (x u) (s u) z)
      (R.outwardDl d (s t) z * dx +
       R.outwardDw (x t) (s t) z (deriv openingY (s t)) (R.A z) * ds) t := by
  have hy := (hasDerivAt_openingY
    (R.outwardOpenings_subset hw)).differentiableAt.hasDerivAt.comp t hs
  have hv := ((hx.const_sub 1).const_mul R.U_star).mul (hs.sub_const z).sin
  refine ((((hp.comp t hx).const_sub 1).sub hv).add (hy.mul_const (R.A z))).congr_deriv ?_
  simp only [outwardDl, outwardDw]
  ring

variable {P : ℝ → ℝ} {lo hi lm wm : ℝ} {slopes : Set ℝ}

theorem fixedH_increment (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc lo hi) (hw : w ∈ Icc a b) (hlm : lm ∈ Icc lo hi) (hwm : wm ∈ Icc a b)
    (hP : ∀ x ∈ Icc lo hi, ∃ d ∈ slopes, HasDerivAt P d x) (z : ℝ) :
    ∃ x ∈ Icc lo hi, ∃ d ∈ slopes, ∃ s ∈ Icc a b,
      R.fixedH P l w z = R.fixedH P lm wm z + R.outwardDl d s z * (l - lm) +
        R.outwardDw x s z (deriv openingY s) (R.A z) * (w - wm) := by
  let x : ℝ → ℝ := AffineMap.lineMap lm l
  let s : ℝ → ℝ := AffineMap.lineMap wm w
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t ∈ Icc lo hi :=
    (convex_Icc _ _).lineMap_mem hlm hl ht
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : s t ∈ Icc a b :=
    (convex_Icc _ _).lineMap_mem hwm hw ht
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => R.fixedH P (x u) (s u) z)
        (R.outwardDl (deriv P (x t)) (s t) z * (l - lm) +
         R.outwardDw (x t) (s t) z (deriv openingY (s t)) (R.A z) * (w - wm)) t := by
    obtain ⟨_, _, hp⟩ := hP _ (hx t ht)
    exact R.hasDerivAt_fixedH (x := x) (s := s) AffineMap.hasDerivAt_lineMap
      AffineMap.hasDerivAt_lineMap hp.differentiableAt.hasDerivAt (hsub (hs t ht)) z
  obtain ⟨t, ht, he⟩ := exists_unit_increment hd
  obtain ⟨d, hd', hp⟩ := hP _ (hx t ht)
  refine ⟨_, hx t ht, d, hd', _, hs t ht, ?_⟩
  rw [← hp.deriv, add_assoc]
  simpa only [x, s, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using he

theorem outward_box_neg (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc lo hi) (hw : w ∈ Icc a b) (hlm : lm ∈ Icc lo hi)
    (hP : ∀ x ∈ Icc lo hi, ∃ d ∈ slopes, HasDerivAt P d x)
    (hbox : R.OutwardBox lo hi lm (P lm) slopes a b n) :
    R.fixedH P l w (outwardAngle n) < 0 := by
  obtain ⟨x, hx, d, hd, s, hs, he⟩ := R.fixedH_increment hsub hl hw hlm
    (mid_mem (hw.1.trans hw.2)) hP (outwardAngle n)
  obtain ⟨hv, hr, _⟩ := R.wbox_hulls hsub hs
  have h := hbox.2 l hl w hw x hx d hd s hs _ hv _ hr
  dsimp only at h
  rw [R.outwardEnvelope_eq hbox.1, wboxSlope_eq (R.outwardOpenings_subset (hsub hs))] at h
  rw [he]
  exact h

variable {p q : ℝ}

theorem outward_line_box_neg (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc p q) (hw : w ∈ Icc a b) (hbox : R.OutwardLineBox p q a b n) :
    R.fixedH R.linePrice l w (outwardAngle n) < 0 :=
  R.outward_box_neg hsub hl hw (mid_mem (hl.1.trans hl.2))
    (fun x _ => ⟨1.18, rfl, R.hasDerivAt_linePrice x⟩) hbox

theorem outward_poly_box_neg (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc p q) (hw : w ∈ Icc a b) (hbox : R.OutwardPolyBox p q a b n) :
    R.fixedH R.polyPrice l w (outwardAngle n) < 0 :=
  R.outward_box_neg hsub hl hw (mid_mem (hl.1.trans hl.2))
    (fun x hx => ⟨Qd x, mem_image_of_mem Qd hx, R.hasDerivAt_polyPrice x⟩) hbox

theorem outward_line_leaf (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc p q) (hw : w ∈ Icc a b) (hbox : R.OutwardLineBox p q a b n)
    (hline : l ≤ -0.42) :
    |outwardAngle n| ≤ π / 2 ∧ R.H l (openingY w) (outwardAngle n) < 0 := by
  refine ⟨hbox.1.domain, ?_⟩
  rw [← R.fixedH_eq_H (R.g_eq_linePrice hline) (hsub hw)]
  exact R.outward_line_box_neg hsub hl hw hbox

theorem outward_poly_leaf (hsub : Icc a b ⊆ outwardOpenings)
    (hl : l ∈ Icc p q) (hw : w ∈ Icc a b) (hbox : R.OutwardPolyBox p q a b n)
    (hpoly : l ∈ Icc (-0.42) R.b_star) :
    |outwardAngle n| ≤ π / 2 ∧ R.H l (openingY w) (outwardAngle n) < 0 := by
  refine ⟨hbox.1.domain, ?_⟩
  rw [← R.fixedH_eq_H (R.g_eq_polyPrice hpoly) (hsub hw)]
  exact R.outward_poly_box_neg hsub hl hw hbox

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {n : ℤ} {p q a b θ w : ℝ}
include C

theorem outward_analytic_box_neg (hsub : Icc a b ⊆ outwardOpenings)
    (hphase : Icc p q ⊆ pricePhases) (hθ : θ ∈ Icc p q) (hw : w ∈ Icc a b)
    (hbox : R.OutwardAnalyticBox p q a b n) :
    R.fixedH R.analyticPrice (R.Λ θ) w (outwardAngle n) < 0 := by
  have hpq := hθ.1.trans hθ.2
  have hp := hphase (left_mem_Icc.mpr hpq)
  have hq := hphase (right_mem_Icc.mpr hpq)
  have hm := mid_mem hpq
  dsimp only [ODERootData.OutwardAnalyticBox, ODERootData.pointLambda] at hbox
  rw [← C.Λ_eq (pricePhases_subset_grid hp), ← C.Λ_eq (pricePhases_subset_grid hq),
    ← C.Λ_eq (pricePhases_subset_grid (hphase hm)), ← C.analyticPrice_Λ (hphase hm)] at hbox
  exact R.outward_box_neg hsub (C.priced_range hp hq hθ).1 hw (C.priced_range hp hq hm).1
    (fun _ => C.priced_range_deriv hp hq hpq) hbox

theorem outward_analytic_leaf (hsub : Icc a b ⊆ outwardOpenings)
    (hphase : Icc p q ⊆ pricePhases) (hθ : θ ∈ Icc p q) (hw : w ∈ Icc a b)
    (hbox : R.OutwardAnalyticBox p q a b n) :
    |outwardAngle n| ≤ π / 2 ∧ R.H (R.Λ θ) (openingY w) (outwardAngle n) < 0 := by
  refine ⟨hbox.1.domain, ?_⟩
  have hg := C.g_eq_analyticPrice (C.Λ_mem_analyticRange (hphase hθ)).1
  rw [← R.fixedH_eq_H hg (hsub hw)]
  exact C.outward_analytic_box_neg hsub hphase hθ hw hbox

end UpperNumericCertificate
end DelaunayStretch
