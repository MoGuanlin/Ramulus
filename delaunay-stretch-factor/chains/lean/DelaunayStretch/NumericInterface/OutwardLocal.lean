module

public import DelaunayStretch.NumericInterface.OutwardCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Interval.Set.Image
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

def localPhases : Set ℝ := Icc (-0.2855) (-0.2823)
def localOpenings : Set ℝ := Icc 0.6816 0.6842

theorem localPhases_subset : localPhases ⊆ Ioo (-0.81 : ℝ) 0.31 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem localPhases_subset_pricePhases : localPhases ⊆ pricePhases :=
  localPhases_subset.trans Ioo_subset_Icc_self

theorem local_right_lt_opening_two_thirds : (0.6842 : ℝ) < opening (2 / 3) := by
  have h := (centerU_mem_central (r := 1 / 5) (by norm_num)).1
  rw [centerU_eq (by norm_num), show openingRatio (1 / 5) = 2 / 3 by
    norm_num [openingRatio]] at h
  linarith

theorem localOpenings_subset : localOpenings ⊆ Ioo 0 (opening 1) :=
  Icc_subset_Ioo (by norm_num) (local_right_lt_opening_two_thirds.trans
    (strictMonoOn_opening (by norm_num) (by simp) (by norm_num)))

theorem openingY_image_localOpenings :
    openingY '' localOpenings = Icc (openingY 0.6816) (openingY 0.6842) :=
  openingY_image_Icc (by norm_num) (by norm_num)
    (localOpenings_subset (right_mem_Icc.mpr (by norm_num))).2.le

end Calibration

namespace ODERootData

variable (R : ODERootData)

def localRectangle : Set (ℝ × ℝ) :=
  Icc (R.Λ (-0.2855)) (R.Λ (-0.2823)) ×ˢ Icc (openingY 0.6816) (openingY 0.6842)

theorem convex_localRectangle : Convex ℝ R.localRectangle :=
  (convex_Icc _ _).prod (convex_Icc _ _)

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {θ w l y : ℝ}
include C

theorem Λ_image_localPhases :
    R.Λ '' localPhases = Icc (R.Λ (-0.2855)) (R.Λ (-0.2823)) :=
  (C.continuousOn_Λ_grid.mono (localPhases_subset_pricePhases.trans
    pricePhases_subset_grid)).image_Icc_of_monotoneOn (by norm_num)
      (C.strictMonoOn_Λ.monotoneOn.mono localPhases_subset_pricePhases)

theorem mem_localRectangle_iff :
    (l, y) ∈ R.localRectangle ↔ l ∈ R.Λ '' localPhases ∧ y ∈ openingY '' localOpenings := by
  rw [C.Λ_image_localPhases, openingY_image_localOpenings]
  rfl

theorem mem_localRectangle (hθ : θ ∈ localPhases) (hw : w ∈ localOpenings) :
    (R.Λ θ, openingY w) ∈ R.localRectangle :=
  C.mem_localRectangle_iff.mpr ⟨mem_image_of_mem _ hθ, mem_image_of_mem _ hw⟩

theorem contact_mem_interior_localRectangle :
    (R.l_star, R.y_star) ∈ interior R.localRectangle := by
  obtain ⟨hp, hw⟩ := R.contact_parameters_mem
  rw [ODERootData.localRectangle, interior_prod_eq, interior_Icc, interior_Icc,
    ← R.openingY_sum]
  exact ⟨(C.strictMonoOn_Λ.mono localPhases_subset_pricePhases).mapsTo_Ioo hp,
    (strictMonoOn_openingY.mono (localOpenings_subset.trans Ioo_subset_Icc_self)).mapsTo_Ioo hw⟩

theorem contact_mem_localRectangle : (R.l_star, R.y_star) ∈ R.localRectangle :=
  interior_subset C.contact_mem_interior_localRectangle

theorem Λ_local_right_lt_one : R.Λ (-0.2823) < 1 := by
  rw [C.Λ_eq (by norm_num [phaseGrid] : (-0.2823 : ℝ) ∈ phaseGrid)]
  exact C.local_right_check

theorem local_visit_range : Icc (R.Λ (-0.2855)) (R.Λ (-0.2823)) ⊆ Ioo R.b_star 1 :=
  Icc_subset_Ioo (C.strictMonoOn_Λ (by norm_num [pricePhases])
    (by norm_num [pricePhases]) (by norm_num)) C.Λ_local_right_lt_one

theorem l_star_lt_one : R.l_star < 1 :=
  (C.local_visit_range C.contact_mem_localRectangle.1).2

theorem local_cell (hθ : θ ∈ localPhases) (hw : w ∈ localOpenings) :
    R.localAngle θ w ∈ Ioo (-0.31 : ℝ) 0.806 ∧ ContactTest (R.localEntry θ w) := by
  obtain ⟨i, hi⟩ := exists_mem_cell (n := 32) (by decide) hθ
  obtain ⟨j, hj⟩ := exists_mem_cell (n := 32) (by decide) hw
  exact C.local_cell_check i j θ hi w hj

theorem localRectangle_curvature (h : (l, y) ∈ R.localRectangle) :
    R.AffineSmooth l y ∧ ContactTest (fun i j => R.affineHessian l y i j) := by
  obtain ⟨⟨θ, hθ, rfl⟩, ⟨w, hw, rfl⟩⟩ := C.mem_localRectangle_iff.mp h
  obtain ⟨hz, ht⟩ := C.local_cell hθ hw
  have hp := localPhases_subset hθ
  have ho := localOpenings_subset hw
  rw [C.localEntry_eq hp ho hz] at ht
  exact ⟨C.affineSmooth_of_localAngle hp ho hz, ht⟩

theorem affineAngle_domain (h : (l, y) ∈ R.localRectangle) :
    |R.affineAngle l y| ≤ π / 2 :=
  abs_le.mpr (smoothAngles_subset (Ioo_subset_Icc_self (C.localRectangle_curvature h).1.2.2))

variable {i : ℝ × ℝ} {u : ℝ}

theorem contact_segment_mem (h : (R.l_star, R.y_star) + i ∈ R.localRectangle)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (R.l_star + u * i.1, R.y_star + u * i.2) ∈ R.localRectangle :=
  R.convex_localRectangle.add_smul_mem C.contact_mem_localRectangle h hu

theorem deriv2_contact_segment_neg (h : (R.l_star, R.y_star) + i ∈ R.localRectangle)
    (hi : i ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (deriv (R.affineHLine R.l_star R.y_star i)) u < 0 := by
  obtain ⟨hs, ht⟩ := C.localRectangle_curvature (C.contact_segment_mem h hu)
  exact C.deriv2_affineHLine_neg hi hs ht

theorem strictAntiOn_deriv_contact_segment (h : (R.l_star, R.y_star) + i ∈ R.localRectangle)
    (hi : i ≠ 0) :
    StrictAntiOn (deriv (R.affineHLine R.l_star R.y_star i)) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_
    (fun _ hu => C.deriv2_contact_segment_neg h hi (interior_subset hu))
  intro u hu
  have hs := (C.localRectangle_curvature (C.contact_segment_mem h hu)).1
  exact (C.hasDerivAt_deriv_affineHLine i hs).continuousAt.continuousWithinAt

theorem deriv_contact_segment_neg (h : (R.l_star, R.y_star) + i ∈ R.localRectangle)
    (hi : i ≠ 0) (hu : u ∈ Ioc (0 : ℝ) 1) :
    deriv (R.affineHLine R.l_star R.y_star i) u < 0 :=
  (C.strictAntiOn_deriv_contact_segment h hi (left_mem_Icc.mpr zero_le_one)
    (Ioc_subset_Icc_self hu) hu.1).trans_eq (C.deriv_affineHLine_contact i)

theorem strictAntiOn_contact_segment (h : (R.l_star, R.y_star) + i ∈ R.localRectangle)
    (hi : i ≠ 0) : StrictAntiOn (R.affineHLine R.l_star R.y_star i) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro u hu
    have hs := (C.localRectangle_curvature (C.contact_segment_mem h hu)).1
    exact (C.hasDerivAt_affineHLine i hs).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun _ hu => C.deriv_contact_segment_neg h hi (Ioo_subset_Ioc_self hu)

theorem affineH_neg (h : (l, y) ∈ R.localRectangle) (hne : (l, y) ≠ (R.l_star, R.y_star)) :
    R.affineH l y < 0 := by
  have hend : (R.l_star, R.y_star) + ((l, y) - (R.l_star, R.y_star)) ∈ R.localRectangle := by
    simpa using h
  have hlt := C.strictAntiOn_contact_segment hend (sub_ne_zero.mpr hne)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simpa [ODERootData.affineHLine, C.affineH_contact_zero] using hlt

theorem affineH_eq_zero_iff (h : (l, y) ∈ R.localRectangle) :
    R.affineH l y = 0 ↔ (l, y) = (R.l_star, R.y_star) := by
  constructor
  · exact fun he => by_contra fun hne => (C.affineH_neg h hne).ne he
  · intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact C.affineH_contact_zero

theorem affineH_nonpos (h : (l, y) ∈ R.localRectangle) : R.affineH l y ≤ 0 := by
  rcases eq_or_ne (l, y) (R.l_star, R.y_star) with he | hne
  · exact ((C.affineH_eq_zero_iff h).mpr he).le
  · exact (C.affineH_neg h hne).le

theorem outward_local_image (h : (l, y) ∈ R.localRectangle) :
    ∃ z, |z| ≤ π / 2 ∧ R.H l y z ≤ 0 :=
  ⟨R.affineAngle l y, C.affineAngle_domain h, C.affineH_nonpos h⟩

end UpperNumericCertificate
end DelaunayStretch
