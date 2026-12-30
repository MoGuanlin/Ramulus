module

public import DelaunayStretch.NumericInterface.OutwardBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.UpperNumericCertificate
open Real Set Calibration

variable {R : ODERootData} (C : UpperNumericCertificate R) {l θ w y z : ℝ}
include C

theorem outward_line (hl : l ∈ Icc (-1 : ℝ) (-0.42)) (hw : w ∈ outwardOpenings) :
    ∃ n, |outwardAngle n| ≤ π / 2 ∧ R.H l (openingY w) (outwardAngle n) < 0 := by
  obtain ⟨p, q, a, b, n, _, hs, hv, hu, hbox⟩ := C.outward_line_check.exists_cell hl hw
  exact ⟨n, R.outward_line_leaf hs hv hu hbox hl.2⟩

theorem outward_poly (hl : l ∈ Icc (-0.42) R.b_star) (hw : w ∈ outwardOpenings) :
    ∃ n, |outwardAngle n| ≤ π / 2 ∧ R.H l (openingY w) (outwardAngle n) < 0 := by
  have he : l ∈ Icc (-0.42 : ℝ) 0.5 := ⟨hl.1, hl.2.trans C.b_star_mem.2.le⟩
  obtain ⟨p, q, a, b, n, _, hs, hv, hu, hbox⟩ := C.outward_poly_check.exists_cell he hw
  exact ⟨n, R.outward_poly_leaf hs hv hu hbox hl⟩

theorem outward_analytic (hθ : θ ∈ pricePhases) (hw : w ∈ outwardOpenings)
    (hout : (R.Λ θ, openingY w) ∉ R.localRectangle) :
    ∃ n, |outwardAngle n| ≤ π / 2 ∧ R.H (R.Λ θ) (openingY w) (outwardAngle n) < 0 := by
  obtain ⟨p, q, a, b, n, hp, hs, hv, hu, hbox⟩ :=
    C.outward_analytic_check.exists_cell hθ hw (fun ht hw' => hout (C.mem_localRectangle ht hw'))
  exact ⟨n, C.outward_analytic_leaf hs hp hv hu hbox⟩

theorem outward_nonlocal_angle (hl : l ∈ Icc (-1 : ℝ) 1) (hw : w ∈ outwardOpenings)
    (hout : (l, openingY w) ∉ R.localRectangle) :
    ∃ n, |outwardAngle n| ≤ π / 2 ∧ R.H l (openingY w) (outwardAngle n) < 0 := by
  rcases Icc_subset_Icc_union_Icc (b := -0.42) hl with hv | hv
  · exact C.outward_line hv hw
  rcases Icc_subset_Icc_union_Icc (b := R.b_star) hv with hv | hv
  · exact C.outward_poly hv hw
  have ha := C.price_subset_analyticRange hv
  rw [← C.Λ_image] at ha
  obtain ⟨θ, hθ, rfl⟩ := ha
  exact C.outward_analytic hθ hw hout

theorem outward_nonlocal (hl : l ∈ Icc (-1 : ℝ) 1) (hw : w ∈ outwardOpenings)
    (hout : (l, openingY w) ∉ R.localRectangle) :
    ∃ z, |z| ≤ π / 2 ∧ R.H l (openingY w) z < 0 := by
  obtain ⟨n, hn⟩ := C.outward_nonlocal_angle hl hw hout
  exact ⟨outwardAngle n, hn⟩

theorem outward (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (2 / 3)) :
    ∃ z, |z| ≤ π / 2 ∧ R.H l y z ≤ 0 :=
  C.outward_of_nonlocal hl hy fun _ hw => C.outward_nonlocal hl hw

theorem outward_price (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (2 / 3)) :
    ∃ z, |z| ≤ π / 2 ∧
      1 - R.g l + y * R.A z ≤ R.U_star * (1 - l) * sin (opening y - z) := by
  obtain ⟨z, hz, h⟩ := C.outward hl hy
  unfold ODERootData.H at h
  exact ⟨z, hz, by linarith only [h]⟩

theorem Λ_q_mem : R.Λ R.q ∈ Ioo (0 : ℝ) 1 := by
  have hq := R.rootPhases_subset R.q_mem
  have hb : 0 < R.b_star := lt_trans (by norm_num) C.b_star_mem.1
  exact ⟨hb.trans_le (C.Λ_mem_analyticRange hq).1,
    (C.strictMonoOn_Λ hq R.p_mem_pricePhases R.phase_order.2.1).trans C.l_star_lt_one⟩

end DelaunayStretch.UpperNumericCertificate
