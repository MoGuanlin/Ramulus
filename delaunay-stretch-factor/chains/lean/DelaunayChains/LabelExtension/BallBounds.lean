import DelaunayChains.LabelExtension.CurveMotion
import DelaunayChains.LabelExtension.BoundarySites

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def midpointRadius (b : ℝ → ℝ) (l r : ℝ) : ℝ :=
  max (b ((l + r) / 2) - b l) (b r - b ((l + r) / 2))

@[simp] theorem midpointRadius_self (b : ℝ → ℝ) (s : ℝ) : midpointRadius b s s = 0 := by
  simp [midpointRadius]

namespace CurveMotion

variable {z v : ℝ → Pt} {b speed : ℝ → ℝ} (h : CurveMotion z b v speed) {s t : ℝ}
include h

theorem dist_le_value_sub (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    dist (z t) (z s) ≤ b t - b s := by
  have hI := Icc_subset_Icc hs.1 ht.2
  have hz (u : ℝ) (hu : u ∈ Icc s t) :=
    ((h u (hI hu)).point_deriv.sub_const (z s)).mono hI
  have hb (u : ℝ) (hu : u ∈ Icc s t) :=
    ((h u (hI hu)).value_deriv.sub_const (b s)).mono hI
  rw [dist_eq_norm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun u hu => (hz u hu).continuousWithinAt)
    (fun u hu => (hz u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (by simp)
    (fun u hu => (hb u hu).continuousWithinAt)
    (fun u hu => (hb u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) ?_ (right_mem_Icc.mpr hst)
  intro u hu
  have hm := h u (hI (Ico_subset_Icc_self hu))
  rw [norm_smul, hm.unit, mul_one, Real.norm_of_nonneg hm.speed_pos.le]

theorem dist_point_le_dist_value (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (z s) (z t) ≤ dist (b s) (b t) := by
  rcases le_total t s with hts | hst
  · rw [Real.dist_eq]
    exact (h.dist_le_value_sub ht hs hts).trans (le_abs_self _)
  · rw [dist_comm, dist_comm (b s), Real.dist_eq]
    exact (h.dist_le_value_sub hs ht hst).trans (le_abs_self _)

theorem midpoint_bounds {l r a : ℝ} (hI : Icc l r ⊆ Icc (0 : ℝ) 1)
    (ha : midpointRadius b l r ≤ a) (hs : s ∈ Icc l r) :
    dist (z s) (z ((l + r) / 2)) ≤ a ∧ dist (b s) (b ((l + r) / 2)) ≤ a := by
  have hm : (l + r) / 2 ∈ Icc l r := by
    constructor <;> linarith only [hs.1, hs.2]
  have hb := (h.strictMonoOn_value.monotoneOn.mono hI).mapsTo_Icc hs
  obtain ⟨hl, hr⟩ := max_le_iff.mp ha
  suffices hd : dist (b s) (b ((l + r) / 2)) ≤ a from
    ⟨(h.dist_point_le_dist_value (hI hs) (hI hm)).trans hd, hd⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(sub_le_sub hb.2 le_rfl).trans hr, (sub_le_sub le_rfl hb.1).trans hl⟩

theorem midpointRadius_nonneg {l r : ℝ} (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hlr : l ≤ r) :
    0 ≤ midpointRadius b l r :=
  dist_nonneg.trans (h.midpoint_bounds hI le_rfl (left_mem_Icc.mpr hlr)).2

end CurveMotion

def rayDistance (z : Pt) : ℝ := √(x z ^ 2 + max 0 (1 - |y z|) ^ 2)

theorem rayDistance_le_dist (z : Pt) {Y : Pt} (hY : Y ∈ axialRays) :
    rayDistance z ≤ dist z Y := by
  have hm : max 0 (1 - |y z|) ≤ |y z - y Y| := by
    rw [abs_sub_comm]
    exact max_le (abs_nonneg _) ((sub_le_sub hY.2 le_rfl).trans (abs_sub_abs_le_abs_sub ..))
  refine sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
  rw [dist_sq_coordinates, hY.1, sub_zero]
  exact add_le_add le_rfl (((sq_le_sq₀ (le_max_left ..) (abs_nonneg _)).mpr hm).trans_eq
    (sq_abs _))

theorem infDist_axialRays (z : Pt) : Metric.infDist z axialRays = rayDistance z := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 1 ≤ |u| ∧ |y z - u| = max 0 (1 - |y z|) := by
    rcases le_total 1 |y z| with h | h
    · exact ⟨y z, h, by rw [sub_self, abs_zero, max_eq_left (sub_nonpos.mpr h)]⟩
    rw [max_eq_right (sub_nonneg.mpr h)]
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rcases le_total 0 (y z) with hp | hn
    · exact ⟨1, by simp, by rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_sub, abs_of_nonneg hp]⟩
    · refine ⟨-1, by simp, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos hn]
      ring
  let Y : Pt := !₂[0, u]
  have hY : Y ∈ axialRays := ⟨rfl, hu⟩
  have hd := dist_sq_coordinates z Y
  rw [hY.1, sub_zero, show y Y = u from rfl, ← sq_abs (y z - u), he] at hd
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hY).trans_eq ?_)
    ((Metric.le_infDist ⟨Y, hY⟩).mpr fun _ => rayDistance_le_dist z)
  rw [rayDistance, ← hd, Real.sqrt_sq dist_nonneg]

end DelaunayChains.LabelExtension
