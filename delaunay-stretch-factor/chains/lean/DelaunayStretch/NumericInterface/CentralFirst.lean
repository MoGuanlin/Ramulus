module

public import DelaunayStretch.NumericInterface.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

variable {a b r u : ℝ}

theorem cellPoint_mem {n i : ℕ} (hab : a ≤ b) (hn : 0 < n) (hi : i ≤ n) :
    cellPoint a b n i ∈ Icc a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sub_nonneg.mpr hab
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hdiv : (b - a) * i / n ≤ b - a :=
    (div_le_iff₀ hn').mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) h)
  unfold cellPoint
  linarith only [hdiv]

theorem exists_mem_cell {n : ℕ} (hn : 0 < n) (hr : r ∈ Icc a b) :
    ∃ i : Fin n, r ∈ Icc (cellPoint a b n i.val) (cellPoint a b n (i.val + 1)) := by
  let p := cellPoint a b n
  have h₀ : p 0 ≤ r := by simpa [p, cellPoint] using hr.1
  have hₙ : r ≤ p n := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simpa [p, cellPoint, mul_div_cancel_right₀ _ hn'] using hr.2
  suffices ∀ k : ℕ, 0 < k → r ≤ p k → ∃ i : Fin k, r ∈ Icc (p i.val) (p (i.val + 1)) from
    this n hn hₙ
  intro k
  induction k with
  | zero => exact fun hk => (lt_irrefl _ hk).elim
  | succ k ih =>
    intro _ hk
    by_cases h : p k ≤ r
    · exact ⟨Fin.last k, h, hk⟩
    have hk' : 0 < k := Nat.pos_of_ne_zero (fun he => h (he.symm ▸ h₀))
    obtain ⟨i, hi⟩ := ih hk' (le_of_not_ge h)
    exact ⟨i.castSucc, hi⟩

theorem inCenterHull_iff (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 5) :
    InCenterHull a b u ↔ u ∈ Icc (centerU b) (centerU a) := by
  have ha' := (abs_of_nonneg ha).trans_le (hab.trans hb)
  have hb' := (abs_of_nonneg (ha.trans hab)).trans_le hb
  have hw : |a| ≤ 1 := ha'.trans (by norm_num)
  have hv : |b| ≤ 1 := hb'.trans (by norm_num)
  rw [InCenterHull, ← openingB_two_mul_centerU hv, ← openingB_two_mul_centerU hw]
  have hu : 2 * u ∈ Icc (1.45 : ℝ) 1.49 → (openingB (2 * u) ∈
      Icc (openingB (2 * centerU b)) (openingB (2 * centerU a)) ↔
      u ∈ Icc (centerU b) (centerU a)) := by
    intro h
    have hu' : 2 * u ∈ Icc 0 (π / 2) := ⟨by linarith [h.1], by linarith [h.2, pi_gt_three]⟩
    rw [mem_Icc, strictMonoOn_openingB.le_iff_le
      (Ico_subset_Icc_self (two_mul_centerU_mem hv)) hu',
      strictMonoOn_openingB.le_iff_le hu' (Ico_subset_Icc_self (two_mul_centerU_mem hw)),
      mul_le_mul_iff_right₀ zero_lt_two, mul_le_mul_iff_right₀ zero_lt_two, mem_Icc]
  refine ⟨fun h => (hu h.1).mp h.2, fun h => ?_⟩
  have h' : 2 * u ∈ Icc (1.45 : ℝ) 1.49 :=
    ⟨by linarith [h.1, (centerU_mem_central hb').1],
      by linarith [h.2, (centerU_mem_central ha').2]⟩
  exact ⟨h', (hu h').mpr h⟩

def centerZ (η r : ℝ) : ℝ := centerU r + η * r / 2

def zPlus : ℝ → ℝ := centerZ 1
def zMinus : ℝ → ℝ := centerZ (-1)

theorem zPlus_eq (r : ℝ) : zPlus r = centerU r + r / 2 := by
  simp [zPlus, centerZ]

theorem zMinus_eq (r : ℝ) : zMinus r = centerU r - r / 2 := by
  simp [zMinus, centerZ, neg_div, sub_eq_add_neg]

theorem zPlus_add_zMinus (hr : r ∈ Icc (0 : ℝ) 1) :
    zPlus r + zMinus r = opening (openingRatio r) := by
  rw [zPlus_eq, zMinus_eq, centerU_eq hr]
  ring

theorem hasDerivAt_centerZ (η : ℝ) (hr : |r| < 1) :
    HasDerivAt (centerZ η) (deriv centerU r + η / 2) r := by
  have hu := (hasDerivAt_centerU hr).differentiableAt.hasDerivAt
  exact (hu.add (((hasDerivAt_id' r).const_mul η).div_const 2)).congr_deriv (by rw [mul_one])

end Calibration

namespace ODERootData

variable (R : ODERootData)

def KTerm (η r : ℝ) : ℝ := (1 + η * r) * R.A (centerZ η r)

def K (r : ℝ) : ℝ := R.KTerm 1 r + R.KTerm (-1) r

theorem K_eq (r : ℝ) :
    R.K r = (1 + r) * R.A (zPlus r) + (1 - r) * R.A (zMinus r) := by
  simp [K, KTerm, zPlus, zMinus, sub_eq_add_neg]

theorem centerZ_zero (η : ℝ) : centerZ η 0 = R.D := by
  simp [centerZ, R.centerU_zero]

theorem K_zero : R.K 0 = 0 := by
  simp [K, KTerm, R.centerZ_zero, R.A_D]

theorem K_div {r : ℝ} (hr : 0 ≤ r) :
    R.K r / (1 + r) = R.A (zPlus r) + openingRatio r * R.A (zMinus r) := by
  rw [K_eq, add_div, mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg zero_lt_one hr).ne',
    openingRatio, div_mul_eq_mul_div]

def KTermSlope (η r : ℝ) : ℝ :=
  η * R.A (centerZ η r) +
    (1 + η * r) * (deriv R.A (centerZ η r) * (deriv centerU r + η / 2))

def KTermCurvature (η r : ℝ) : ℝ :=
  let z := centerZ η r
  let zp := deriv centerU r + η / 2
  2 * η * deriv R.A z * zp +
    (1 + η * r) * (deriv (deriv R.A) z * zp ^ 2 + deriv R.A z * deriv (deriv centerU) r)

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {η r z : ℝ}
include C

theorem hasDerivAt_KTerm (hr : |r| < 1) (hz : centerZ η r ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt (R.KTerm η) (R.KTermSlope η r) r := by
  have hw := ((hasDerivAt_id' r).const_mul η).const_add 1
  have hA := (C.hasDerivAt_A hz).differentiableAt.hasDerivAt.comp r (hasDerivAt_centerZ η hr)
  exact (hw.mul hA).congr_deriv (by rw [mul_one]; rfl)

theorem hasDerivAt_KTermSlope (hr : |r| < 1) (hz : centerZ η r ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt (R.KTermSlope η) (R.KTermCurvature η r) r := by
  have hw := ((hasDerivAt_id' r).const_mul η).const_add 1
  have hd := hasDerivAt_centerZ η hr
  have hA := (C.hasDerivAt_A hz).differentiableAt.hasDerivAt.comp r hd
  have hp := (C.hasDerivAt_deriv_A hz).differentiableAt.hasDerivAt.comp r hd
  have hzp := (hasDerivAt_deriv_centerU hr).differentiableAt.hasDerivAt.add_const (η / 2)
  refine ((hA.const_mul η).add (hw.mul (hp.mul hzp))).congr_deriv ?_
  simp only [ODERootData.KTermCurvature, Function.comp_apply, Pi.mul_apply]
  ring

theorem hasDerivAt_K_of_angles (hr : |r| < 1) (hp : zPlus r ∈ Ioo (-0.31 : ℝ) 0.806)
    (hm : zMinus r ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt R.K (R.KTermSlope 1 r + R.KTermSlope (-1) r) r :=
  (C.hasDerivAt_KTerm hr hp).add (C.hasDerivAt_KTerm hr hm)

theorem hasDerivAt_deriv_K_of_angles (hr : |r| < 1) (hp : zPlus r ∈ Ioo (-0.31 : ℝ) 0.806)
    (hm : zMinus r ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt (deriv R.K) (R.KTermCurvature 1 r + R.KTermCurvature (-1) r) r := by
  have he := isOpen_Ioo.eventually_mem (show r ∈ Ioo (-1 : ℝ) 1 from abs_lt.mp hr)
  have he₁ := (hasDerivAt_centerZ 1 hr).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp)
  have he₂ := (hasDerivAt_centerZ (-1) hr).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hm)
  refine ((C.hasDerivAt_KTermSlope hr hp).add
    (C.hasDerivAt_KTermSlope hr hm)).congr_of_eventuallyEq ?_
  filter_upwards [he, he₁, he₂] with s hs hs₁ hs₂
  exact (C.hasDerivAt_K_of_angles (abs_lt.mpr hs) hs₁ hs₂).deriv

theorem hasDerivAt_K_zero : HasDerivAt R.K 0 0 := by
  have h (e : ℝ) : centerZ e 0 ∈ Ioo (-0.31 : ℝ) 0.806 := by
    rw [R.centerZ_zero]
    exact ⟨by linarith [R.D_mem.1], by linarith [R.D_bounds.2]⟩
  refine (C.hasDerivAt_K_of_angles (by simp) (h 1) (h (-1))).congr_deriv ?_
  simp only [ODERootData.KTermSlope, R.centerZ_zero, R.A_D, deriv_centerU_zero]
  ring

theorem deriv_K_zero : deriv R.K 0 = 0 := C.hasDerivAt_K_zero.deriv

theorem Ajet_eq (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    Ajet R.U_star z (R.sigma (-z)) = (deriv R.A z, deriv (deriv R.A) z) := by
  have hθ := neg_mem_pricePhases (Ioo_subset_Icc_self hz)
  rw [Ajet, ← C.Λ_eq (pricePhases_subset_grid hθ), (C.hasDerivAt_A hz).deriv,
    (C.hasDerivAt_deriv_A hz).deriv, (C.hasDerivAt_Λ hθ).deriv]

theorem centralFirstTerm_eq (hr : |r| < 1) (hz : centerZ η r ∈ Ioo (-0.31 : ℝ) 0.806) :
    R.centralFirstTerm r (centerU r) η = R.KTermCurvature η r := by
  unfold centerZ at hz
  simp only [ODERootData.centralFirstTerm, centerJet_eq hr, C.Ajet_eq hz,
    ODERootData.KTermCurvature, centerZ, sq, mul_assoc]

theorem central_first_slab (hr : r ∈ Icc (0 : ℝ) (1 / 7)) :
    zPlus r ∈ Ioo (-0.31 : ℝ) 0.806 ∧ zMinus r ∈ Ioo (-0.31 : ℝ) 0.806 ∧
    R.centralFirstTerm r (centerU r) (-1) + R.centralFirstTerm r (centerU r) 1 < 0 := by
  obtain ⟨i, hi⟩ := exists_mem_cell (n := 512) (by decide) hr
  have ha := (cellPoint_mem (hr.1.trans hr.2) (by decide) i.isLt.le).1
  have hb := (cellPoint_mem (hr.1.trans hr.2) (by decide) (Nat.succ_le_of_lt i.isLt)).2
  have hu := (inCenterHull_iff ha (hi.1.trans hi.2) (hb.trans (by norm_num))).mpr
    (center_slab ha (hb.trans_lt (by norm_num)) hi).1
  rw [zPlus_eq, zMinus_eq]
  exact C.central_first_check i r hi (centerU r) hu

theorem central_first_angles (hr : r ∈ Icc (0 : ℝ) (1 / 7)) :
    zPlus r ∈ smoothAngles ∧ zMinus r ∈ smoothAngles := by
  obtain ⟨hp, hm, _⟩ := C.central_first_slab hr
  exact ⟨Ioo_subset_Icc_self hp, Ioo_subset_Icc_self hm⟩

theorem central_first_domain (hr : r ∈ Icc (0 : ℝ) (1 / 7)) :
    |zPlus r| ≤ π / 2 ∧ |zMinus r| ≤ π / 2 := by
  obtain ⟨hp, hm⟩ := C.central_first_angles hr
  exact ⟨abs_le.mpr (smoothAngles_subset hp), abs_le.mpr (smoothAngles_subset hm)⟩

theorem hasDerivAt_K (hr : r ∈ Icc (0 : ℝ) (1 / 7)) :
    HasDerivAt R.K (R.KTermSlope 1 r + R.KTermSlope (-1) r) r := by
  obtain ⟨hp, hm, _⟩ := C.central_first_slab hr
  exact C.hasDerivAt_K_of_angles ((abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt (by norm_num))) hp hm

theorem hasDerivAt_deriv_K (hr : r ∈ Icc (0 : ℝ) (1 / 7)) :
    HasDerivAt (deriv R.K) (R.KTermCurvature 1 r + R.KTermCurvature (-1) r) r := by
  obtain ⟨hp, hm, _⟩ := C.central_first_slab hr
  exact C.hasDerivAt_deriv_K_of_angles
    ((abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt (by norm_num))) hp hm

theorem deriv2_K_neg (hr : r ∈ Icc (0 : ℝ) (1 / 7)) : deriv (deriv R.K) r < 0 := by
  obtain ⟨hp, hm, hdd⟩ := C.central_first_slab hr
  have h : |r| < 1 := (abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt (by norm_num))
  rw [(C.hasDerivAt_deriv_K hr).deriv, add_comm, ← C.centralFirstTerm_eq h hm,
    ← C.centralFirstTerm_eq h hp]
  exact hdd

theorem strictAntiOn_deriv_K : StrictAntiOn (deriv R.K) (Icc 0 (1 / 7)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ h => (C.hasDerivAt_deriv_K h).continuousAt.continuousWithinAt)
    fun _ h => C.deriv2_K_neg (interior_subset h)

theorem deriv_K_neg (hr : r ∈ Ioc (0 : ℝ) (1 / 7)) : deriv R.K r < 0 :=
  (C.strictAntiOn_deriv_K (left_mem_Icc.mpr (hr.1.le.trans hr.2))
    (Ioc_subset_Icc_self hr) hr.1).trans_eq C.deriv_K_zero

theorem strictAntiOn_K : StrictAntiOn R.K (Icc 0 (1 / 7)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ h => (C.hasDerivAt_K h).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact fun _ h => C.deriv_K_neg (Ioo_subset_Ioc_self h)

theorem K_neg (hr : r ∈ Ioc (0 : ℝ) (1 / 7)) : R.K r < 0 :=
  (C.strictAntiOn_K (left_mem_Icc.mpr (hr.1.le.trans hr.2))
    (Ioc_subset_Icc_self hr) hr.1).trans_eq R.K_zero

theorem central_first (hr : r ∈ Icc (0 : ℝ) (1 / 7)) : R.K r ≤ 0 :=
  (C.strictAntiOn_K.antitoneOn (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1).trans_eq R.K_zero

theorem central_first_price {l : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 7)) (hl : l ∈ Icc (-1 : ℝ) 1) :
    1 + R.g l - R.U_star * (1 + l) * sin (zPlus r) + openingRatio r * R.A (zMinus r) ≤ 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (C.central_first hr) (add_nonneg zero_le_one hr.1)
  rw [R.K_div hr.1] at h
  exact (add_le_add_left (C.support hl (C.central_first_domain hr).1) _).trans h

end UpperNumericCertificate
end DelaunayStretch
