module

public import DelaunayChains.SaturatedGates.GateAngles
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open scoped Real

variable (M : Pt) (φ : ℝ) {h : ℝ} (hh : 0 < h)

theorem pencil_straddle_iff (hh : 0 < h) :
    let v := h • unitDirection (φ + π / 2)
    0 < y (M + v) ∧ y (M - v) < 0 ↔ |y M / h| < Real.cos φ := by
  change 0 < y M + h * Real.sin (φ + π / 2) ∧ y M - h * Real.sin (φ + π / 2) < 0 ↔ _
  rw [Real.sin_add_pi_div_two, abs_div, abs_of_pos hh, div_lt_iff₀' hh, abs_lt,
    sub_neg, neg_lt_iff_pos_add]

theorem pencil_chord (hh : 0 < h) :
    let v := h • unitDirection (φ + π / 2)
    midpoint ℝ (M + v) (M - v) = M ∧ dist (M + v) (M - v) = 2 * h := by
  refine ⟨midpoint_add_sub ℝ _ _, ?_⟩
  rw [dist_eq_norm, sub_eq_add_neg M, add_sub_add_left_eq_sub, sub_neg_eq_add,
    ← add_smul, norm_smul, norm_unitDirection, mul_one,
    Real.norm_of_nonneg (add_nonneg hh.le hh.le), two_mul]

theorem pencil_realization (m : ℝ) {η : ℝ} (hh : 0 < h) (hη : |η| < Real.cos φ) :
    let P : Pt := !₂[m, h * η]
    let v := h • unitDirection (φ + π / 2)
    0 < y (P + v) ∧ y (P - v) < 0 := by
  apply (pencil_straddle_iff !₂[m, h * η] φ hh).mpr
  change |h * η / h| < _
  rwa [mul_div_cancel_left₀ _ hh.ne']

def pencilDisk (X : ℝ) : Disk where
  center := M + X • unitDirection φ
  radius := Real.sqrt (X ^ 2 + h ^ 2)
  radius_pos := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hh))

theorem pencilDisk_on (X : ℝ) :
    let v := h • unitDirection (φ + π / 2)
    M + v ∈ (pencilDisk M φ hh X).circle ∧ M - v ∈ (pencilDisk M φ hh X).circle := by
  have hd (t : ℝ) (ht : t ^ 2 = h ^ 2) :
      M + t • unitDirection (φ + π / 2) ∈ (pencilDisk M φ hh X).circle := by
    rw [Disk.mem_circle]
    change dist _ (M + X • unitDirection φ) = Real.sqrt _
    rw [← ht, ← dist_sq_frame M φ X t, Real.sqrt_sq dist_nonneg]
  exact ⟨hd h rfl, by simpa only [neg_smul, sub_eq_add_neg] using hd (-h) (neg_sq h)⟩

variable {φ} (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2))
include hφ

theorem pencilDisk_centers : StrictMono fun X => x (pencilDisk M φ hh X).center := by
  intro X Y hXY
  exact add_lt_add_right (mul_lt_mul_of_pos_right hXY (Real.cos_pos_of_mem_Ioo hφ)) (x M)

theorem mem_pencil_iff (O : Disk) (hh : 0 < h) :
    let v := h • unitDirection (φ + π / 2)
    M + v ∈ O.circle ∧ M - v ∈ O.circle ↔ ∃! X, O = pencilDisk M φ hh X := by
  intro v
  constructor
  · rintro ⟨ha, hb⟩
    have hd := congrArg (fun t : ℝ => t ^ 2)
      (((O.mem_circle _).mp ha).trans ((O.mem_circle _).mp hb).symm)
    simp only [dist_sq_coordinates] at hd
    change (x M + h * Real.cos (φ + π / 2) - x O.center) ^ 2 +
        (y M + h * Real.sin (φ + π / 2) - y O.center) ^ 2 =
      (x M - h * Real.cos (φ + π / 2) - x O.center) ^ 2 +
        (y M - h * Real.sin (φ + π / 2) - y O.center) ^ 2 at hd
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hd
    have hbisc : (x O.center - x M) * Real.sin φ = (y O.center - y M) * Real.cos φ := by
      apply mul_left_cancel₀ hh.ne'
      linear_combination hd / 4
    let X := (x O.center - x M) / Real.cos φ
    have hc : O.center = (pencilDisk M φ hh X).center := by
      have hcos := (Real.cos_pos_of_mem_Ioo hφ).ne'
      apply PiLp.ext
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · change x O.center = x M + (x O.center - x M) / Real.cos φ * Real.cos φ
        rw [div_mul_cancel₀ _ hcos, add_sub_cancel]
      · change y O.center = y M + (x O.center - x M) / Real.cos φ * Real.sin φ
        rw [div_mul_eq_mul_div₀, hbisc, mul_div_cancel_right₀ _ hcos, add_sub_cancel]
    have hr := (O.mem_circle _).mp ha
    rw [hc, ((pencilDisk M φ hh X).mem_circle _).mp (pencilDisk_on M φ hh X).1] at hr
    refine ⟨X, ?_, fun Y he => (pencilDisk_centers M hh hφ).injective ?_⟩
    · cases O
      exact Disk.mk.injEq .. |>.mpr ⟨hc, hr.symm⟩
    · exact congrArg x ((congrArg Disk.center he).symm.trans hc)
  · rintro ⟨X, rfl, _⟩
    exact pencilDisk_on M φ hh X

theorem pencilDisk_inter {X Y : ℝ} (hne : X ≠ Y) :
    let v := h • unitDirection (φ + π / 2)
    (pencilDisk M φ hh X).circle ∩ (pencilDisk M φ hh Y).circle = {M + v, M - v} := by
  have hc := (pencilDisk_centers M hh hφ).injective.ne hne
  have hv := (pencil_chord M φ hh).2
  have hp := dist_pos.mp (hv.symm ▸ mul_pos two_pos hh)
  exact circle_inter_prescribed (fun he => hc (congrArg x he)) hp
    ⟨(pencilDisk_on M φ hh X).1, (pencilDisk_on M φ hh Y).1⟩
    ⟨(pencilDisk_on M φ hh X).2, (pencilDisk_on M φ hh Y).2⟩

end DelaunayChains.SaturatedGates
