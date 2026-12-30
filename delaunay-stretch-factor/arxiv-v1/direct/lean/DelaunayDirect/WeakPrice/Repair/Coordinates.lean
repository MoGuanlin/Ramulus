module

public import DelaunayDirect.WeakPrice.Repair.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped Topology

variable {W k U R τ p : ℝ}

theorem t_mem (hW : 0 < W) : t W ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold t; positivity, (div_lt_one (by positivity : 0 < 1 + W)).mpr (by linarith)⟩

theorem a_t (hW : 0 < W) : a (t W) = 2 * arctan W := by
  have he : t W / (1 - t W) = W⁻¹ := by
    rw [div_eq_iff (sub_pos.mpr (t_mem hW).2).ne']
    unfold t; field_simp; ring
  rw [a, φ, ite_eq_right (t_mem hW).2.ne, he, arctan_inv_of_pos hW]
  ring

theorem angle_coefficients (hW : 0 < W) :
    sin (a (t W)) = x W ∧ cos (a (t W)) = c W ∧
    ell (t W) = x W ∧ cosPhi (t W) = -c W := by
  rw [a_t hW, sin_two_mul, cos_two_mul, cos_sq_arctan, sin_arctan, cos_arctan]
  have hs : 0 < 1 + W ^ 2 := by positivity
  have hl : lambda (t W) = (1 + W ^ 2) / (1 + W) ^ 2 := by
    unfold lambda t; field_simp; ring
  rw [ell, cosPhi, hl, x, c, t]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, div_mul_div_comm, ← sq, sq_sqrt hs.le]
    ring
  all_goals field_simp; ring

theorem d_pos (hR : |R| < 1) : 0 < d R := by
  rw [d, sub_pos, ← sq_abs]
  exact pow_lt_one₀ (abs_nonneg _) hR (by decide)

theorem hasDerivAt_t (hW : 0 < W) : HasDerivAt t (-(t W) ^ 2) W := by
  refine ((hasDerivAt_const W (1 : ℝ)).fun_div ((hasDerivAt_id' W).const_add 1)
    (by dsimp; positivity)).congr_deriv ?_
  simp [t, div_eq_mul_inv]

theorem hasDerivAt_tanh (U : ℝ) : HasDerivAt tanh (d (tanh U)) U := by
  have hc := (cosh_pos U).ne'
  rw [funext Real.tanh_eq_sinh_div_cosh]
  refine ((hasDerivAt_sinh U).fun_div (hasDerivAt_cosh U) hc).congr_deriv ?_
  change _ = d (sinh U / cosh U)
  unfold d; field_simp

theorem hasDerivAt_u (hR : |R| < 1) : HasDerivAt u (1 / d R) R := by
  obtain ⟨hr, hr'⟩ := abs_lt.mp hR
  have ha : 0 < 1 + R := by linarith
  have hb : 0 < 1 - R := by linarith
  have hq := ((hasDerivAt_id' R).const_add 1).fun_div ((hasDerivAt_id' R).const_sub 1) hb.ne'
  refine ((hq.log (div_pos ha hb).ne').const_mul (1/2)).congr_of_eventuallyEq
    (f₁ := u) ?_ |>.congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hr hr'] with y hy using artanh_eq_half_log (Ioo_subset_Icc_self hy)
  · rw [d, show 1 - R ^ 2 = (1 + R) * (1 - R) by ring]; field_simp; ring

theorem hasDerivAt_w {a : ℝ} (ha : cos (a / 2) ≠ 0) :
    HasDerivAt w ((1 + w a ^ 2) / 2) a := by
  refine ((hasDerivAt_tan ha).comp a ((hasDerivAt_id' a).div_const 2)).congr_deriv ?_
  rw [w, ← inv_one_add_tan_sq ha, one_div, inv_inv]
  ring

structure HasJet (f : Reading) (a b c : ℝ) (J : Jet) : Prop where
  value : f a b c = J.val
  first : HasDerivAt (fun y => f y b c) J.d₁ a
  second : HasDerivAt (fun y => f a y c) J.d₂ b
  third : HasDerivAt (f a b) J.d₃ c

theorem HasJet.jet_eq {f : Reading} {J : Jet} (h : HasJet f W k U J) : jet f W k U = J := by
  rw [jet, h.value, h.first.deriv, h.second.deriv, h.third.deriv]

def rebuild (F : Reading) : Reading := fun a k r => r * k + d r * F (w a) k (u r)

def centeredJet (W k R : ℝ) (Y : Jet) : Jet :=
  ⟨R * k + d R * Y.val, d R * ((1 + W ^ 2) / 2) * Y.d₁, R + d R * Y.d₂, v k R Y⟩

theorem HasJet.rebuild {F : Reading} {Y : Jet} {a : ℝ} (ha : cos (a / 2) ≠ 0)
    (hR : |R| < 1) (h : HasJet F (w a) k (u R) Y) :
    HasJet (rebuild F) a k R (centeredJet (w a) k R Y) := by
  refine ⟨by simp [Repair.rebuild, centeredJet, h.value], ?_, ?_, ?_⟩
  · refine (((h.first.comp a (hasDerivAt_w ha)).const_mul (d R)).const_add (R*k)).congr_deriv ?_
    simp only [centeredJet]; ring
  · exact (((hasDerivAt_id' k).const_mul R).add (h.second.const_mul (d R))).congr_deriv
      (by simp [centeredJet])
  · have hd := ((hasDerivAt_id' R).pow 2).const_sub 1
    refine (((hasDerivAt_id' R).mul_const k).add
      (hd.mul (h.third.comp R (hasDerivAt_u hR)))).congr_deriv ?_
    simp only [centeredJet, v, Function.comp_apply, h.value]
    have hn := (d_pos hR).ne'
    change 1 * k + (_ + d R * _) = _
    field_simp
    ring

def N (τ X C k R : ℝ) (J : Jet) :=
  1 - τ * J.d₂ - C * (J.val - k * J.d₂) - X * J.d₁ + (R - τ) * C * J.d₃

theorem centered_identities (W k R : ℝ) (Y : Jet) (hτ : IsSign τ) :
    let J := centeredJet W k R Y
    J.val - k * J.d₂ = d R * (Y.val - k * Y.d₂) ∧ x W * J.d₁ = d R * W * Y.d₁ ∧
    1 - τ * J.d₂ = (1 - τ * R) * G τ R Y ∧
    N τ (x W) (c W) k R J = (1 - τ * R) * C τ W k R Y := by
  have hx : x W * (d R * ((1 + W ^ 2) / 2) * Y.d₁) = d R * W * Y.d₁ := by
    unfold x; field_simp
  refine ⟨by simp only [centeredJet]; ring, hx, ?_, ?_⟩
  · rcases hτ with rfl | rfl <;> simp only [centeredJet, G, d] <;> ring
  · simp only [N, centeredJet, hx, C, G]
    unfold d
    rcases hτ with rfl | rfl <;> ring

theorem sign_gap (hτ : IsSign τ) (hR : |R| < 1) : 0 < 1 - τ * R := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hR
  rcases hτ with rfl | rfl <;> linarith

theorem cone_le_iff {X v C : ℝ} (hX : 0 < X) (hp : 0 ≤ p) :
    cone (X * v) C ≤ X * p ↔ |v| ≤ p ∧ C ≤ X * √(p ^ 2 - v ^ 2) := by
  have he : √(X ^ 2 * (p ^ 2 - v ^ 2)) = X * √(p ^ 2 - v ^ 2) := by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hX.le]
  rw [cone, sqrt_le_left (by positivity), mul_pow, mul_pow, ← le_sub_iff_add_le', ← mul_sub, ← he]
  constructor
  · intro h
    have hs := (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hX)).mp ((sq_nonneg _).trans h)
    exact ⟨abs_le_of_sq_le_sq (sub_nonneg.mp hs) hp, (le_max_left _ _).trans (le_sqrt_of_sq_le h)⟩
  · rintro ⟨hv, hc⟩
    have hs := sub_nonneg.mpr (sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2)
    exact (le_sqrt (le_max_right _ _) (mul_nonneg (sq_nonneg _) hs)).mp
      (max_le hc (sqrt_nonneg _))

def CenteredTests (p X C k R : ℝ) (J : Jet) : Prop :=
  |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₃| ≤ p ∧ ∀ τ, IsSign τ →
    N τ X C k R J ≤ X * (1 - τ * R) * √(p ^ 2 - J.d₃ ^ 2)

theorem centeredTests_iff (hW : 0 < W) (hR : |R| < 1) (hp : 0 ≤ p) (k : ℝ) (Y : Jet) :
    CenteredTests p (x W) (c W) k R (centeredJet W k R Y) ↔
      Y.d₁ ≤ 0 ∧ ∀ τ, IsSign τ → 0 ≤ G τ R Y ∧ cone (x W * v k R Y) (C τ W k R Y) ≤ x W * p := by
  let J := centeredJet W k R Y
  have hx : 0 < x W := by unfold x; positivity
  have hd := d_pos hR
  have hw : J.d₁ ≤ 0 ↔ Y.d₁ ≤ 0 := by
    change d R * ((1 + W ^ 2) / 2) * Y.d₁ ≤ 0 ↔ _
    simpa only [mul_zero] using (mul_le_mul_iff_right₀
      (show 0 < d R * ((1 + W ^ 2) / 2) by positivity) (b := Y.d₁) (c := 0))
  have aux (τ) (hτ : IsSign τ) :
      0 ≤ G τ R Y ∧ cone (x W * v k R Y) (C τ W k R Y) ≤ x W * p ↔
      0 ≤ 1 - τ * J.d₂ ∧ |J.d₃| ≤ p ∧
      N τ (x W) (c W) k R J ≤ x W * (1 - τ * R) * √(p ^ 2 - J.d₃ ^ 2) := by
    obtain ⟨_, _, hg, hn⟩ := centered_identities W k R Y hτ
    rw [cone_le_iff hx hp, hg, hn, mul_nonneg_iff_of_pos_left (sign_gap hτ hR),
      mul_comm (x W) (1 - τ * R), mul_assoc, mul_le_mul_iff_right₀ (sign_gap hτ hR)]
    rfl
  change CenteredTests p _ _ _ _ J ↔ _
  rw [CenteredTests, hw, abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hy, hv, hn⟩
    exact ⟨hy, fun τ hτ => (aux τ hτ).mpr
      ⟨by rcases hτ with rfl | rfl <;> linarith, hv, hn τ hτ⟩⟩
  · rintro ⟨hy, h⟩
    have hs (τ) (hτ : IsSign τ) := (aux τ hτ).mp (h τ hτ)
    have h₁ := hs (-1) (Or.inl rfl)
    have h₂ := hs 1 (Or.inr rfl)
    exact ⟨⟨by linarith [h₁.1], by linarith [h₂.1]⟩, hy, h₁.2.1, fun τ hτ => (hs τ hτ).2.2⟩

end DelaunayDirect.WeakPrice.Repair
