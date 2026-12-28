module

public import DelaunayDirect.WeakPrice.Repair.TruncatedRows
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l} {X : Triple}
variable {V W k r τ A : ℝ}

theorem G_mix {a b : ℝ} (hs : a + b = 1) (τ r : ℝ) (Y Z : Jet) :
    G τ r (Y.mix Z a b) = a * G τ r Y + b * G τ r Z := by
  simp only [G, Jet.mix]
  linarith only [hs]

theorem v_mix {a b : ℝ} (hs : a + b = 1) (k r : ℝ) (Y Z : Jet) :
    v k r (Y.mix Z a b) = a * v k r Y + b * v k r Z := by
  simp only [v, Jet.mix]
  linarith only [congrArg (· * k) hs]

theorem C_mix {a b : ℝ} (hs : a + b = 1) (τ W k r : ℝ) (Y Z : Jet) :
    C τ W k r (Y.mix Z a b) = a * C τ W k r Y + b * C τ W k r Z := by
  rw [C, G_mix hs, v_mix hs]
  simp only [C, Jet.mix]
  ring

theorem cone_v_C_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (τ W k r : ℝ) (Y Z : Jet) :
    cone (x W * v k r (Y.mix Z a b)) (C τ W k r (Y.mix Z a b)) ≤
      a * cone (x W * v k r Y) (C τ W k r Y) + b * cone (x W * v k r Z) (C τ W k r Z) := by
  rw [v_mix hs, C_mix hs, mul_add, mul_left_comm (x W) a, mul_left_comm (x W) b]
  exact cone_mix ha hb ..

def zeroJet : Jet := ⟨0, 0, 0, 0⟩

theorem zeroJet_coefficients (τ W k r : ℝ) :
    G τ r zeroJet = 1 ∧ v k r zeroJet = k ∧ C τ W k r zeroJet = 1 - τ * c W * k := by
  simp [C, G, v, zeroJet]

theorem cone_zeroJet_le_three (hτ : IsSign τ) (hk : |k| ≤ 1) (W r : ℝ) :
    cone (x W * v k r zeroJet) (C τ W k r zeroJet) ≤ 3 := by
  obtain ⟨_, hv, hc⟩ := zeroJet_coefficients τ W k r
  have hxk : |x W * k| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_x_le_one W)).trans hk
  have hck : |τ * c W * k| ≤ 1 := by
    rw [abs_mul, abs_mul, hτ.abs_eq_one, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_le_one W)).trans hk
  have hm : max (1 - τ * c W * k) 0 ≤ 2 :=
    max_le (by linarith only [(abs_le.mp hck).1]) zero_le_two
  rw [hv, hc, cone, sqrt_le_left (by norm_num)]
  exact (add_le_add (sq_le_sq' (abs_le.mp hxk).1 (abs_le.mp hxk).2)
    ((sq_le_sq₀ (le_max_right _ _) zero_le_two).mpr hm)).trans (by norm_num)

def scaledP (F : Nodal l) : Reading := fun W k U => trilinear F W k U / (1 + 2 * l.ρ)

def scaledCellP (F : Nodal l) (i : Cell l) : Reading :=
  fun W k U => cellP F i W k U / (1 + 2 * l.ρ)

def Level.scaleJet (l : Level) (Y : Jet) : Jet :=
  ⟨Y.val / (1 + 2 * l.ρ), Y.d₁ / (1 + 2 * l.ρ), Y.d₂ / (1 + 2 * l.ρ), Y.d₃ / (1 + 2 * l.ρ)⟩

theorem scaledP_eq_scaledCellP (F : Nodal l) (hX : X ∈ cellBox i) :
    onTriple (scaledP F) X = onTriple (scaledCellP F i) X :=
  congrArg (· / (1 + 2 * l.ρ)) (trilinear_eq_cellP F hX)

theorem hasJet_scaledCellP (F : Nodal l) (i : Cell l) (X : Triple) :
    HasJet (scaledCellP F i) X.1 X.2.1 X.2.2 (l.scaleJet (cellJet F i X)) := by
  have h := hasJet_cellP F i X
  exact ⟨rfl, h.first.div_const _, h.second.div_const _, h.third.div_const _⟩

theorem Level.scaleJet_eq_mix (l : Level) (Y : Jet) :
    l.scaleJet Y = Y.mix zeroJet (1 / (1 + 2 * l.ρ)) (2 * l.ρ / (1 + 2 * l.ρ)) := by
  simp [scaleJet, Jet.mix, zeroJet, div_eq_inv_mul]

theorem Level.scaling_divisor_pos (l : Level) : 0 < 1 + 2 * l.ρ :=
  add_pos one_pos (mul_pos two_pos l.ρ_pos)

theorem Feasible.scaledCellJet_rows (hF : Feasible R F V) (hX : X ∈ cellBox i)
    (hτ : IsSign τ) :
    let r := tanh X.2.2
    let Y := l.scaleJet (cellJet F i X)
    0 ≤ G τ r Y ∧ cone (x X.1 * v X.2.1 r Y) (C τ X.1 X.2.1 r Y) ≤
      x X.1 * V + 8 * l.ρ / (1 + 2 * l.ρ) := by
  obtain ⟨hG, hC⟩ := hF.cellJet_true_tests hX hτ
  have hp := cellBox_subset_programBox i hX
  have hx : 0 ≤ x X.1 := by
    have := l.s_pos.trans_le hp.1.1
    unfold x
    positivity
  have h₀ := (cone_zeroJet_le_three hτ (abs_le.mpr hp.2.1) X.1 (tanh X.2.2)).trans
    (le_add_of_nonneg_left (mul_nonneg hx (show 0 ≤ V by linarith only [hF.price.1])))
  have hd := l.scaling_divisor_pos
  have ha : 0 ≤ 1 / (1 + 2 * l.ρ) := by positivity
  have hb := div_nonneg (mul_pos two_pos l.ρ_pos).le hd.le
  have hs : 1 / (1 + 2 * l.ρ) + 2 * l.ρ / (1 + 2 * l.ρ) = 1 := by
    rw [← add_div, div_self hd.ne']
  dsimp only
  rw [l.scaleJet_eq_mix]
  constructor
  · rw [G_mix hs, (zeroJet_coefficients τ X.1 X.2.1 (tanh X.2.2)).1]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hG ha) le_rfl)
    exact le_of_eq (by ring)
  · refine (cone_v_C_mix ha hb hs ..).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hC ha)
      (mul_le_mul_of_nonneg_left h₀ hb)).trans_eq ?_
    field_simp
    ring

theorem w_le_x (hW : W ∈ Icc (0 : ℝ) 1) : W ≤ x W := by
  rw [x, le_div_iff₀ (by positivity), mul_comm W]
  exact mul_le_mul_of_nonneg_right (by linarith only [pow_le_one₀ (n := 2) hW.1 hW.2]) hW.1

theorem Level.s_le_x (l : Level) (hW : W ∈ Icc l.s 1) : l.s ≤ x W :=
  hW.1.trans (w_le_x ⟨l.s_pos.le.trans hW.1, hW.2⟩)

theorem Level.scaling_cost_le (l : Level) (hW : W ∈ Icc l.s 1) :
    8 * l.ρ / (1 + 2 * l.ρ) ≤ l.ε * x W := by
  calc
    _ ≤ 8 * l.ρ := div_le_self (mul_nonneg (by norm_num) l.ρ_pos.le)
      (le_add_of_nonneg_right (mul_pos two_pos l.ρ_pos).le)
    _ = 8 * l.ε * (l.ε * l.s) := by rw [ρ, s]; ring
    _ ≤ l.ε * l.s := mul_le_of_le_one_left (mul_pos l.ε_pos l.s_pos).le
      (by linarith only [l.ε_le])
    _ ≤ _ := mul_le_mul_of_nonneg_left (l.s_le_x hW) l.ε_pos.le

theorem Feasible.scaledCellJet_tests (hF : Feasible R F V) (hX : X ∈ cellBox i) :
    let r := tanh X.2.2
    let Y := l.scaleJet (cellJet F i X)
    Y.d₁ ≤ 0 ∧ ∀ τ, IsSign τ → 0 ≤ G τ r Y ∧
      cone (x X.1 * v X.2.1 r Y) (C τ X.1 X.2.1 r Y) ≤ x X.1 * (V + l.ε) := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg (hF.cellJet_bounds hX).2.2.1
    l.scaling_divisor_pos.le, fun τ hτ => ?_⟩
  obtain ⟨hG, hC⟩ := hF.scaledCellJet_rows hX hτ
  refine ⟨hG, hC.trans ?_⟩
  rw [mul_add, mul_comm _ l.ε]
  exact add_le_add le_rfl (l.scaling_cost_le (cellBox_subset_programBox i hX).1)

def Level.aₛ (l : Level) : ℝ := 2 * arctan l.s

def Level.truncatedBox (l : Level) : Set Triple :=
  Icc l.aₛ (π / 2) ×ˢ Icc (-1) 1 ×ˢ Icc (-tanh l.T) (tanh l.T)

theorem Level.aₛ_pos (l : Level) : 0 < l.aₛ := mul_pos two_pos (arctan_pos.mpr l.s_pos)

theorem Level.aₛ_lt_pi_div_two (l : Level) : l.aₛ < π / 2 := by
  have h := arctan_strictMono (show l.s < 1 by linarith only [l.s_lt_half])
  rw [arctan_one] at h
  unfold aₛ
  linarith only [h]

theorem Level.w_aₛ (l : Level) : w l.aₛ = l.s := by
  rw [w, aₛ, mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]

theorem w_pi_div_two : w (π / 2) = 1 := by
  rw [w, show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]

theorem Level.halfAngle_mem (l : Level) (ha : A ∈ Icc l.aₛ (π / 2)) :
    A / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor <;> linarith only [l.aₛ_pos, ha.1, ha.2, pi_pos]

theorem Level.w_mem (l : Level) (ha : A ∈ Icc l.aₛ (π / 2)) : w A ∈ Icc l.s 1 := by
  have h := l.halfAngle_mem ha
  constructor
  · rw [← l.w_aₛ]
    exact strictMonoOn_tan.monotoneOn
      (l.halfAngle_mem (left_mem_Icc.mpr l.aₛ_lt_pi_div_two.le)) h
      (div_le_div_of_nonneg_right ha.1 zero_le_two)
  · rw [← w_pi_div_two]
    exact strictMonoOn_tan.monotoneOn h
      (l.halfAngle_mem (right_mem_Icc.mpr l.aₛ_lt_pi_div_two.le))
      (div_le_div_of_nonneg_right ha.2 zero_le_two)

theorem Level.truncated_angle_coefficients (l : Level) (ha : A ∈ Icc l.aₛ (π / 2)) :
    sin A = x (w A) ∧ cos A = c (w A) := by
  have h := l.halfAngle_mem ha
  have hw := l.s_pos.trans_le (l.w_mem ha).1
  have he : a (t (w A)) = A := by
    rw [a_t hw, w, arctan_tan h.1 h.2]
    ring
  obtain ⟨hx, hc, _⟩ := angle_coefficients hw
  rw [he] at hx hc
  exact ⟨hx, hc⟩

theorem Level.u_mem (l : Level) (hr : |r| ≤ tanh l.T) : u r ∈ Icc (-l.T) l.T := by
  have h := abs_lt.mp (hr.trans_lt (tanh_lt_one _))
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rw [← tanh_neg] at hl
  constructor
  · simpa only [u, artanh_tanh] using artanh_le_artanh (neg_one_lt_tanh _) h.2 hl
  · simpa only [u, artanh_tanh] using artanh_le_artanh h.1 (tanh_lt_one _) hu

theorem Level.mem_programBox_of_mem_truncatedBox (l : Level) (h : (A, k, r) ∈ l.truncatedBox) :
    (w A, k, u r) ∈ l.programBox :=
  ⟨l.w_mem h.1, h.2.1, l.u_mem (abs_le.mpr h.2.2)⟩

def truncatedE (F : Nodal l) : Reading := rebuild (scaledP F)

def cellE (F : Nodal l) (i : Cell l) : Reading := rebuild (scaledCellP F i)

theorem Level.contDiffAt_truncatedChart (l : Level) (hX : X ∈ l.truncatedBox) :
    ContDiffAt ℝ ∞ (fun Y : Triple => (w Y.1, Y.2.1, u Y.2.2)) X := by
  have hw : ContDiffAt ℝ ∞ (fun Y : Triple => w Y.1) X :=
    (contDiffAt_tan.mpr (cos_pos_of_mem_Ioo (l.halfAngle_mem hX.1)).ne').comp X
      (f := fun Y : Triple => Y.1 / 2) (by fun_prop)
  have hr := abs_lt.mp ((abs_le.mpr hX.2.2).trans_lt (tanh_lt_one l.T))
  have hd := sub_pos.mpr hr.2
  have hq : ContDiffAt ℝ ∞ (fun Y : Triple => (1 + Y.2.2) / (1 - Y.2.2)) X := by
    fun_prop (disch := exact hd.ne')
  have hp : 0 < (1 + X.2.2) / (1 - X.2.2) := div_pos (by linarith only [hr.1]) hd
  have hu : ContDiffAt ℝ ∞ (fun Y : Triple => u Y.2.2) X :=
    (hq.sqrt hp.ne').log (sqrt_pos_of_pos hp).ne'
  exact hw.prodMk (ContDiffAt.prodMk (by fun_prop) hu)

theorem contDiffAt_cellE (F : Nodal l) (i : Cell l) (hX : X ∈ l.truncatedBox) :
    ContDiffAt ℝ ∞ (onTriple (cellE F i)) X := by
  have hp := ((contDiff_cellP F i).div_const (1 + 2 * l.ρ)).contDiffAt.comp X
    (l.contDiffAt_truncatedChart hX)
  have hk : ContDiffAt ℝ ∞ (fun Y : Triple => Y.2.2 * Y.2.1) X := by fun_prop
  have hd : ContDiffAt ℝ ∞ (fun Y : Triple => d Y.2.2) X := by unfold d; fun_prop
  exact hk.add (hd.mul hp)

theorem Feasible.truncatedE_reverse (hF : Feasible R F V) (A k : ℝ) (hr : |r| < 1) :
    truncatedE F A (-k) (-r) = truncatedE F A k r := by
  have hu : u (-r) = -u r := by
    apply tanh_injective
    rw [u, u, tanh_neg, tanh_artanh (abs_lt.mp hr),
      tanh_artanh (abs_lt.mp ((abs_neg r).trans_lt hr))]
  simp only [truncatedE, rebuild, scaledP, d, neg_sq, neg_mul_neg, hu, hF.trilinear_reverse]

theorem Feasible.truncatedE_odd (hF : Feasible R F V) (k r : ℝ) :
    truncatedE F (π / 2) (-k) r = -truncatedE F (π / 2) k r := by
  simp only [truncatedE, rebuild, scaledP, w_pi_div_two, hF.trilinear_odd, mul_neg, neg_div,
    neg_add]

theorem truncatedE_eq_cellE (F : Nodal l) (hi : (w A, k, u r) ∈ cellBox i) :
    truncatedE F A k r = cellE F i A k r := by
  have he := scaledP_eq_scaledCellP F hi
  dsimp only [onTriple] at he
  simp only [truncatedE, cellE, rebuild, he]

theorem hasJet_cellE (F : Nodal l) (i : Cell l) (ha : A ∈ Icc l.aₛ (π / 2)) (k : ℝ)
    (hr : |r| < 1) :
    HasJet (cellE F i) A k r (centeredJet (w A) k r
      (l.scaleJet (cellJet F i (w A, k, u r)))) :=
  (hasJet_scaledCellP F i (w A, k, u r)).rebuild (cos_pos_of_mem_Ioo (l.halfAngle_mem ha)).ne' hr

theorem Feasible.cellE_tests (hF : Feasible R F V) (ha : A ∈ Icc l.aₛ (π / 2))
    (hr : |r| < 1) (hi : (w A, k, u r) ∈ cellBox i) :
    CenteredTests (V + l.ε) (sin A) (cos A) k r (jet (cellE F i) A k r) := by
  obtain ⟨hx, hc⟩ := l.truncated_angle_coefficients ha
  have hp : 0 ≤ V + l.ε := by linarith only [hF.price.1, l.ε_pos]
  rw [hx, hc, (hasJet_cellE F i ha k hr).jet_eq,
    centeredTests_iff (l.s_pos.trans_le (l.w_mem ha).1) hr hp]
  have ht := hF.scaledCellJet_tests hi
  dsimp only [u] at ht
  rw [tanh_artanh (abs_lt.mp hr)] at ht
  exact ht

theorem Feasible.truncated_tests (hF : Feasible R F V) (h : (A, k, r) ∈ l.truncatedBox) :
    (∃ i : Cell l, (w A, k, u r) ∈ cellBox i) ∧
    ∀ i : Cell l, (w A, k, u r) ∈ cellBox i →
      truncatedE F A k r = cellE F i A k r ∧
      HasJet (cellE F i) A k r (jet (cellE F i) A k r) ∧
      CenteredTests (V + l.ε) (sin A) (cos A) k r (jet (cellE F i) A k r) := by
  have hr := (abs_le.mpr h.2.2).trans_lt (tanh_lt_one l.T)
  refine ⟨exists_mem_cellBox (l.mem_programBox_of_mem_truncatedBox h), fun i hi =>
    ⟨truncatedE_eq_cellE F hi, ?_, hF.cellE_tests h.1 hr hi⟩⟩
  have hj := hasJet_cellE F i h.1 k hr
  rwa [hj.jet_eq]

end DelaunayDirect.WeakPrice.Repair
