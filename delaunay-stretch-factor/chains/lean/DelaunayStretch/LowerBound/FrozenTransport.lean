module

public import DelaunayStretch.LowerBound.FrozenMesh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

def meanRate (h r : ℝ) : ℝ := r / d (h / r)

def xRate (θ h r : ℝ) : ℝ := h * cos θ / d (h / r) - r * d (h / r) * sin θ

def yRate (θ h r : ℝ) : ℝ := h * sin θ / d (h / r) + r * d (h / r) * cos θ

section Rates

variable {x y h r w s : ℝ}

private theorem radical_error (hx : x ∈ Icc (0 : ℝ) 0.9) (hy : y ∈ Icc (0 : ℝ) 0.9) :
    |d x - d y| ≤ 3 * |x - y| := by
  rw [d, d, ← cos_arcsin, ← cos_arcsin]
  exact (abs_cos_sub_cos_le _ _).trans (abs_arcsin_sub_le hx hy)

private theorem inv_radical_le (hx : x ∈ Icc (0 : ℝ) 0.9) : |(d x)⁻¹| ≤ 3 := by
  rw [← one_div, abs_of_pos (arcsin_rate_mem hx).1]
  exact (arcsin_rate_mem hx).2.le

private theorem inv_radical_error (hx : x ∈ Icc (0 : ℝ) 0.9) (hy : y ∈ Icc (0 : ℝ) 0.9) :
    |(d x)⁻¹ - (d y)⁻¹| ≤ 27 * |x - y| := by
  have hdx := one_div_pos.mp (arcsin_rate_mem hx).1
  have hdy := one_div_pos.mp (arcsin_rate_mem hy).1
  rw [inv_sub_inv' hdx.ne' hdy.ne', abs_mul, abs_mul, abs_sub_comm (d y)]
  calc
    _ ≤ 3 * (3 * |x - y|) * 3 := by
      gcongr
      · exact inv_radical_le hx
      · exact radical_error hx hy
      · exact inv_radical_le hy
    _ = _ := by ring

private theorem scaled_control_error (hr : 0 < r) (hs : 0 < s)
    (hy : w / s ∈ Icc (0 : ℝ) 0.9) :
    r * |h / r - w / s| ≤ |h - w| + |r - s| := by
  have he : r * (h / r - w / s) = (h - w) - (r - s) * (w / s) := by
    rw [mul_sub, mul_div_cancel₀ _ hr.ne', sub_mul, mul_div_cancel₀ _ hs.ne']
    ring
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hy.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hy.2.trans (by norm_num))

private theorem product_error {u v a b ε : ℝ} (hu : |u| ≤ r) (huv : |u - v| ≤ ε)
    (hxy : r * |x - y| ≤ ε) (hb : |b| ≤ 3) (hab : |a - b| ≤ 27 * |x - y|) :
    |u * a - v * b| ≤ 30 * ε := by
  rw [show u * a - v * b = u * (a - b) + (u - v) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ r * (27 * |x - y|) + ε * 3 :=
      add_le_add (mul_le_mul hu hab (abs_nonneg _) ((abs_nonneg _).trans hu))
        (mul_le_mul huv hb (abs_nonneg _) ((abs_nonneg _).trans huv))
    _ ≤ _ := by linarith only [hxy]

private theorem component_error {u v a b c t ε : ℝ}
    (hu : |u - v| ≤ 30 * ε) (ha : |a - b| ≤ 30 * ε) (hc : |c| ≤ 1) (ht : |t| ≤ 1) :
    |u * c + a * t - (v * c + b * t)| ≤ 100 * ε := by
  rw [show u * c + a * t - (v * c + b * t) = (u - v) * c + (a - b) * t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
    (mul_le_of_le_one_right (abs_nonneg _) ht)).trans
    (by linarith only [hu, ha, abs_nonneg (u - v)])

theorem transport_rate_error (θ : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hx : h / r ∈ Icc (0 : ℝ) 0.9) (hy : w / s ∈ Icc (0 : ℝ) 0.9) :
    let E := 100 * (|h - w| + |r - s|)
    |meanRate h r - meanRate w s| ≤ E ∧
    |xRate θ h r - xRate θ w s| ≤ E ∧
    |yRate θ h r - yRate θ w s| ≤ E := by
  have hh : |h| ≤ r := by
    have hn : 0 ≤ h := by simpa only [zero_mul] using (le_div_iff₀ hr).mp hx.1
    rw [abs_of_nonneg hn]
    exact (div_le_one hr).mp (hx.2.trans (by norm_num))
  have he := scaled_control_error (h := h) hr hs hy
  have hr' := (abs_of_pos hr).le
  have er := le_add_of_nonneg_left (abs_nonneg (h - w)) (a := |r - s|)
  have eh := le_add_of_nonneg_right (abs_nonneg (r - s)) (a := |h - w|)
  have hH := product_error hr' er he (inv_radical_le hy) (inv_radical_error hx hy)
  have hu := product_error hh eh he (inv_radical_le hy) (inv_radical_error hx hy)
  have hv := product_error hr' er he
    (show |d (w / s)| ≤ 3 by
      rw [d, ← cos_arcsin]
      exact (abs_cos_le_one _).trans (by norm_num))
    ((radical_error hx hy).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  refine ⟨?_, ?_, ?_⟩
  · rw [meanRate, meanRate, div_eq_mul_inv, div_eq_mul_inv]
    exact hH.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  · simpa only [xRate, ← div_eq_mul_inv, div_mul_eq_mul_div, mul_neg, ← sub_eq_add_neg] using
      component_error hu hv (abs_cos_le_one θ) (show |-sin θ| ≤ 1 by
        rw [abs_neg]
        exact abs_sin_le_one θ)
  · simpa only [yRate, ← div_eq_mul_inv, div_mul_eq_mul_div] using
      component_error hu hv (abs_sin_le_one θ) (abs_cos_le_one θ)

end Rates

namespace FrozenMesh

variable {R : ODERootData} {n i : ℕ} {θ : ℝ} (M : FrozenMesh R n)

def refFlow : ℝ → RailState := railFlow R.sigma M.a M.u

def offset (i : ℕ) (θ : ℝ) : ℝ := M.radius i * d (M.control i θ)

def cellFlow (i : ℕ) (θ : ℝ) : RailState :=
  ⟨M.control i θ, M.interpolant i θ,
    M.radius i * (arcsin (M.control i (M.node i)) - arcsin (M.control i θ)),
    M.offset i θ * cos θ - M.offset i (M.node i) * cos (M.node i),
    M.offset i θ * sin θ - M.offset i (M.node i) * sin (M.node i)⟩

@[simp] theorem cellFlow_left (i : ℕ) :
    M.cellFlow i (M.node i) = ⟨M.control i (M.node i), M.width (M.node i), 0, 0, 0⟩ := by
  simp [cellFlow]

@[simp] theorem cellFlow_right_width (i : ℕ) :
    (M.cellFlow i (M.node (i + 1))).h = M.width (M.node (i + 1)) :=
  M.interpolant_right i

variable (C : LowerNumericCertificate R)
include C

theorem rate_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    let E := 2400 * freezeDelta n (R.cycleWidth n)
    let H := M.interpolant i θ
    let ρ := M.radius i
    let h := M.width θ
    let r := M.refRadius θ
    |meanRate H ρ - meanRate h r| ≤ E ∧
    |xRate θ H ρ - xRate θ h r| ≤ E ∧
    |yRate θ H ρ - yRate θ h r| ≤ E := by
  have ht := M.domain (M.cell_subset hi hθ)
  have hr := (railWidth_pos R.sigma M.a θ M.input.1).trans
    (railWidth_lt_radius R.ode M.a M.input.1 ht)
  have hy : M.width θ / M.refRadius θ ∈ Icc (0 : ℝ) 0.9 := by
    rw [width, refRadius, railWidth_div_radius _ _ _ M.input.1]
    exact Ioo_subset_Icc_self (C.rail_control_check θ ht)
  obtain ⟨hH, hX, hY⟩ := transport_rate_error θ (M.radius_pos C hi) hr
    (Ioo_subset_Icc_self (M.control_mem C hi hθ)) hy
  have hw := R.cycleWidth_mem n
  have hδ : freezeDelta n (R.cycleWidth n) ≤ 1 :=
    (freezeDelta_le n hw.1.le).trans (by linarith only [hw.2])
  have he : 100 * (|M.interpolant i θ - M.width θ| + |M.radius i - M.refRadius θ|) ≤
      2400 * freezeDelta n (R.cycleWidth n) := by
    linarith only [M.width_error C hi hθ, M.radius_error C hi hθ,
      sq_le (freezeDelta_pos n hw.1).le hδ]
  exact ⟨hH.trans he, hX.trans he, hY.trans he⟩

theorem hasDerivAt_control (hi : i < M.count) (θ : ℝ) :
    HasDerivAt (M.control i) (-1) θ :=
  ((M.hasDerivAt_interpolant i θ).div_const (M.radius i)).congr_deriv
    (neg_div_self (M.radius_pos C hi).ne')

theorem hasDerivAt_offset (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    HasDerivAt (M.offset i) (M.interpolant i θ / d (M.control i θ)) θ := by
  obtain ⟨hl, hu⟩ := M.control_mem C hi hθ
  have hd := hasDerivAt_d (x := M.control i θ) ⟨hl, hu.trans (by norm_num)⟩
  refine ((hd.comp θ (M.hasDerivAt_control C hi θ)).const_mul (M.radius i)).congr_deriv ?_
  rw [mul_neg_one, ← neg_div, neg_neg, ← mul_div_assoc, control,
    mul_div_cancel₀ _ (M.radius_pos C hi).ne']

theorem cellFlow_transport (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    let h := M.interpolant i θ
    let r := M.radius i
    HasDerivAt (fun t => (M.cellFlow i t).H) (meanRate h r) θ ∧
    HasDerivAt (fun t => (M.cellFlow i t).X) (xRate θ h r) θ ∧
    HasDerivAt (fun t => (M.cellFlow i t).Y) (yRate θ h r) θ := by
  obtain ⟨hl, hu⟩ := M.control_mem C hi hθ
  have ha := (hasDerivAt_arcsin (neg_one_lt_zero.trans hl).ne'
    (hu.trans (by norm_num : (0.9 : ℝ) < 1)).ne).comp θ (M.hasDerivAt_control C hi θ)
  have hd := M.hasDerivAt_offset C hi hθ
  refine ⟨((ha.const_sub (arcsin (M.control i (M.node i)))).const_mul (M.radius i)).congr_deriv ?_,
    ((hd.mul (hasDerivAt_cos θ)).sub_const (M.offset i (M.node i) * cos (M.node i))).congr_deriv ?_,
    ((hd.mul (hasDerivAt_sin θ)).sub_const (M.offset i (M.node i) * sin (M.node i))).congr_deriv ?_⟩
  · rw [mul_neg_one, neg_neg, ← mul_div_assoc, mul_one]
    rfl
  · rw [div_mul_eq_mul_div, mul_neg, ← sub_eq_add_neg]
    rfl
  · rw [div_mul_eq_mul_div]
    rfl

omit C in
private theorem increment_error {a b ε : ℝ} {f g u v : ℝ → ℝ} (hθ : θ ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (u t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t)
    (he : ∀ t ∈ Icc a b, |u t - v t| ≤ ε) (h₀ : f a = 0) :
    |f θ - (g θ - g a)| ≤ ε * (θ - a) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun x => f x - g x) (u t - v t) (Icc a b) t :=
    (hf t ht).hasDerivWithinAt.fun_sub (hg t ht)
  have hb (t : ℝ) (ht : t ∈ Icc a b) : ‖u t - v t‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    exact he t ht
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr (hθ.1.trans hθ.2)) hθ
  rwa [sub_sub_sub_comm, h₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ.1)] at h

omit C in
private theorem refFlow_transport (hi : i < M.count)
    (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    let I := Icc (M.node i) (M.node (i + 1))
    let h := M.width θ
    let r := M.refRadius θ
    HasDerivWithinAt (fun t => (M.refFlow t).H) (meanRate h r) I θ ∧
    HasDerivWithinAt (fun t => (M.refFlow t).X) (xRate θ h r) I θ ∧
    HasDerivWithinAt (fun t => (M.refFlow t).Y) (yRate θ h r) I θ := by
  have hs := (M.cell_subset hi).trans M.domain
  obtain ⟨_, hX, hY, hH⟩ := railFlow_transport R.ode M.start_mem M.input.1 (hs hθ)
  exact ⟨hH.mono hs, hX.mono hs, hY.mono hs⟩

theorem cell_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    let f := M.cellFlow i θ
    let r := (M.refFlow (M.node i)).increment (M.refFlow θ)
    let E := 2400 * freezeDelta n (R.cycleWidth n) * (θ - M.node i)
    |f.H - r.H| ≤ E ∧ |f.X - r.X| ≤ E ∧ |f.Y - r.Y| ≤ E := by
  have hf := fun t ht => M.cellFlow_transport C hi (θ := t) ht
  have hr := fun t ht => M.refFlow_transport hi (θ := t) ht
  have he := fun t ht => M.rate_error C hi (θ := t) ht
  exact ⟨increment_error hθ (fun t ht => (hf t ht).1) (fun t ht => (hr t ht).1)
      (fun t ht => (he t ht).1) (by simp),
    increment_error hθ (fun t ht => (hf t ht).2.1) (fun t ht => (hr t ht).2.1)
      (fun t ht => (he t ht).2.1) (by simp),
    increment_error hθ (fun t ht => (hf t ht).2.2) (fun t ht => (hr t ht).2.2)
      (fun t ht => (he t ht).2.2) (by simp)⟩

def refNode (j : ℕ) : RailState := M.refFlow (M.node j)

def nodeFlow (j : ℕ) : RailState :=
  ⟨M.control (j - 1) (M.node j), M.width (M.node j),
    ∑ i ∈ Finset.range j, (M.cellFlow i (M.node (i + 1))).H,
    ∑ i ∈ Finset.range j, (M.cellFlow i (M.node (i + 1))).X,
    ∑ i ∈ Finset.range j, (M.cellFlow i (M.node (i + 1))).Y⟩

omit C in
theorem railCell_nodeFlow (i : ℕ) : railCell M.nodeFlow i = M.cellFlow i (M.node (i + 1)) := by
  simp only [railCell, RailState.increment, nodeFlow, Finset.sum_range_succ,
    Nat.add_sub_cancel, add_sub_cancel_left, cellFlow, interpolant_right]

theorem complete_cell_error (hi : i < M.count) :
    let f := railCell M.nodeFlow i
    let r := railCell M.refNode i
    let E := 2400 * freezeDelta n (R.cycleWidth n) * (M.node (i + 1) - M.node i)
    f.h = r.h ∧ |f.H - r.H| ≤ E ∧ |f.X - r.X| ≤ E ∧ |f.Y - r.Y| ≤ E := by
  refine ⟨rfl, ?_⟩
  rw [M.railCell_nodeFlow]
  exact M.cell_error C hi (right_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self i)).le)

theorem sum_cell_errors {m : ℕ} (hm : m ≤ M.count) :
    let f := railCell M.nodeFlow
    let r := railCell M.refNode
    let E := 2400 * freezeDelta n (R.cycleWidth n) * (M.node m - M.a)
    (∑ i ∈ Finset.range m, |(f i).H - (r i).H|) ≤ E ∧
    (∑ i ∈ Finset.range m, |(f i).X - (r i).X|) ≤ E ∧
    (∑ i ∈ Finset.range m, |(f i).Y - (r i).Y|) ≤ E := by
  intro f r E
  have hs (v : RailState → ℝ) (hv : ∀ i < m, |v (f i) - v (r i)| ≤
      2400 * freezeDelta n (R.cycleWidth n) * (M.node (i + 1) - M.node i)) :
      (∑ i ∈ Finset.range m, |v (f i) - v (r i)|) ≤ E := by
    refine (Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub, M.node_zero]
  exact ⟨hs RailState.H (fun _ hi => (M.complete_cell_error C (hi.trans_le hm)).2.1),
    hs RailState.X (fun _ hi => (M.complete_cell_error C (hi.trans_le hm)).2.2.1),
    hs RailState.Y (fun _ hi => (M.complete_cell_error C (hi.trans_le hm)).2.2.2)⟩

theorem block_error :
    BlockError (M.nodeFlow M.count) (M.refFlow M.b) n (R.cycleWidth n) := by
  have he : 2400 * freezeDelta n (R.cycleWidth n) * (M.node M.count - M.a) ≤
      freezeBudget n (R.cycleWidth n) := by
    rw [M.node_count, freezeBudget, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (M.span_lt_one.le.trans
        (le_add_of_nonneg_left (Nat.cast_nonneg n))) (by norm_num))
      (freezeDelta_pos n (R.cycleWidth_pos n)).le
  obtain ⟨hH, hX, hY⟩ := M.sum_cell_errors C le_rfl
  have hw : (M.nodeFlow M.count).h = (M.refNode M.count).h := rfl
  have h := BlockError.of_cells (f := M.nodeFlow) (r := M.refNode) hw
    (hH.trans he) (hX.trans he) (hY.trans he)
  have hf : (M.nodeFlow 0).increment (M.nodeFlow M.count) = M.nodeFlow M.count := by
    simp [RailState.increment, nodeFlow]
  rw [hf, refNode, refNode, M.node_zero, M.node_count, refFlow, railFlow_increment] at h
  exact h

end FrozenMesh
end DelaunayStretch.LowerBound
