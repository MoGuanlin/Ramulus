import DelaunayDirect.SaturatedTrials.Reconstruction

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology FaceData

noncomputable section

variable {m n : ℕ}

theorem vectorSum_add (c φ : Fin n → ℝ) (θ : ℝ) :
    vectorSum c (fun i => φ i + θ) =
      ((vectorSum c φ).1 * cos θ + (vectorSum c φ).2 * sin θ,
       (vectorSum c φ).2 * cos θ - (vectorSum c φ).1 * sin θ) := by
  simp only [vectorSum, sin_add, cos_add, mul_add, mul_sub, ← mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]

theorem rotate_arctan {x : ℝ} (hx : 0 < x) (y : ℝ) :
    let θ := arctan (y / x)
    (x * cos θ + y * sin θ, y * cos θ - x * sin θ) = (√(x ^ 2 + y ^ 2), 0) := by
  intro θ
  have hc : 0 < cos θ := cos_arctan_pos _
  have ht : sin θ / cos θ = y / x := by
    rw [← tan_eq_sin_div_cos]
    exact tan_arctan _
  have hz : y * cos θ - x * sin θ = 0 := by
    rw [div_eq_div_iff hc.ne' hx.ne', mul_comm (sin θ)] at ht
    exact sub_eq_zero.mpr ht.symm
  have hproj : (x * cos θ + y * sin θ) * cos θ = x := by
    linear_combination sin θ * hz + x * sin_sq_add_cos_sq θ
  have hp := pos_of_mul_pos_left (hx.trans_eq hproj.symm) hc.le
  have hsq : (x * cos θ + y * sin θ) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq θ - (y * cos θ - x * sin θ) * hz
  rw [hz, ← hsq, sqrt_sq hp.le]

theorem sum_from_eq (g : Fin n → ℝ) (k : Fin n) :
    (∑ i with k ≤ i, g i) = g k + ∑ i with k < i, g i := by
  have hs : Finset.univ.filter (fun i => k ≤ i) =
      insert k (Finset.univ.filter (fun i => k < i)) := by
    ext i
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hs, Finset.sum_insert (by simp)]

theorem sum_after_castSucc (g : Fin (n + 1) → ℝ) (k : Fin n) :
    (∑ i with k.castSucc < i, g i) = g k.succ + ∑ i with k.succ < i, g i := by
  simpa only [Fin.castSucc_lt_iff_succ_le] using sum_from_eq g k.succ

namespace Variables

variable (q : Variables m) (w₀ : ℝ)

def rotation := arctan ((q.vector w₀).2 / (q.vector w₀).1)

def φ (i : Fin (m + 2)) := q.dir i + q.rotation w₀

def X := √((q.vector w₀).1 ^ 2 + (q.vector w₀).2 ^ 2)

theorem φ_turn (f : Fin (m + 1)) :
    q.φ w₀ f.succ - q.φ w₀ f.castSucc = q.p f := by
  rw [φ, φ, add_sub_add_right_eq_sub, q.turn]

theorem balanced_vector (hx : 0 < (q.vector w₀).1) :
    vectorSum (q.coeff w₀) (q.φ w₀) = (q.X w₀, 0) := by
  unfold φ
  rw [vectorSum_add]
  exact rotate_arctan hx (q.vector w₀).2

theorem X_pos (hx : 0 < (q.vector w₀).1) : 0 < q.X w₀ :=
  sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _))

theorem sin_sum (hx : 0 < (q.vector w₀).1) :
    ∑ i, q.coeff w₀ i * sin (q.φ w₀ i) = q.X w₀ :=
  congrArg Prod.fst (q.balanced_vector w₀ hx)

theorem cos_sum (hx : 0 < (q.vector w₀).1) :
    ∑ i, q.coeff w₀ i * cos (q.φ w₀ i) = 0 :=
  congrArg Prod.snd (q.balanced_vector w₀ hx)

def height (f : Fin (m + 1)) :=
  (∑ i with f.castSucc < i, q.coeff w₀ i * cos (q.φ w₀ i)) / q.weight w₀ f

theorem weight_mul_height (f : Fin (m + 1)) (hw : 0 < q.weight w₀ f) :
    q.weight w₀ f * q.height w₀ f =
      ∑ i with f.castSucc < i, q.coeff w₀ i * cos (q.φ w₀ i) :=
  mul_div_cancel₀ _ hw.ne'

theorem entry_height (hx : 0 < (q.vector w₀).1) (hw : 0 < w₀) :
    q.height w₀ 0 = -cos (q.φ w₀ 0) := by
  have he := sum_from_eq (fun i => q.coeff w₀ i * cos (q.φ w₀ i)) 0
  simp only [Fin.zero_le, Finset.filter_true, q.cos_sum w₀ hx, coeff_zero] at he
  rw [height, weight_zero, Fin.castSucc_zero, div_eq_iff hw.ne', neg_mul, mul_comm (cos _)]
  exact eq_neg_of_add_eq_zero_right he.symm

theorem exit_height (hw : 0 < q.weight w₀ (Fin.last m)) :
    q.height w₀ (Fin.last m) = cos (q.φ w₀ (Fin.last (m + 1))) := by
  rw [height, sum_after_castSucc, Fin.succ_last, coeff_last,
    Finset.filter_false_of_mem (fun i _ => not_lt.mpr (Fin.le_last i)), Finset.sum_empty,
    add_zero, mul_div_cancel_left₀ _ hw.ne']

theorem height_drop (hw : ∀ f, 0 < q.weight w₀ f) (j : Fin m) :
    q.weight w₀ j.castSucc * q.height w₀ j.castSucc - q.weight w₀ j.succ * q.height w₀ j.succ =
      q.coeff w₀ j.castSucc.succ * cos (q.φ w₀ j.castSucc.succ) := by
  rw [weight_mul_height _ _ _ (hw _), weight_mul_height _ _ _ (hw _),
    sum_after_castSucc, Fin.castSucc_succ, add_sub_cancel_right]

theorem trial_height (hw : ∀ f, 0 < q.weight w₀ f) (j : Fin m) :
    q.weight w₀ j.castSucc * (q.height w₀ j.castSucc -
      cos (q.φ w₀ j.castSucc.succ) * cos (q.B j.castSucc)) =
    q.weight w₀ j.succ * (q.height w₀ j.succ -
      cos (q.φ w₀ j.succ.castSucc) * cos (q.A j.succ)) := by
  have hd := q.height_drop w₀ hw j
  rw [coeff_trial] at hd
  rw [Fin.castSucc_succ]
  linear_combination hd

structure Balanced (q : Variables m) (w₀ : ℝ) : Prop where
  vector_eq : vectorSum (q.coeff w₀) (q.φ w₀) = (q.X w₀, 0)
  positive : 0 < q.X w₀
  entry : q.height w₀ 0 = -cos (q.φ w₀ 0)
  exit : q.height w₀ (Fin.last m) = cos (q.φ w₀ (Fin.last (m + 1)))
  trials : ∀ j : Fin m,
    q.weight w₀ j.castSucc * (q.height w₀ j.castSucc -
      cos (q.φ w₀ j.castSucc.succ) * cos (q.B j.castSucc)) =
    q.weight w₀ j.succ * (q.height w₀ j.succ -
      cos (q.φ w₀ j.succ.castSucc) * cos (q.A j.succ))

end Variables

namespace Pattern.Strict

variable {P : Pattern m}

theorem coords_rotation (h : P.Strict) : P.coords.rotation (P 0).w = 0 := by
  rw [Variables.rotation, h.coords_vector]
  simp

theorem coords_φ (h : P.Strict) : P.coords.φ (P 0).w = P.φ := by
  funext i
  rw [Variables.φ, h.coords_rotation, add_zero, h.coords_dir]

theorem coords_X (h : P.Strict) : P.coords.X (P 0).w = P.X := by
  rw [Variables.X, h.coords_vector]
  simp [sqrt_sq h.X_pos.le]

theorem coords_height (h : P.Strict) :
    P.coords.height (P 0).w = fun f => (P f).src.h := by
  funext f
  rw [Variables.height, h.coords_weight, h.coords_coeff, h.coords_φ, ← h.suffix_eq f,
    mul_div_cancel_left₀ _ (h.weight_pos f).ne']

theorem continuousAt_rotation (h : P.Strict) :
    ContinuousAt (fun q : Variables m => q.rotation (P 0).w) P.coords := by
  have hv := h.continuousAt_vector
  exact continuous_arctan.continuousAt.comp
    (hv.snd.div₀ hv.fst h.eventually_X_pos.self_of_nhds.ne')

theorem continuousAt_φ (h : P.Strict) (i : Fin (m + 2)) :
    ContinuousAt (fun q : Variables m => q.φ (P 0).w i) P.coords :=
  (Variables.continuous_dir i).continuousAt.add h.continuousAt_rotation

theorem continuousAt_X (h : P.Strict) :
    ContinuousAt (fun q : Variables m => q.X (P 0).w) P.coords :=
  ((h.continuousAt_vector.fst.pow 2).add (h.continuousAt_vector.snd.pow 2)).sqrt

theorem continuousAt_height (h : P.Strict) (f : Fin (m + 1)) :
    ContinuousAt (fun q : Variables m => q.height (P 0).w f) P.coords := by
  unfold Variables.height
  refine ContinuousAt.div₀ ?_ (P.coords.continuousAt_weight _ h.coords_sine_ne f)
    (h.eventually_weight_pos.self_of_nhds f).ne'
  apply tendsto_finsetSum
  intro i _
  exact (P.coords.continuousAt_coeff _ h.coords_sine_ne i).mul
    (continuous_cos.continuousAt.comp (h.continuousAt_φ i))

theorem tendsto_φ_height (h : P.Strict) :
    Tendsto (fun q : Variables m => (q.φ (P 0).w, q.height (P 0).w)) (𝓝 P.coords)
      (𝓝 (P.φ, fun f => (P f).src.h)) := by
  have hφ : ContinuousAt (fun q : Variables m => q.φ (P 0).w) P.coords :=
    continuousAt_pi.mpr h.continuousAt_φ
  have hh : ContinuousAt (fun q : Variables m => q.height (P 0).w) P.coords :=
    continuousAt_pi.mpr h.continuousAt_height
  simpa only [h.coords_φ, h.coords_height] using (hφ.prodMk hh).tendsto

theorem eventually_balanced (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, q.Balanced (P 0).w := by
  filter_upwards [h.eventually_X_pos, h.eventually_weight_pos] with q hx hw
  exact ⟨q.balanced_vector _ hx, q.X_pos _ hx, q.entry_height _ hx (h.weight_pos 0),
    q.exit_height _ (hw _), q.trial_height _ hw⟩

end Pattern.Strict

end

end DelaunayDirect.SaturatedTrials
