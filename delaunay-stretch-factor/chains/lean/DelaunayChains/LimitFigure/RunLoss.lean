import DelaunayChains.LimitFigure.MatchedProfile
import DelaunayChains.LimitFigure.RunEquations

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

variable {C x s u : ℝ}

theorem k_ss_le (hs : s ∈ Ioo (0 : ℝ) 1) (hQ : Q_poly C x s ≤ -2 / 10) :
    k_ss x s C ≤ -2 / 10 := by
  have he := ell_pos hs
  have he₁ : ell s ≤ 1 := by nlinarith [ell_sq hs]
  rw [k_ss, div_le_iff₀ (pow_pos he _)]
  linarith [show ell s ^ 5 ≤ 1 from pow_le_one₀ he.le he₁]

theorem k_taylor_le (hC : C ∈ boxI) (hs : IsControl C x s) (hu : IsControl C x u) :
    k x s C - k x u C - k_s x u C * (s - u) ≤ -(s - u) ^ 2 / 10 := by
  let S := {r ∈ Ioo (0 : ℝ) 1 | Q_poly C x r ≤ -2 / 10}
  let f := fun r => k x r C + r ^ 2 / 10
  let f' := fun r => k_s x r C + r * (2 / 10)
  have hd (r : ℝ) (hr : r ∈ S) : HasDerivAt f (f' r) r := by
    refine ((hasDerivAt_k hr.1 x C).add ((hasDerivAt_pow 2 r).div_const 10)).congr_deriv ?_
    dsimp [f']
    ring
  have hc : ConcaveOn ℝ S f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := fun r => k_ss x r C + 2 / 10)
      ((convexOn_Q hC x).convex_le _) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_ ?_
    · intro r hr
      have h : r ∈ S := interior_subset hr
      exact ((hasDerivAt_k_s h.1 x C).add
        ((hasDerivAt_id' r).mul_const (2 / 10))).hasDerivWithinAt.congr_deriv (by ring)
    · intro r hr
      have h : r ∈ S := interior_subset hr
      linarith [k_ss_le h.1 h.2]
  have hs' : s ∈ S := ⟨hs.mem_Ioo, hs.2⟩
  have hu' : u ∈ S := ⟨hu.mem_Ioo, hu.2⟩
  rcases lt_trichotomy s u with h | rfl | h
  · have ht := hc.le_slope_of_hasDerivAt hs' hu' h (hd u hu')
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at ht
    dsimp [f, f'] at ht
    linarith only [ht]
  · simp
  · have ht := hc.slope_le_of_hasDerivAt hu' hs' h (hd u hu')
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
    dsimp [f, f'] at ht
    linarith only [ht]

def runPotential (C : ℝ) (t : ℝ → ℝ) (x h X F : ℝ) : ℝ :=
  F - C * X + h * Z_of C t (fun _ => 0) x

def runRate (C x h s u : ℝ) : ℝ :=
  h / s * (k x s C - k x u C - k_s x u C * (s - u))

variable {I J : Set ℝ} {t h X F : ℝ → ℝ}

theorem hasDerivWithinAt_runPotential (ht : IsRegularProfile C J t) (hI : I ⊆ J)
    (hx : x ∈ I) (hs : 0 < s) (hr : RunDerivAt I x s h X F) :
    HasDerivWithinAt (fun y => runPotential C t y (h y) (X y) (F y))
      (runRate C x (h x) s (t x)) I x := by
  have hu := ht x (hI hx)
  have hz := (hasDerivWithinAt_Z ht (hI hx)).mono hI
  refine ((hr.label.sub (hr.horizontal.const_mul C)).add (hr.height.mul hz)).congr_deriv ?_
  unfold Z_of V_of
  rw [add_zero, Z_eq_k_sub ⟨hu.1, hu.2.1⟩]
  unfold runSpeed runRate k
  linear_combination k_s x (t x) C * div_mul_cancel₀ (h x) hs.ne'

theorem runRate_loss {b : ℝ} (hC : C ∈ boxI) (hb : 0 < b)
    (hs : IsControl C x s) (hu : IsControl C x u) :
    runRate C x b s u ≤ -(1 / 10) * (b / s * (s - u) ^ 2) ∧
      (runRate C x b s u = 0 ↔ s = u) := by
  have hw := div_pos hb hs.mem_Ioo.1
  have hle : runRate C x b s u ≤ -(1 / 10) * (b / s * (s - u) ^ 2) := by
    unfold runRate
    linarith only [mul_le_mul_of_nonneg_left (k_taylor_le hC hs hu) hw.le]
  refine ⟨hle, ?_, ?_⟩
  · intro he
    by_contra hne
    have := mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · rintro rfl
    simp [runRate]

theorem hasDerivWithinAt_runPotential_matched (ht : IsRegularProfile C J t)
    (hI : I ⊆ J) (hx : x ∈ I) (hr : RunDerivAt I x (t x) h X F) :
    HasDerivWithinAt (fun y => runPotential C t y (h y) (X y) (F y)) 0 I x := by
  simpa only [runRate, sub_self, mul_zero] using
    hasDerivWithinAt_runPotential ht hI hx (ht x (hI hx)).1 hr

end

end DelaunayChains.LimitFigure
