import DelaunayChains.ODEModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DelaunayChains.ExactValue

open ODEModel Set
noncomputable section

def regularSlice (c x : ℝ) := {t | t ∈ Ioo (0 : ℝ) 1 ∧ Q_poly c x t < 0}

theorem convex_regularSlice {c : ℝ} (hc : c ∈ boxI) (x : ℝ) :
    Convex ℝ (regularSlice c x) := by
  have hc' : 0 < c ∧ c < 2 := by
    unfold boxI c0_center at hc
    constructor <;> linarith [hc.1, hc.2]
  have hB : 0 < 2 + B_coef c x := by
    unfold B_coef
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) hc'.1.le]
  rintro t ⟨ht, hQ⟩ u ⟨hu, hR⟩ a b ha hb hab
  refine ⟨convex_Ioo _ _ ht hu ha hb hab, ?_⟩
  calc
    Q_poly c x (a • t + b • u) =
        a * Q_poly c x t + b * Q_poly c x u - (2 + B_coef c x) * a * b * (t - u)^2 := by
      rw [show a = 1 - b by linarith]
      simp only [Q_poly, smul_eq_mul]
      ring
    _ ≤ a * Q_poly c x t + b * Q_poly c x u := sub_le_self _ (by positivity)
    _ < 0 := convex_Iio (𝕜 := ℝ) (0 : ℝ) hQ hR ha hb hab

theorem hasDerivAt_W_value (c x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => V0_fun c x u + 1 + B_coef c x)
      (-t * Q_poly c x t / ell t ^ 5) t := by
  have h : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hl : 0 < ell t := Real.sqrt_pos.2 h
  have he : HasDerivAt ell (-t / ell t) t := by
    apply (((hasDerivAt_id' t).fun_pow 2).const_sub 1 |>.sqrt h.ne').congr_deriv
    unfold ell
    norm_num
    ring
  have hn := (((hasDerivAt_id' t).fun_pow 2).const_mul 2 |>.const_sub 1).fun_add
    (((hasDerivAt_id' t).fun_pow 3).const_mul (A_coef c x))
  have hd := (hn.fun_div (he.fun_pow 3) (pow_ne_zero _ hl.ne')).fun_add
    ((hasDerivAt_const t (B_coef c x)).fun_div he hl.ne')
  apply ((hd.add_const 1).add_const (B_coef c x)).congr_deriv
  calc
    _ = ((-4*t + 3*A_coef c x*t^2) * ell t^2 +
          3*t*(1 - 2*t^2 + A_coef c x*t^3) + B_coef c x*t*ell t^2) / ell t^5 := by
      norm_num
      field_simp
      ring
    _ = _ := by
      rw [show ell t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt h.le]
      unfold Q_poly
      ring

theorem strictMonoOn_W_value {c : ℝ} (hc : c ∈ boxI) (x : ℝ) :
    StrictMonoOn (fun u => V0_fun c x u + 1 + B_coef c x) (regularSlice c x) := by
  refine strictMonoOn_of_deriv_pos (convex_regularSlice hc x)
    (fun t ht => (hasDerivAt_W_value c x ht.1).continuousAt.continuousWithinAt) ?_
  intro t ht
  obtain ⟨⟨h₀, h₁⟩, hQ⟩ := interior_subset ht
  rw [(hasDerivAt_W_value c x ⟨h₀, h₁⟩).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos h₀) hQ)
    (pow_pos (Real.sqrt_pos.2 (by nlinarith)) _)

private def rhsSlope (c x t : ℝ) : ℝ :=
  let v := 1 - B_coef c x - A_coef c x * t
  let dQ := -(3 * A_coef c x) + (2 + B_coef c x) * (2 * t)
  ((-(2 * t) * v + (1 - t^2) * (-A_coef c x)) * Q_poly c x t -
    (1 - t^2) * v * dQ) / Q_poly c x t ^ 2

private theorem hasDerivAt_rhs {c x t : ℝ} (hQ : Q_poly c x t < 0) :
    HasDerivAt (odeRHS c x) (rhsSlope c x t) t := by
  have hi := hasDerivAt_id' t
  have hv := (hi.const_mul (A_coef c x)).const_sub (1 - B_coef c x)
  have hd := ((hi.const_mul (3 * A_coef c x)).const_sub (1 - B_coef c x)).fun_add
    ((hi.fun_pow 2).const_mul (2 + B_coef c x))
  apply ((((hi.fun_pow 2).const_sub 1).fun_mul hv).fun_div hd hQ.ne).congr_deriv
  norm_num [rhsSlope, Q_poly]

private theorem continuous_profile {c : ℝ} {J : Set ℝ} {p : ℝ → ℝ}
    (hp : IsRegularProfile c J p) : ContinuousOn p J :=
  fun x hx => (hp x hx).2.2.2.continuousWithinAt

private theorem compact_between {a b : ℝ} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    IsCompact {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ segment ℝ (p z.1) (q z.1)} := by
  let R := Icc a b ×ˢ Icc (0 : ℝ) 1
  let F (z : ℝ × ℝ) := (z.1, (1 - z.2) * p z.1 + z.2 * q z.1)
  have hF : ContinuousOn F R := by
    have hfst : MapsTo Prod.fst R (Icc a b) := fun _ hz => hz.1
    exact continuousOn_fst.prodMk
      (((continuousOn_const.sub continuousOn_snd).mul (hp.comp continuousOn_fst hfst)).add
        (continuousOn_snd.mul (hq.comp continuousOn_fst hfst)))
  convert (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hF using 1
  ext ⟨x, t⟩
  simp only [mem_ofPred_eq, segment_eq_image, smul_eq_mul, mem_image, F, Prod.exists,
    mem_prod, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, u, hu, rfl⟩
    exact ⟨x, u, ⟨hx, hu⟩, rfl, rfl⟩
  · rintro ⟨y, u, ⟨hy, hu⟩, rfl, rfl⟩
    exact ⟨hy, u, hu, rfl⟩

private theorem rhs_bound {a b c : ℝ} {p q : ℝ → ℝ} (hc : c ∈ boxI)
    (hp : IsRegularProfile c (Icc a b) p) (hq : IsRegularProfile c (Icc a b) q) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b,
      ‖odeRHS c x (p x) - odeRHS c x (q x)‖ ≤ K * ‖p x - q x‖ := by
  let E := {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ segment ℝ (p z.1) (q z.1)}
  have hQ : ∀ z ∈ E, Q_poly c z.1 z.2 < 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨hp₀, hp₁, hpQ, _⟩ := hp x hx
    obtain ⟨hq₀, hq₁, hqQ, _⟩ := hq x hx
    exact ((convex_regularSlice hc x).segment_subset
      ⟨⟨hp₀, hp₁⟩, hpQ⟩ ⟨⟨hq₀, hq₁⟩, hqQ⟩ ht).2
  have hcont : ContinuousOn (fun z => rhsSlope c z.1 z.2) E := by
    unfold rhsSlope
    dsimp only
    apply ContinuousOn.div₀
    · unfold Q_poly A_coef B_coef
      fun_prop
    · unfold Q_poly A_coef B_coef
      fun_prop
    · exact fun z hz => pow_ne_zero _ (hQ z hz).ne
  obtain ⟨M, hM⟩ := (compact_between (continuous_profile hp) (continuous_profile hq)).bddAbove_image
    hcont.norm
  refine ⟨max M 1, lt_max_of_lt_right zero_lt_one, fun x hx => ?_⟩
  exact (convex_segment (𝕜 := ℝ) (p x) (q x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := rhsSlope c x) (fun t ht => (hasDerivAt_rhs (hQ (x, t) ⟨hx, ht⟩)).hasDerivWithinAt)
    (fun t ht => (hM (mem_image_of_mem _ (show (x, t) ∈ E from ⟨hx, ht⟩))).trans (le_max_left _ _))
    (right_mem_segment ..) (left_mem_segment ..)

private theorem zero_on_short_interval {u v K : ℝ} {f f' : ℝ → ℝ}
    (huv : u ≤ v) (hK : 0 < K) (hshort : K * (v - u) < 1)
    (hf : ∀ x ∈ Icc u v, HasDerivWithinAt f (f' x) (Icc u v) x)
    (hc : ContinuousOn f' (Icc u v)) (hb : ∀ x ∈ Icc u v, ‖f' x‖ ≤ K * ‖f x‖)
    (hu : f u = 0) : f v = 0 := by
  have hf₀ : ContinuousOn f (Icc u v) := fun x hx => (hf x hx).continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hf₀.norm
  have hsub : Icc u m ⊆ Icc u v := Icc_subset_Icc_right hm.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.1 (hf₀.mono hsub)
    (fun x hx => ((hf x (hsub (mem_Icc_of_Ioo hx))).mono hsub).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) ((hc.mono hsub).intervalIntegrable_of_Icc hm.1)
  have hle : ‖∫ x in u..m, f' x‖ ≤ K * ‖f m‖ * |m - u| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hm.1]
    intro x hx
    have hx' := hsub (Ioc_subset_Icc_self hx)
    exact (hb x hx').trans (mul_le_mul_of_nonneg_left (hmax hx') hK.le)
  rw [hint, hu, sub_zero, abs_of_nonneg (sub_nonneg.mpr hm.1), mul_right_comm] at hle
  have hsmall : K * (m - u) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hm.2 le_rfl) hK.le) hshort
  apply norm_le_zero_iff.mp
  refine (hmax (right_mem_Icc.mpr huv)).trans (le_of_not_gt fun hpos => ?_)
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left hpos hsmall)

theorem regularProfile_eqOn {a b c : ℝ} {p q : ℝ → ℝ} (hc : c ∈ boxI)
    (hp : IsRegularProfile c (Icc a b) p) (hq : IsRegularProfile c (Icc a b) q)
    (ha : p a = q a) : EqOn p q (Icc a b) := by
  obtain ⟨K, hK, hb⟩ := rhs_bound hc hp hq
  have cont (r : ℝ → ℝ) (hr : IsRegularProfile c (Icc a b) r) :
      ContinuousOn (fun x => odeRHS c x (r x)) (Icc a b) := by
    have h := continuous_profile hr
    unfold odeRHS
    apply ContinuousOn.div₀
    · unfold A_coef B_coef
      fun_prop
    · unfold Q_poly A_coef B_coef
      fun_prop
    · exact fun x hx => (hr x hx).2.2.1.ne
  have step {u v : ℝ} (hu : a ≤ u) (hv : v ∈ Icc u b) (hs : K * (v - u) < 1)
      (heq : p u = q u) : p v = q v := by
    have hsub := Icc_subset_Icc hu hv.2
    exact sub_eq_zero.mp (zero_on_short_interval (f := p - q) hv.1 hK hs
      (fun x hx => ((hp x (hsub hx)).2.2.2.sub (hq x (hsub hx)).2.2.2).mono hsub)
      (((cont p hp).sub (cont q hq)).mono hsub) (fun x hx => hb x (hsub hx)) (sub_eq_zero.mpr heq))
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * K * (x - a))
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact step le_rfl hx (by linarith) ha
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases h : 2 * K * (x - a) ≤ n
    · exact ih hx h
    let u := a + n / (2 * K)
    have hau : a ≤ u := le_add_of_nonneg_right (by positivity)
    have hux : u ≤ x := by
      dsimp [u]
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
    have hu : 2 * K * (u - a) = n := by dsimp [u]; field_simp; ring
    exact step hau ⟨hux, hx.2⟩ (by linarith) (ih ⟨hau, hux.trans hx.2⟩ hu.le)

end
end DelaunayChains.ExactValue
