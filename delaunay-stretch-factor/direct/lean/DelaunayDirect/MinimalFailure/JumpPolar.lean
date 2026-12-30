import DelaunayDirect.MinimalFailure.CompactMoves
import DelaunayDirect.MinimalFailure.JumpSpace

namespace DelaunayDirect.MinimalFailure.JumpPropagation
open DirectModel Real Scaled Coordinates
noncomputable section

def toTriple (a : Endpoint) : Triple := (x a, y a, b a)

def radius (d : Triple) : ℝ := √(d.1 ^ 2 + d.2.1 ^ 2)

theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

def polar (d : Triple) (φ e : ℝ) : Point :=
  (radius d, φ, arccos (d.2.1 / radius d), e, d.2.2 / radius d)

theorem polar_mem (d : Triple) (φ e : ℝ) :
    (decode (polar d φ e)).2.t ∈ Set.Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem polar_eq (a : Endpoint) (hw : 0 < a.1) (ht : a.2.t ∈ Set.Icc 0 π) :
    polar (toTriple a) a.2.φ a.2.e = encode a := by
  have h : radius (toTriple a) = a.1 := by
    simp only [radius, toTriple, norm_sq, sqrt_sq hw.le]
  rw [polar, h]
  simp only [toTriple, y, b, mul_div_cancel_left₀ _ hw.ne', arccos_cos ht.1 ht.2, encode]

theorem continuousAt_polar {d : Triple} (hw : 0 < radius d) (φ e : ℝ) :
    ContinuousAt (fun q => polar q φ e) d := by
  have hc := continuous_radius.continuousAt (x := d)
  exact hc.prodMk (continuousAt_const.prodMk
    ((continuous_snd.fst.continuousAt.div hc hw.ne').arccos.prodMk
      (continuousAt_const.prodMk (continuous_snd.snd.continuousAt.div hc hw.ne'))))

theorem toTriple_polar {d : Triple} (hx : 0 ≤ d.1) (hw : 0 < radius d) (φ e : ℝ) :
    toTriple (decode (polar d φ e)) = d := by
  let a := decode (polar d φ e)
  have hy : y a = d.2.1 := by
    have h : d.2.1 ^ 2 ≤ d.1 ^ 2 + d.2.1 ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have lo : -1 ≤ d.2.1 / radius d := by
      rw [le_div_iff₀ hw, neg_one_mul]
      exact neg_sqrt_le_of_sq_le h
    have hi : d.2.1 / radius d ≤ 1 := by
      rw [div_le_iff₀ hw, one_mul]
      exact le_sqrt_of_sq_le h
    exact (congrArg (radius d * ·) (cos_arccos lo hi)).trans (mul_div_cancel₀ _ hw.ne')
  have ht := polar_mem d φ e
  have ha : 0 ≤ x a := mul_nonneg hw.le (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  refine Prod.ext ((sq_eq_sq₀ ha hx).mp ?_) (Prod.ext hy (mul_div_cancel₀ _ hw.ne'))
  have hs : a.1 ^ 2 = d.1 ^ 2 + d.2.1 ^ 2 :=
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn := norm_sq a
  rw [hy, hs] at hn
  exact add_right_cancel hn

variable {a c : Endpoint} {l μ : ℝ}

theorem face_of_rotation (ha : 0 < a.1) (hc : 0 < c.1)
    (rot : toTriple c = (x a * cos l - y a * sin l, x a * sin l + y a * cos l, b a))
    (near : a.2.t - c.2.t - l ∈ Set.Ioo (-(2 * π)) (2 * π)) :
    a.1 = c.1 ∧ a.2.h = c.2.h ∧ a.2.t - c.2.t = l := by
  simp only [toTriple, Prod.mk.injEq] at rot
  obtain ⟨hx, hy, hb⟩ := rot
  have hw : a.1 = c.1 := by
    apply (sq_eq_sq₀ ha.le hc.le).mp
    rw [← norm_sq a, ← norm_sq c, hx, hy]
    linear_combination -(x a ^ 2 + y a ^ 2) * sin_sq_add_cos_sq l
  simp only [x, y, b, ← hw] at hx hy hb
  refine ⟨hw, mul_left_cancel₀ ha.ne' hb.symm, sub_eq_zero.mp ?_⟩
  have hs : sin c.2.t = sin (a.2.t - l) := by
    apply mul_left_cancel₀ ha.ne'
    rw [hx, sin_sub]
    ring
  have hd : cos c.2.t = cos (a.2.t - l) := by
    apply mul_left_cancel₀ ha.ne'
    rw [hy, cos_sub]
    ring
  apply (cos_eq_one_iff_of_lt_of_lt near.1 near.2).mp
  rw [sub_right_comm, cos_sub, ← hs, ← hd, ← sq, ← sq, cos_sq_add_sin_sq]

structure TrialData (a c : Endpoint) (μ : ℝ) : Prop where
  orient : a.2.φ = c.2.φ
  width : x a = x c
  jump : trialMu a.1 c.1 a.2 c.2 = μ
  height : a.1 * (a.2.h - cos a.2.φ * cos a.2.t) =
    c.1 * (c.2.h - cos c.2.φ * cos c.2.t)
  cot_lt : cot c.2.t < cot a.2.t
  order : a.2.t < c.2.t

theorem trial_of_jump (ha : 0 < a.1) (hs : a.2.t ∈ Set.Ioo 0 π)
    (hr : c.2.t ∈ Set.Ioo 0 π) (hφ : a.2.φ = c.2.φ) (hμ : 0 < μ)
    (eq : toTriple c = (x a, y a - μ, b a - μ * cos a.2.φ)) :
    TrialData a c μ := by
  simp only [toTriple, Prod.mk.injEq] at eq
  obtain ⟨hx, hy, hb⟩ := eq
  have ps := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have pr := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have drop : cot c.2.t < cot a.2.t := by
    have hd : y c < y a := hy.trans_lt (sub_lt_self _ hμ)
    rw [y_eq_cot c.1 pr, y_eq_cot a.1 ps, hx] at hd
    exact (mul_lt_mul_iff_right₀ (mul_pos ha ps)).mp hd
  refine ⟨hφ, hx.symm, ?_, ?_, drop, ?_⟩
  · change y a - y c = μ
    rw [hy, sub_sub_cancel]
  · rw [← hφ]
    simp only [y, b] at hy hb
    linear_combination cos a.2.φ * hy - hb
  · by_contra! h
    have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      ((sub_le_self _ hr.1.le).trans hs.2.le)
    rw [sin_sub] at hn
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_lt_div_iff₀ pr ps] at drop
    linarith only [hn, drop]

end
end DelaunayDirect.MinimalFailure.JumpPropagation
