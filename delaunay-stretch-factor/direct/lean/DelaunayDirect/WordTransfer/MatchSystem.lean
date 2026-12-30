import DelaunayDirect.WordTransfer.MatchAngles

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set
open scoped Topology

variable {a₀ c x y : ℝ} {V : ℝ → ℝ}

theorem boxE_domR_nhds (hE : (c, x, y) ∈ boxE) : domR ∈ 𝓝 x ∧ domR ∈ 𝓝 y := by
  obtain ⟨_, ⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hE
  unfold domR
  exact ⟨Icc_mem_nhds (by linarith only [hx]) (by linarith only [hx']),
    Icc_mem_nhds (by linarith only [hy]) (by linarith only [hy'])⟩

theorem hasDerivAt_G_of (hV : DifferentiableAt ℝ V y) :
    HasDerivAt (G_of c V) (c * sin y + deriv V y) y := by
  have h := (((hasDerivAt_cos y).const_mul c).const_sub 1).fun_add hV.hasDerivAt
  rw [mul_neg, neg_neg] at h
  exact h

theorem hasDerivAt_M_x (hb : π - x - y ∈ Ioc 0 1) (hV : DifferentiableAt ℝ V x) :
    HasDerivAt (fun u => M_of c V u y)
      (deriv V x + deriv d_ratio (π - x - y) * G_of c V y) x := by
  have hx := ((hasDerivAt_id' x).const_sub π).sub_const y
  have hd := (differentiableAt_d_ratio hb).hasDerivAt.comp x hx
  have h := hV.hasDerivAt.fun_sub (hd.mul_const (G_of c V y))
  rw [mul_neg_one, neg_mul, sub_neg_eq_add] at h
  exact h

theorem hasDerivAt_M_y (hb : π - x - y ∈ Ioc 0 1) (hV : DifferentiableAt ℝ V y) :
    HasDerivAt (fun v => M_of c V x v)
      (deriv d_ratio (π - x - y) * G_of c V y -
        d_ratio (π - x - y) * (c * sin y + deriv V y)) y := by
  have hy := (hasDerivAt_id' y).const_sub (π - x)
  have hd := (differentiableAt_d_ratio hb).hasDerivAt.comp y hy
  have h := (hd.fun_mul (hasDerivAt_G_of (c := c) hV)).const_sub (V x)
  rw [mul_neg_one, neg_mul, neg_add, neg_neg, ← sub_eq_add_neg] at h
  exact h

private theorem zero_derivative_iff {f : ℝ → ℝ} {r d : ℝ} (h : HasDerivAt f d r) :
    HasDerivAt f 0 r ↔ d = 0 :=
  ⟨h.unique, fun he => he ▸ h⟩

theorem isMatchTriple_iff :
    IsMatchTriple a₀ c x y V ↔
      (c, x, y) ∈ boxE ∧ IsRegularODE a₀ c domR V ∧
      M_of c V x y = 0 ∧
      deriv V x + deriv d_ratio (π - x - y) * G_of c V y = 0 ∧
      deriv d_ratio (π - x - y) * G_of c V y -
        d_ratio (π - x - y) * (c * sin y + deriv V y) = 0 := by
  unfold IsMatchTriple
  refine and_congr_right fun hE => and_congr_right fun hV => and_congr_right fun _ => ?_
  have hdiff {r : ℝ} (hr : domR ∈ 𝓝 r) : DifferentiableAt ℝ V r :=
    ((hV.2 r (mem_of_mem_nhds hr)).2.hasDerivAt hr).differentiableAt
  obtain ⟨hx, hy⟩ := boxE_domR_nhds hE
  have hb := boxE_b_mem hE
  exact and_congr (zero_derivative_iff (hasDerivAt_M_x hb (hdiff hx)))
    (zero_derivative_iff (hasDerivAt_M_y hb (hdiff hy)))

end DelaunayDirect.WordTransfer
