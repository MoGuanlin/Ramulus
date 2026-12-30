import DelaunayDirect.EndRegions.ProfilePicard

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {c r v y : ℝ} {J : Set ℝ} {V : ℝ → ℝ}

lemma profileG_slope_within (hd : HasDerivWithinAt V (odeRHS c r (V r)) J r) :
    HasDerivWithinAt (G_of c V) (c * sin r + odeRHS c r (V r)) J r := by
  have h := ((hasDerivAt_cos r).const_mul c).const_sub 1
  rw [mul_neg, neg_neg] at h
  exact h.hasDerivWithinAt.fun_add hd

lemma profileG_second_within (hV : IsIntegralCurveOn V (odeRHS c) J)
    (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J) (hv : 0 < V r) (hb : 1 < c * sin r) :
    HasDerivWithinAt (derivWithin (G_of c V) J) (c * cos r + profileVpp c r (V r)) J r := by
  have hd := ((hasDerivAt_sin r).const_mul c).hasDerivWithinAt.fun_add
    (profile_slope_hasDerivWithinAt (hV r hr) hv hb)
  exact hd.congr_of_mem (fun x hx =>
    (profileG_slope_within (hV x hx)).derivWithin (hJ x hx)) hr

structure ProfileBoundsAt (c r v y : ℝ) : Prop where
  sine : 1.1 < c * sin r
  coord : odeP c r v ∈ Ioo (0.05 : ℝ) 0.8
  state : 0.0025 < v
  slope : |odeRHS c r v| < 0.22
  second : profileVpp c r v ∈ Ioo (0 : ℝ) 0.8
  sensitivity : |y| < 40
  gSlope : c * sin r + odeRHS c r v ∈ Ioo (0.95 : ℝ) 1.6
  gSecond : |c * cos r + profileVpp c r v| < 1.9

namespace ProfileBoundsAt

lemma pos (h : ProfileBoundsAt c r v y) : 0 < v := lt_trans (by norm_num) h.state

lemma regular (h : ProfileBoundsAt c r v y) : 1 < c * sin r :=
  lt_trans (by norm_num) h.sine

theorem derivatives (h : ProfileBoundsAt c r (V r) y)
    (hV : IsIntegralCurveOn V (odeRHS c) J) (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J) :
    |derivWithin V J r| < 0.22 ∧
    derivWithin (derivWithin V J) J r ∈ Ioo (0 : ℝ) 0.8 ∧
    derivWithin (G_of c V) J r ∈ Ioo (0.95 : ℝ) 1.6 ∧
    |derivWithin (derivWithin (G_of c V) J) J r| < 1.9 := by
  have hu := hJ r hr
  rw [(hV r hr).derivWithin hu, (profile_second_within hV hJ hr h.pos h.regular).derivWithin hu,
    (profileG_slope_within (hV r hr)).derivWithin hu,
    (profileG_second_within hV hJ hr h.pos h.regular).derivWithin hu]
  exact ⟨h.slope, h.second, h.gSlope, h.gSecond⟩

end ProfileBoundsAt

open scoped Pointwise

variable {C P D : Set ℝ}

def profileVppRange (C J P D : Set ℝ) : Set ℝ :=
  let b := C * (sin '' J)
  let a := C * (cos '' J)
  b * P / {2} + a * P * P / ({1} - P * P) + (P + {1} / P) * D / {2}

theorem profileVpp_mem (hc : c ∈ C) (hr : r ∈ J) (hp : odeP c r v ∈ P)
    (hd : odeRHS c r v ∈ D) : profileVpp c r v ∈ profileVppRange C J P D := by
  have hb := Set.mul_mem_mul hc (mem_image_of_mem sin hr)
  have ha := Set.mul_mem_mul hc (mem_image_of_mem cos hr)
  have hone := mem_singleton (1 : ℝ)
  have htwo := mem_singleton (2 : ℝ)
  rw [profileVpp, profileHr, profileHv, pow_two, ← mul_assoc (c * cos r), div_mul_eq_mul_div]
  exact Set.add_mem_add (Set.add_mem_add (Set.div_mem_div (Set.mul_mem_mul hb hp) htwo)
    (Set.div_mem_div (Set.mul_mem_mul (Set.mul_mem_mul ha hp) hp)
      (Set.sub_mem_sub hone (Set.mul_mem_mul hp hp))))
    (Set.div_mem_div (Set.mul_mem_mul (Set.add_mem_add hp (Set.div_mem_div hone hp)) hd) htwo)

end DelaunayDirect.EndRegions
