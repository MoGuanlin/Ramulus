import DelaunayDirect.EndRegions.DelayedTests

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set PriceChecks Topology

variable {M : MatchingRootBounds} {P : ProfileBounds M} {R : ℕ → ProfileRowData}
  {φ z s x d : ℝ}

def trialSpeed (z s : ℝ) := (1 + z * cos s) / (1 + cos (j z s))

def trialRatio' (z s : ℝ) :=
  let se := sinc (j z s)
  (-sincSlope s) * se / (sinc s ^ 2 * (1 + se)) +
    (1 / sinc s + z) * sincSlope (j z s) * trialSpeed z s / (1 + se) ^ 2

lemma sinc_hasDerivAt_of_pos (hx : 0 < x) : HasDerivAt sinc (sincSlope x) x := by
  have hd := (hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx.ne'
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with y hy using sinc_of_ne_zero (ne_of_gt hy)
  rw [sincSlope, ite_eq_right hx.ne', sinc_of_ne_zero hx.ne']
  field_simp

lemma trialRatio_hasDerivAt (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    HasDerivAt (trialRatio z) (trialRatio' z s) s := by
  have hj := j_mem hz hs
  have hp := sinc_pos_on_cap (Ioc_subset_Icc_self hs)
  have he := sinc_pos_on_cap (Ioc_subset_Icc_self hj)
  have ht := (hasDerivAt_const s (1 : ℝ)).fun_div (sinc_hasDerivAt_of_pos hs.1) hp.ne'
  have hse := (sinc_hasDerivAt_of_pos hj.1).comp s (j_hasDerivAt_trial hz hs)
  refine (((ht.add_const z).fun_mul hse).fun_div (hse.const_add 1)
    (show 1 + sinc (j z s) ≠ 0 by positivity)).congr_deriv ?_
  simp only [Function.comp_apply, trialRatio', trialSpeed]
  field_simp
  ring

lemma trialRatio'_eq (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    trialRatio' z s =
      (cos (j z s) * trialSpeed z s * sin s - sin (j z s) * cos s) / sin s ^ 2 := by
  have hd := (j_hasDerivAt_trial hz hs).sin.fun_div (hasDerivAt_sin s) (sin_pos_on_cap hs).ne'
  exact (uniqueDiffOn_Ioc _ _ _ hs).eq_deriv _ (trialRatio_hasDerivAt hz hs).hasDerivWithinAt
    (hd.hasDerivWithinAt.congr_of_mem (fun _ hu => trialRatio_eq hz hu) hs)

def rawPartials (P : ProfileBounds M) (φ z s d : ℝ) : Raw :=
  ⟨w P φ z s, trialRatio z s * d, massWith P (r φ z s) (j z s) d,
    trialRatio' z s * G P (r φ z s) + trialRatio z s * (trialSpeed z s - 1) * d⟩

lemma rawAt_of_endG (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap)
    (hd : EndG R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (r φ z s) (G P (r φ z s)) d) :
    RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) φ z s (rawPartials P φ z s d) := by
  refine ⟨_, _, hd, ?_⟩
  rw [rawPartials, w, ← trialRatio_eq hz hs]
  rfl

lemma PriceChecks.ReadsExt.rawAt (read : ReadsExt R P) (φ : ℝ) (hz : z ∈ Icc (-1) 1)
    (hs : s ∈ Ioc 0 bCap) :
    RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) φ z s
      (rawPartials P φ z s (Gslope P (r φ z s))) :=
  rawAt_of_endG hz hs (read.endG _)

variable {f l h : ℝ → ℝ} {q df dl dh : ℝ}

lemma j_hasDerivAt_along (hl : HasDerivAt l dl q) (hh : HasDerivAt h dh q)
    (hz : l q ∈ Icc (-1) 1) (hs : h q ∈ Ioc 0 bCap) :
    HasDerivAt (fun y => j (l y) (h y))
      (sin (h q) / (1 + cos (j (l q) (h q))) * dl + trialSpeed (l q) (h q) * dh) q := by
  have hd := hh.fun_add (hl.fun_mul hh.sin)
  unfold trialSpeed j
  refine ((e_hasDerivAt (j_input_mem hz hs)).comp_of_eq q hd rfl).congr_deriv ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_mul]
  congr 1
  ring

lemma ratio_hasDerivAt_along (hl : HasDerivAt l dl q) (hh : HasDerivAt h dh q)
    (hz : l q ∈ Icc (-1) 1) (hs : h q ∈ Ioc 0 bCap) :
    HasDerivAt (fun y => sin (j (l y) (h y)) / sin (h y))
      (cos (j (l q) (h q)) / (1 + cos (j (l q) (h q))) * dl + trialRatio' (l q) (h q) * dh) q := by
  have hp := sin_pos_on_cap hs
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem hz hs))
  refine ((j_hasDerivAt_along hl hh hz hs).sin.fun_div hh.sin hp.ne').congr_deriv ?_
  rw [trialRatio'_eq hz hs]
  field_simp
  ring

theorem w_hasDerivWithinAt_along {U : Set ℝ}
    (hl : HasDerivAt l dl q) (hh : HasDerivAt h dh q)
    (hz : l q ∈ Icc (-1) 1) (hs : h q ∈ Ioc 0 bCap)
    (hg : HasDerivWithinAt (fun y => G P (r (f y) (l y) (h y)))
      (d * (df - dh + (sin (h q) / (1 + cos (j (l q) (h q))) * dl +
        trialSpeed (l q) (h q) * dh))) U q) :
    let W := rawPartials P (f q) (l q) (h q) d
    HasDerivWithinAt (fun y => w P (f y) (l y) (h y)) (df * W.wp + dl * W.wz + dh * W.ws) U q := by
  have hp := sin_pos_on_cap hs
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem hz hs))
  refine ((ratio_hasDerivAt_along hl hh hz hs).hasDerivWithinAt.fun_mul hg).congr_deriv ?_
  simp only [rawPartials, massWith, trialRatio_eq hz hs]
  field_simp
  ring

end DelaunayDirect.EndRegions
