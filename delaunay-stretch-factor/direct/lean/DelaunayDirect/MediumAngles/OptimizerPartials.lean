import DelaunayDirect.MediumAngles.ProfileDerivative

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t : ℝ}

def kRT (M : MatchingRootBounds) (r t p : ℝ) : ℝ :=
  M.C_circ * sin (r + t) + 2 * cos t * p

theorem kR_hasDerivWithinAt (M : MatchingRootBounds) {f g p : ℝ → ℝ} {u f' g' q : ℝ} {S J : Set ℝ}
    (hf : HasDerivWithinAt f f' S u) (hg : HasDerivWithinAt g g' S u)
    (hp : HasDerivWithinAt p q J (f u)) (hm : MapsTo f S J) :
    HasDerivWithinAt (fun y => kR M (f y) (g y) (p (f y)))
      (kRR M (f u) (g u) q * f' + kRT M (f u) (g u) (p (f u)) * g') S u := by
  have h₁ := (hf.fun_add hg).cos.const_mul (-M.C_circ)
  have h₂ := (hg.sin.const_mul 2).fun_mul (hp.comp u hf hm)
  refine (h₁.fun_add h₂).congr_deriv ?_
  simp only [Function.comp_apply, kRR, kRT]
  ring

def profileD₀R (r t : ℝ) : ℝ :=
  kRT M r t (deriv P.V_ext r) - cos t * kRR M r t (deriv (deriv P.V_ext) r)

def profileD₀T (r t : ℝ) : ℝ :=
  -2 * sin t * (P.V_ext r - sin t * deriv P.V_ext r) - 2 * cos t ^ 2 * deriv P.V_ext r
    - sin t * (1 + M.C_circ * cos (r + t)) + (1 - cos t) * M.C_circ * sin (r + t)

theorem profileSlope_hasDerivAt (hr : r ∈ Icc (T M) P.R_zero) :
    HasDerivAt (deriv P.V_ext) (deriv (deriv P.V_ext) r) r :=
  (differentiableAt_of_deriv_ne_zero
    (P.hV_ext_convex r (profile_mem_domExt P hr)).ne').hasDerivAt

theorem profileD₀_hasDerivAt {f g : ℝ → ℝ} {u f' g' : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) (hr : f u ∈ Icc (T M) P.R_zero) :
    HasDerivAt (fun y => profileD₀ P (f y) (g y))
      (profileD₀R P (f u) (g u) * f' + profileD₀T P (f u) (g u) * g') u := by
  have hv := (V_ext_hasDerivAt P (profile_mem_interior P hr)).differentiableAt.hasDerivAt.comp u hf
  have hp := (profileSlope_hasDerivAt P hr).comp u hf
  have h₁ := (hg.cos.const_mul 2).fun_mul (hv.fun_sub (hg.sin.fun_mul hp))
  have h₂ := (hg.cos.const_sub 1).fun_mul (((hf.fun_add hg).cos.const_mul M.C_circ).const_add 1)
  refine (h₁.fun_sub h₂).congr_deriv ?_
  simp only [Function.comp_apply, profileD₀R, profileD₀T, kRT, kRR]
  ring

theorem profileD₀_hasDerivAt_r (hr : r ∈ Icc (T M) P.R_zero) (t : ℝ) :
    HasDerivAt (fun y => profileD₀ P y t) (profileD₀R P r t) r := by
  simpa using profileD₀_hasDerivAt P (hasDerivAt_id' r) (hasDerivAt_const r t) hr

theorem profileD₀_hasDerivAt_t (hr : r ∈ Icc (T M) P.R_zero) (t : ℝ) :
    HasDerivAt (profileD₀ P r) (profileD₀T P r t) t := by
  simpa using profileD₀_hasDerivAt P (hasDerivAt_const t r) (hasDerivAt_id' t) hr

theorem profileD₀T_eq_zero (hr : r ∈ Icc (T M) P.R_zero) (ht : t ∈ Ioo 0 P_pi2)
    (hz : profileD₀ P r t = 0) : profileD₀T P r t = 0 := by
  have hm : IsMinOn (profileD₀ P r) (Ioo 0 P_pi2) t :=
    fun _ hu => hz.trans_le (profileD₀_nonneg P (profile_mem_interior P hr) hu)
  exact (hm.isLocalMin (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
    (profileD₀_hasDerivAt_t P hr t)

theorem profileD₀_partials_ext (hr : r ∈ Icc (T M) P.R_zero) :
    profileD₀R P r (P.beta_ext r) = 0 ∧ profileD₀T P r (P.beta_ext r) = 0 := by
  have ht := P.hbeta_ext_mem r (profile_mem_domExt P hr)
  refine ⟨?_, profileD₀T_eq_zero P hr ht (profileD₀_beta_ext P hr)⟩
  let j (s : ℝ) := if s < T M then beta M s else P.beta_ext s
  have hz (s : ℝ) (hs : s ∈ profileInterior) : profileD₀ P s (j s) = 0 := by
    unfold j
    split_ifs with h
    · exact profileD₀_beta P ⟨hs.1.le, by linarith [(T_bounds M).2]⟩ hs
    have he : s ∈ domExt M.a0 := ⟨le_of_not_gt h, hs.2.le⟩
    rw [profileD₀_eq_gap P hs (P.hbeta_ext_mem s he), odeRHS_eq_beta_ext P he, sub_self, mul_zero]
  have hi := profile_mem_interior P hr
  have hn : profileInterior ∈ 𝓝 r := Ioo_mem_nhds hi.1 hi.2
  have hd : HasDerivAt (fun y => profileD₀ P y (j y)) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_mem_set.mpr hn).mono hz)
  have hm : IsMinOn (fun y => profileD₀ P y (P.beta_ext r) - profileD₀ P y (j y))
      profileInterior r := by
    intro y hy
    simp only [mem_ofPred_eq, hz _ hi, hz _ hy, profileD₀_beta_ext P hr, sub_zero]
    exact profileD₀_nonneg P hy ht
  simpa only [sub_zero] using (hm.isLocalMin hn).hasDerivAt_eq_zero
    ((profileD₀_hasDerivAt_r P hr (P.beta_ext r)).fun_sub hd)

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem profileD₀_partials_free (hr : r ∈ Icc (T M) (r₁ M)) :
    profileD₀R P r (d M r) = 0 ∧ profileD₀T P r (d M r) = 0 := by
  have hm := H.free_mem_profile P hr
  have hi := profile_mem_interior P hm
  have hc := H.free_subset hr
  have ht : beta M r ∈ Ioo 0 P_pi2 := M.hbeta_mem _ M.hmatch.1.1 r hc
  have hz := profileD₀T_eq_zero P hm ht (profileD₀_beta P hc hi)
  have hn : domR ∈ 𝓝 r := Icc_mem_nhds hi.1 (by linarith [hr.2, H.r₁_spec.1.2])
  have hd : HasDerivAt (fun y => profileD₀ P y (beta M y)) 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hn, Ioo_mem_nhds hi.1 hi.2] with y hy hy'
    exact profileD₀_beta P hy hy'
  have hchain := profileD₀_hasDerivAt P (hasDerivAt_id' r) (beta_differentiable M hc).hasDerivAt hm
  rw [d, min_eq_left hr.2]
  exact ⟨by simpa only [hz, zero_mul, mul_one, add_zero] using hchain.unique hd, hz⟩

theorem kT_free (hr : r ∈ Icc (T M) (r₁ M)) :
    kT P r (d M r) = cos (d M r) * kR M r (d M r) (deriv P.V_ext r) := by
  rw [← sub_eq_zero, kT_sub_cos_mul_kR, B_profile P (H.free_mem_profile P hr)]
  exact H.profileD₀_free P hr

theorem kRT_free (hr : r ∈ Icc (T M) (r₁ M)) :
    kRT M r (d M r) (deriv P.V_ext r) =
      cos (d M r) * kRR M r (d M r) (deriv (deriv P.V_ext) r) :=
  sub_eq_zero.mp (H.profileD₀_partials_free P hr).1

theorem d_hasDerivWithinAt_free (hr : r ∈ Icc (T M) (r₁ M)) :
    HasDerivWithinAt (d M) (deriv (beta M) r) (Icc (T M) (r₁ M)) r := by
  apply (beta_differentiable M (H.free_subset hr)).hasDerivAt.hasDerivWithinAt.congr_of_mem _ hr
  exact fun y hy => by rw [d, min_eq_left hy.2]

theorem frozenX_derivative_free (hr : r ∈ Icc (T M) (r₁ M)) :
    let dx := 1 + cos (d M r) * deriv (beta M) r
    0 < dx ∧ HasDerivWithinAt (frozenX M) dx (Icc (T M) (r₁ M)) r := by
  refine ⟨?_, (hasDerivWithinAt_id r _).fun_add (H.d_hasDerivWithinAt_free hr).sin⟩
  rw [d, min_eq_left hr.2]
  exact lt_trans (by norm_num) (M.hbeta_deriv r (H.free_subset hr)).2

theorem free_parameter_derivatives (hr : r ∈ Icc (T M) (r₁ M)) :
    let dx := 1 + cos (d M r) * deriv (beta M) r
    HasDerivWithinAt (fun y => k P y (d M y))
      (kR M r (d M r) (deriv P.V_ext r) * dx) (Icc (T M) (r₁ M)) r ∧
    HasDerivWithinAt (fun y => kR M y (d M y) (deriv P.V_ext y))
      (kRR M r (d M r) (deriv (deriv P.V_ext) r) * dx) (Icc (T M) (r₁ M)) r := by
  have hi := hasDerivWithinAt_id r (Icc (T M) (r₁ M))
  have hd := H.d_hasDerivWithinAt_free hr
  have hm := H.free_mem_profile P hr
  have hsub : MapsTo id (Icc (T M) (r₁ M)) (Icc (T M) P.R_zero) :=
    fun _ => H.free_mem_profile P
  constructor
  · refine (k_hasDerivWithinAt P hi hd (B_profile_hasDerivWithinAt P hm) hsub).congr_deriv ?_
    rw [id_eq, H.kT_free P hr]
    ring
  · refine (kR_hasDerivWithinAt M hi hd
      (profileSlope_hasDerivAt P hm).hasDerivWithinAt hsub).congr_deriv ?_
    rw [id_eq, H.kRT_free P hr]
    ring

end CrossingSigns

end

end DelaunayDirect.MediumAngles
