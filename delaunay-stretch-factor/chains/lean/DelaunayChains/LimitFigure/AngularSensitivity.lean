import DelaunayChains.LimitFigure.SwitchSensitivity
import DelaunayChains.LimitFigure.PotentialSensitivity

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open scoped Topology

noncomputable section

variable (fig : LimitFigureBounds) {C x : ℝ} {y : ℝ × ℝ}

def anchorZAcceleration (C x : ℝ) : ℝ :=
  let t := fig.tFam C x
  A_coef C x * t / ell t - B_coef C x * (1 / ell t ^ 3 - 1) -
    (1 - B_coef C x - A_coef C x * t) / ell t ^ 3

def anchorWVelocity (C x : ℝ) : ℝ := anchorZVelocity fig C x + 2 * C * cos x

def anchorWAcceleration (C x : ℝ) : ℝ := anchorZAcceleration fig C x - 2 * C * sin x

def dotWVelocity (C x : ℝ) : ℝ := dotZVelocity fig C x + 2 * cos x

theorem anchorZVelocity_eq_neg_k_s (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    anchorZVelocity fig C x = -k_s x (fig.tFam C x) C :=
  B₀_eq_neg_k_s (matched_control fig hC hx).mem_Ioo (Z_contact (fig.htFam_anchor C hC).1 hx)

theorem anchorZVelocity_eq (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    let t := fig.tFam C x
    anchorZVelocity fig C x =
      -t / ell t ^ 3 + B_coef C x * t / ell t + A_coef C x * (1 / ell t ^ 3 - 1) := by
  rw [anchorZVelocity_eq_neg_k_s fig hC hx, k_s]
  ring

theorem dotZVelocity_eq_anchorRun (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    let M := anchorRun fig C
    let t := fig.tFam C x
    dotZVelocity fig C x = ((M.A x).re / M.h x +
      (1 / ell t - 1) * (sin x * ell t + cos x * t)) / t := by
  have ht := (matched_control fig hC hx).mem_Ioo
  rw [dotZVelocity, dotZ_eq_anchorRun_re_div fig hC hx, k_C, sin_add, cos_arcsin,
    sin_arcsin (neg_one_lt_zero.trans ht.1).le ht.2.le, neg_mul, sub_neg_eq_add]
  rfl

theorem hasDerivWithinAt_anchorZVelocity_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (anchorZVelocity fig C) (anchorZAcceleration fig C x)
      (J_anchor fig.H) x :=
  (hasDerivWithinAt_neg_k_s (fig.htFam_anchor C hC).1 hx).congr_of_mem
    (fun _ hu => anchorZVelocity_eq_neg_k_s fig hC hu) hx

theorem hasDerivWithinAt_anchorWVelocity_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (anchorWVelocity fig C) (anchorWAcceleration fig C x)
      (J_anchor fig.H) x := by
  have hz := hasDerivWithinAt_anchorZVelocity_time fig hC hx
  refine (hz.add ((hasDerivAt_cos x).const_mul (2 * C)).hasDerivWithinAt).congr_deriv ?_
  rw [anchorWAcceleration, mul_neg, sub_eq_add_neg]

theorem hasDerivWithinAt_anchorWVelocity_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => anchorWVelocity fig c x) (dotWVelocity fig C x) boxI C := by
  have hb := ((hasDerivWithinAt_id C boxI).const_mul 2).mul_const (cos x)
  rw [mul_one] at hb
  exact (hasDerivWithinAt_anchorZVelocity_level fig hC hx).add hb

theorem j_mem_interior_anchor (hy : y ∈ boxB) :
    j_arg fig.wfun y.1 y.2 ∈ interior (J_anchor fig.H) := by
  obtain ⟨hl, hr⟩ := switch_order fig hy hy
  exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds hl (hr.trans_le (g_mem_anchor fig hy).2))

theorem gInterval_subset_anchor : gInterval ⊆ J_anchor fig.H := by
  intro g hg
  exact g_mem_anchor fig (p := (g, q0_center))
    (mem_boxB_iff.mpr ⟨hg, by simp [qInterval]⟩)

private theorem at_j {W : ℝ → ℝ} {v : ℝ} (hy : y ∈ boxB)
    (h : HasDerivWithinAt W v (J_anchor fig.H) (j_arg fig.wfun y.1 y.2)) :
    HasDerivAt W v (j_arg fig.wfun y.1 y.2) :=
  h.hasDerivAt (mem_interior_iff_mem_nhds.mp (j_mem_interior_anchor fig hy))

def D_g (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  anchorZVelocity fig C y.1 +
    rho_ratio fig.wfun y.2 * anchorWVelocity fig C (j_arg fig.wfun y.1 y.2)

def D_q (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  let j := j_arg fig.wfun y.1 y.2
  (-rho_q fig y.2) * anchorW fig C j -
    rho_ratio fig.wfun y.2 * anchorWVelocity fig C j * j_q fig y.2

def D_gg (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  anchorZAcceleration fig C y.1 -
    rho_ratio fig.wfun y.2 * anchorWAcceleration fig C (j_arg fig.wfun y.1 y.2)

def D_gq (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  let j := j_arg fig.wfun y.1 y.2
  rho_q fig y.2 * anchorWVelocity fig C j +
    rho_ratio fig.wfun y.2 * anchorWAcceleration fig C j * j_q fig y.2

def D_qq (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  let j := j_arg fig.wfun y.1 y.2
  (-rho_qq fig y.2) * anchorW fig C j -
    2 * rho_q fig y.2 * anchorWVelocity fig C j * j_q fig y.2 -
    rho_ratio fig.wfun y.2 * (anchorWAcceleration fig C j * j_q fig y.2 ^ 2 +
      anchorWVelocity fig C j * w_qq fig y.2)

def D_Cg (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  dotZVelocity fig C y.1 +
    rho_ratio fig.wfun y.2 * dotWVelocity fig C (j_arg fig.wfun y.1 y.2)

def D_Cq (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  let j := j_arg fig.wfun y.1 y.2
  (-rho_q fig y.2) * dotW fig C j -
    rho_ratio fig.wfun y.2 * dotWVelocity fig C j * j_q fig y.2

private theorem mismatch_g {Z W : ℝ → ℝ} {g q z' w' : ℝ}
    (hz : HasDerivWithinAt Z z' (J_anchor fig.H) g)
    (hw : HasDerivAt W w' (j_arg fig.wfun g q)) :
    HasDerivWithinAt (fun s => Z s - rho_ratio fig.wfun q * W (j_arg fig.wfun s q))
      (z' + rho_ratio fig.wfun q * w') gInterval g := by
  have hd := hw.comp_of_eq g (hasDerivAt_j_arg_g fig g q) rfl
  refine ((hz.mono (gInterval_subset_anchor fig)).sub
    (hd.const_mul (rho_ratio fig.wfun q)).hasDerivWithinAt).congr_deriv ?_
  ring

private theorem mismatch_q {W : ℝ → ℝ} {g q w' : ℝ} (z : ℝ) (hq : q ∈ Ioo 0 (π / 2))
    (hw : HasDerivAt W w' (j_arg fig.wfun g q)) :
    HasDerivAt (fun r => z - rho_ratio fig.wfun r * W (j_arg fig.wfun g r))
      (-rho_q fig q * W (j_arg fig.wfun g q) - rho_ratio fig.wfun q * w' * j_q fig q) q := by
  have hd := hw.comp q (hasDerivAt_j_arg_q fig g hq)
  refine (((hasDerivAt_rho_ratio fig hq).mul hd).const_sub z).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem hasDerivWithinAt_D_g (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun s => D fig C (s, y.2)) (D_g fig C y) gInterval y.1 :=
  mismatch_g fig (hasDerivWithinAt_anchorZ_time fig hC (g_mem_anchor fig hy))
    (at_j fig hy (hasDerivWithinAt_anchorW_time fig hC (j_mem_anchor fig hy)))

theorem hasDerivAt_D_q (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivAt (fun r => D fig C (y.1, r)) (D_q fig C y) y.2 :=
  mismatch_q fig (anchorZ fig C y.1) (q_mem_quadrant hy)
    (at_j fig hy (hasDerivWithinAt_anchorW_time fig hC (j_mem_anchor fig hy)))

theorem hasDerivWithinAt_D_gg (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun s => D_g fig C (s, y.2)) (D_gg fig C y) gInterval y.1 := by
  have hz := hasDerivWithinAt_anchorZVelocity_time fig hC (g_mem_anchor fig hy)
  have hw := at_j fig hy (hasDerivWithinAt_anchorWVelocity_time fig hC (j_mem_anchor fig hy))
  have hd := hw.comp_of_eq y.1 (hasDerivAt_j_arg_g fig y.1 y.2) rfl
  refine ((hz.mono (gInterval_subset_anchor fig)).add
    (hd.const_mul (rho_ratio fig.wfun y.2)).hasDerivWithinAt).congr_deriv ?_
  rw [D_gg, mul_neg_one, mul_neg, sub_eq_add_neg]

theorem hasDerivAt_D_gq (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivAt (fun r => D_g fig C (y.1, r)) (D_gq fig C y) y.2 := by
  have hq := q_mem_quadrant hy
  have hw := at_j fig hy (hasDerivWithinAt_anchorWVelocity_time fig hC (j_mem_anchor fig hy))
  have hd := (hasDerivAt_rho_ratio fig hq).mul (hw.comp y.2 (hasDerivAt_j_arg_q fig y.1 hq))
  refine (hd.const_add (anchorZVelocity fig C y.1)).congr_deriv ?_
  simp only [D_gq, Function.comp_apply, mul_assoc]

theorem hasDerivAt_D_qg (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivAt (fun s => D_q fig C (s, y.2)) (D_gq fig C y) y.1 := by
  have hj := j_mem_anchor fig hy
  have hg := hasDerivAt_j_arg_g fig y.1 y.2
  have hw := (at_j fig hy (hasDerivWithinAt_anchorW_time fig hC hj)).comp_of_eq y.1 hg rfl
  have hv := (at_j fig hy (hasDerivWithinAt_anchorWVelocity_time fig hC hj)).comp_of_eq y.1 hg rfl
  refine ((hw.const_mul (-rho_q fig y.2)).sub
    ((hv.const_mul (rho_ratio fig.wfun y.2)).mul_const (j_q fig y.2))).congr_deriv ?_
  simp only [D_gq, anchorWVelocity]
  ring

theorem hasDerivAt_D_qq (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivAt (fun r => D_q fig C (y.1, r)) (D_qq fig C y) y.2 := by
  have hj := j_mem_anchor fig hy
  have hq := q_mem_quadrant hy
  have hd := hasDerivAt_j_arg_q fig y.1 hq
  have hw := (at_j fig hy (hasDerivWithinAt_anchorW_time fig hC hj)).comp y.2 hd
  have hv := (at_j fig hy (hasDerivWithinAt_anchorWVelocity_time fig hC hj)).comp y.2 hd
  refine (((hasDerivAt_rho_q fig hq).neg.mul hw).sub
    (((hasDerivAt_rho_ratio fig hq).mul hv).mul (hasDerivAt_j_q fig hq))).congr_deriv ?_
  simp only [D_qq, Pi.neg_apply, Pi.mul_apply, Function.comp_apply, anchorWVelocity]
  ring

theorem hasDerivWithinAt_D_Cg (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun s => D_C fig C (s, y.2)) (D_Cg fig C y) gInterval y.1 := by
  obtain ⟨hg, hq⟩ := mem_boxB_iff.mp hy
  have hz := hasDerivWithinAt_dotZ_time fig hC (g_mem_anchor fig hy)
  have hw := at_j fig hy (hasDerivWithinAt_dotW_time fig hC (j_mem_anchor fig hy))
  exact (mismatch_g fig hz hw).congr_of_mem
    (fun _ hs => D_C_eq fig hC (mem_boxB_iff.mpr ⟨hs, hq⟩)) hg

theorem hasDerivWithinAt_D_Cq (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun r => D_C fig C (y.1, r)) (D_Cq fig C y) qInterval y.2 := by
  obtain ⟨hg, hq⟩ := mem_boxB_iff.mp hy
  have hw := at_j fig hy (hasDerivWithinAt_dotW_time fig hC (j_mem_anchor fig hy))
  have hd := mismatch_q fig (dotZ fig C y.1) (q_mem_quadrant hy) hw
  exact hd.hasDerivWithinAt.congr_of_mem
    (fun _ hr => D_C_eq fig hC (mem_boxB_iff.mpr ⟨hg, hr⟩)) hq

theorem hasDerivWithinAt_D_g_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => D_g fig c y) (D_Cg fig C y) boxI C :=
  (hasDerivWithinAt_anchorZVelocity_level fig hC (g_mem_anchor fig hy)).add
    ((hasDerivWithinAt_anchorWVelocity_level fig hC (j_mem_anchor fig hy)).const_mul _)

theorem hasDerivWithinAt_D_q_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => D_q fig c y) (D_Cq fig C y) boxI C := by
  have hj := j_mem_anchor fig hy
  have hw := (hasContinuousLevelDeriv_anchorW fig).deriv C hC _ hj
  have hv := hasDerivWithinAt_anchorWVelocity_level fig hC hj
  exact (hw.const_mul (-rho_q fig y.2)).sub
    ((hv.const_mul (rho_ratio fig.wfun y.2)).mul_const (j_q fig y.2))

theorem hasDerivWithinAt_angularGradient_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => (D_g fig c y, D_q fig c y))
      (D_Cg fig C y, D_Cq fig C y) boxI C :=
  (hasDerivWithinAt_D_g_level fig hC hy).prodMk (hasDerivWithinAt_D_q_level fig hC hy)

theorem uniqueDiffOn_gInterval : UniqueDiffOn ℝ gInterval := uniqueDiffOn_Icc (by linarith)

theorem uniqueDiffOn_qInterval : UniqueDiffOn ℝ qInterval := uniqueDiffOn_Icc (by linarith)

theorem derivWithin_D_g (hC : C ∈ boxI) (hy : y ∈ boxB) :
    derivWithin (fun s => D fig C (s, y.2)) gInterval y.1 = D_g fig C y :=
  (hasDerivWithinAt_D_g fig hC hy).derivWithin (uniqueDiffOn_gInterval _ (mem_boxB_iff.mp hy).1)

theorem angular_hessian_within (hC : C ∈ boxI) (hy : y ∈ boxB) :
    let fg := fun s r => derivWithin (fun a => D fig C (a, r)) gInterval s
    let fq := fun s r => derivWithin (fun b => D fig C (s, b)) qInterval r
    derivWithin (fun s => fg s y.2) gInterval y.1 = D_gg fig C y ∧
    derivWithin (fg y.1) qInterval y.2 = D_gq fig C y ∧
    derivWithin (fun s => fq s y.2) gInterval y.1 = D_gq fig C y ∧
    derivWithin (fq y.1) qInterval y.2 = D_qq fig C y := by
  obtain ⟨hg, hq⟩ := mem_boxB_iff.mp hy
  have ug := uniqueDiffOn_gInterval _ hg
  have uq := uniqueDiffOn_qInterval _ hq
  have dg := fun {p : ℝ × ℝ} (hp : p ∈ boxB) => derivWithin_D_g fig hC hp
  have dq := fun {p : ℝ × ℝ} (hp : p ∈ boxB) =>
    (hasDerivAt_D_q fig hC hp).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_qInterval _ (mem_boxB_iff.mp hp).2)
  exact ⟨((hasDerivWithinAt_D_gg fig hC hy).congr_of_mem
      (fun _ hs => dg (mem_boxB_iff.mpr ⟨hs, hq⟩)) hg).derivWithin ug,
    ((hasDerivAt_D_gq fig hC hy).hasDerivWithinAt.congr_of_mem
      (fun _ hr => dg (mem_boxB_iff.mpr ⟨hg, hr⟩)) hq).derivWithin uq,
    ((hasDerivAt_D_qg fig hC hy).hasDerivWithinAt.congr_of_mem
      (fun _ hs => dq (mem_boxB_iff.mpr ⟨hs, hq⟩)) hg).derivWithin ug,
    ((hasDerivAt_D_qq fig hC hy).hasDerivWithinAt.congr_of_mem
      (fun _ hr => dq (mem_boxB_iff.mpr ⟨hg, hr⟩)) hq).derivWithin uq⟩

theorem hasDerivAt_D_g (hC : C ∈ boxI) (hy : y ∈ interior boxB) :
    HasDerivAt (fun s => D fig C (s, y.2)) (D_g fig C y) y.1 :=
  (hasDerivWithinAt_D_g fig hC (interior_subset hy)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp (mem_interior_boxB_iff.mp hy).1)

theorem angular_hessian (hC : C ∈ boxI) (hy : y ∈ interior boxB) :
    let fg := fun s r => deriv (fun a => D fig C (a, r)) s
    let fq := fun s r => deriv (fun b => D fig C (s, b)) r
    deriv (fun s => fg s y.2) y.1 = D_gg fig C y ∧
    deriv (fg y.1) y.2 = D_gq fig C y ∧
    deriv (fun s => fq s y.2) y.1 = D_gq fig C y ∧
    deriv (fq y.1) y.2 = D_qq fig C y := by
  have h := interior_subset hy
  obtain ⟨hg, hq⟩ := mem_interior_boxB_iff.mp hy
  have ag : ∀ᶠ s in 𝓝 y.1, (s, y.2) ∈ interior boxB := by
    filter_upwards [isOpen_interior.mem_nhds hg] with s hs using mem_interior_boxB_iff.mpr ⟨hs, hq⟩
  have aq : ∀ᶠ r in 𝓝 y.2, (y.1, r) ∈ interior boxB := by
    filter_upwards [isOpen_interior.mem_nhds hq] with r hr using mem_interior_boxB_iff.mpr ⟨hg, hr⟩
  have gg := (hasDerivWithinAt_D_gg fig hC h).hasDerivAt (mem_interior_iff_mem_nhds.mp hg)
  have dg := fun {p : ℝ × ℝ} (hp : p ∈ interior boxB) => (hasDerivAt_D_g fig hC hp).deriv
  have dq := fun {p : ℝ × ℝ} (hp : p ∈ interior boxB) =>
    (hasDerivAt_D_q fig hC (interior_subset hp)).deriv
  exact ⟨(gg.congr_of_eventuallyEq (ag.mono fun _ hs => dg hs)).deriv,
    ((hasDerivAt_D_gq fig hC h).congr_of_eventuallyEq (aq.mono fun _ hr => dg hr)).deriv,
    ((hasDerivAt_D_qg fig hC h).congr_of_eventuallyEq (ag.mono fun _ hs => dq hs)).deriv,
    ((hasDerivAt_D_qq fig hC h).congr_of_eventuallyEq (aq.mono fun _ hr => dq hr)).deriv⟩

theorem mixed_partials (hC : C ∈ interior boxI) (hy : y ∈ interior boxB) :
    deriv (fun s => D_C fig C (s, y.2)) y.1 = D_Cg fig C y ∧
    deriv (fun r => D_C fig C (y.1, r)) y.2 = D_Cq fig C y ∧
    deriv (fun c => deriv (fun s => D fig c (s, y.2)) y.1) C = D_Cg fig C y ∧
    deriv (fun c => deriv (fun r => D fig c (y.1, r)) y.2) C = D_Cq fig C y := by
  have hc := interior_subset hC
  have h := interior_subset hy
  obtain ⟨hg, hq⟩ := mem_interior_boxB_iff.mp hy
  have hi := mem_interior_iff_mem_nhds.mp hC
  have dg := (hasDerivWithinAt_D_g_level fig hc h).hasDerivAt hi
  have dq := (hasDerivWithinAt_D_q_level fig hc h).hasDerivAt hi
  refine ⟨((hasDerivWithinAt_D_Cg fig hc h).hasDerivAt (mem_interior_iff_mem_nhds.mp hg)).deriv,
    ((hasDerivWithinAt_D_Cq fig hc h).hasDerivAt (mem_interior_iff_mem_nhds.mp hq)).deriv,
    (dg.congr_of_eventuallyEq ?_).deriv, (dq.congr_of_eventuallyEq ?_).deriv⟩
  · filter_upwards [hi] with c h' using (hasDerivAt_D_g fig h' hy).deriv
  · filter_upwards [hi] with c h' using (hasDerivAt_D_q fig h' h).deriv

theorem angularGradient_eq_zero_of_root
    (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C y.1 y.2) :
    D_g fig C y = 0 ∧ D_q fig C y = 0 := by
  have hy : y ∈ boxB := hr.2.1
  obtain ⟨hg, hq⟩ := hr.2.2.2.2
  exact ⟨(uniqueDiffOn_gInterval _ (mem_boxB_iff.mp hy).1).eq_deriv _
    (hasDerivWithinAt_D_g fig hr.1 hy) hg.hasDerivWithinAt,
    (hasDerivAt_D_q fig hr.1 hy).unique hq⟩

theorem angularGradient_star :
    D_g fig fig.C_star (starAngles fig) = 0 ∧ D_q fig fig.C_star (starAngles fig) = 0 :=
  angularGradient_eq_zero_of_root fig fig.hrootA

end

end DelaunayChains.LimitFigure
