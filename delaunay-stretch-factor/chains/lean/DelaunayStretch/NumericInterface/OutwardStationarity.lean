module

public import DelaunayStretch.NumericInterface.OutwardContact
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

def switchLevel (t : ℝ) : ℝ := arcsin t + t

def switchT (s : ℝ) : ℝ :=
  Function.invFunOn switchLevel (Icc 0 1) (arcsin s - s)

def switchRatio (s : ℝ) : ℝ := switchT s / s

theorem strictMono_switchLevel : StrictMono switchLevel :=
  fun _ _ h => add_lt_add_of_le_of_lt (arcsin_le_arcsin h.le) h

theorem continuous_switchLevel : Continuous switchLevel := continuous_arcsin.add continuous_id

variable {s t : ℝ}

theorem switchLevel_switchT (hs : s ∈ Icc (0 : ℝ) 1) :
    switchLevel (switchT s) = arcsin s - s := by
  apply Function.invFunOn_eq
  change arcsin s - s ∈ switchLevel '' Icc 0 1
  rw [continuous_switchLevel.continuousOn.image_Icc_of_monotoneOn zero_le_one
    (strictMono_switchLevel.monotone.monotoneOn _)]
  have h := sin_le (arcsin_nonneg.mpr hs.1)
  rw [sin_arcsin (neg_one_lt_zero.le.trans hs.1) hs.2] at h
  simp only [mem_Icc, switchLevel, arcsin_zero, zero_add]
  exact ⟨sub_nonneg.mpr h, (sub_le_self _ hs.1).trans
    ((arcsin_le_arcsin hs.2).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem J_switchT (hs : s ∈ Icc (0 : ℝ) 1) : J s (switchT s) = 0 := by
  have h := switchLevel_switchT hs
  unfold switchLevel at h
  unfold J
  linarith only [h]

theorem switchT_eq_of_J_zero (hs : s ∈ Icc (0 : ℝ) 1) (hJ : J s t = 0) : switchT s = t := by
  apply strictMono_switchLevel.injective
  rw [switchLevel_switchT hs, switchLevel]
  linarith only [arcsin_sub_of_J_zero hJ]

variable (hs : s ∈ Ioo (0 : ℝ) 1)
include hs

theorem switchT_controls : 0 < switchT s ∧ switchT s < s ∧ s < 1 := by
  have h := sin_lt (arcsin_pos.mpr hs.1)
  rw [sin_arcsin (neg_one_lt_zero.trans hs.1).le hs.2.le] at h
  rw [← strictMono_switchLevel.lt_iff_lt (a := 0),
    ← strictMono_switchLevel.lt_iff_lt (a := switchT s), switchLevel_switchT (Ioo_subset_Icc_self hs)]
  simp only [switchLevel, arcsin_zero, zero_add]
  exact ⟨sub_pos.mpr h, (sub_lt_self _ hs.1).trans (lt_add_of_pos_right _ hs.1), hs.2⟩

theorem switchT_mem : switchT s ∈ Ioo (0 : ℝ) 1 :=
  ⟨(switchT_controls hs).1, (switchT_controls hs).2.1.trans hs.2⟩

theorem switchRatio_mem : switchRatio s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (switchT_controls hs).1 hs.1, (div_lt_one hs.1).mpr (switchT_controls hs).2.1⟩

theorem opening_switchRatio : opening (switchRatio s) = s + switchT s :=
  opening_of_J_zero (switchT_controls hs) (J_switchT (Ioo_subset_Icc_self hs))

theorem hasDerivAt_switchT :
    HasDerivAt switchT ((1 / d s - 1) / (1 / d (switchT s) + 1)) s := by
  have ht := switchT_mem hs
  have hd : HasDerivAt switchLevel (1 / d (switchT s) + 1) (switchT s) :=
    (hasDerivAt_arcsin (neg_one_lt_zero.trans ht.1).ne' ht.2.ne).add (hasDerivAt_id' _)
  have hi := hasDerivAt_invFunOn_Icc continuous_switchLevel.continuousOn
    (strictMono_switchLevel.strictMonoOn _) ht hd
    (add_pos (one_div_pos.mpr (d_pos ht)) zero_lt_one).ne'
  rw [switchLevel_switchT (Ioo_subset_Icc_self hs)] at hi
  have ha : HasDerivAt arcsin (1 / d s) s :=
    hasDerivAt_arcsin (neg_one_lt_zero.trans hs.1).ne' hs.2.ne
  exact (hi.comp_of_eq s (ha.fun_sub (hasDerivAt_id' s)) rfl).congr_deriv (by rw [inv_mul_eq_div])

theorem deriv_switchT_pos : 0 < deriv switchT s := by
  rw [(hasDerivAt_switchT hs).deriv]
  exact div_pos (sub_pos.mpr ((one_lt_div (d_pos hs)).mpr (d_mem_Ico (Ioo_subset_Ioc_self hs)).2))
    (add_pos (one_div_pos.mpr (d_pos (switchT_mem hs))) zero_lt_one)

theorem hasDerivAt_switchRatio :
    HasDerivAt switchRatio ((deriv switchT s * s - switchT s) / s ^ 2) s := by
  have hd := (hasDerivAt_switchT hs).differentiableAt.hasDerivAt
  exact (hd.fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv (by rw [mul_one])

theorem deriv_opening_mul_deriv_switchRatio :
    deriv opening (switchRatio s) * deriv switchRatio s = 1 + deriv switchT s := by
  have hw := (hasDerivAt_opening (switchRatio_mem hs)).differentiableAt.hasDerivAt
  have hy := (hasDerivAt_switchRatio hs).differentiableAt.hasDerivAt
  have ht := (hasDerivAt_switchT hs).differentiableAt.hasDerivAt
  exact (hw.comp s hy).unique (((hasDerivAt_id' s).fun_add ht).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun _ hx => opening_switchRatio hx))

theorem deriv_switchRatio_pos : 0 < deriv switchRatio s := by
  have h := add_pos zero_lt_one (deriv_switchT_pos hs)
  rw [← deriv_opening_mul_deriv_switchRatio hs] at h
  exact pos_of_mul_pos_right h (deriv_opening_pos (switchRatio_mem hs)).le

def switchCoords (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, switchRatio x.2.1, -q x.2.2 x.2.1 (switchT x.2.1))

def switchJacobian (s : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  let sp := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let ds := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp sp
  let dp := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp sp
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((deriv switchRatio s • ds).prod (dp + (1 + deriv switchT s) • ds))

omit hs in
theorem switchJacobian_apply (s : ℝ) (v : ℝ × ℝ × ℝ) :
    switchJacobian s v =
      (v.1, deriv switchRatio s * v.2.1, v.2.2 + (1 + deriv switchT s) * v.2.1) := rfl

theorem hasFDerivAt_switchCoords (l p : ℝ) :
    HasFDerivAt switchCoords (switchJacobian s) (l, s, p) := by
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := (l, s, p))
  have hsp := hasFDerivAt_snd (𝕜 := ℝ) (p := (l, s, p))
  have ht := (hasDerivAt_switchT hs).differentiableAt.hasDerivAt.comp_hasFDerivAt (l, s, p) hsp.fst
  have hy := (hasDerivAt_switchRatio hs).differentiableAt.hasDerivAt.comp_hasFDerivAt
    (l, s, p) hsp.fst
  refine (hl.prodMk (hy.prodMk ((hsp.snd.neg.sub hsp.fst).sub ht).neg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [switchJacobian_apply]
  ring

theorem switchJacobian_bijective : Function.Bijective (switchJacobian s) := by
  have hn := (deriv_switchRatio_pos hs).ne'
  refine Function.bijective_iff_has_inverse.mpr ⟨fun v =>
    (v.1, v.2.1 / deriv switchRatio s,
      v.2.2 - (1 + deriv switchT s) * (v.2.1 / deriv switchRatio s)), ?_, ?_⟩
  · intro v
    simp [switchJacobian_apply, hn]
  · intro v
    simp [switchJacobian_apply, mul_div_cancel₀ _ hn]

end Calibration

namespace ODERootData

variable (R : ODERootData)

theorem switchT_s : switchT R.s = R.t :=
  switchT_eq_of_J_zero (Ioo_subset_Icc_self R.s_mem) R.J_zero

theorem switchRatio_s : switchRatio R.s = R.y_star := by
  rw [switchRatio, R.switchT_s, y_star]

theorem switchCoords_contact :
    switchCoords (R.l_star, R.s, R.p) = (R.l_star, R.y_star, R.z_star) := by
  simp only [switchCoords, R.switchRatio_s, R.switchT_s, z_star, q]

def affineAngle (l y : ℝ) : ℝ := R.z_star + 14 * (l - R.l_star) + 27 * (y - R.y_star)

def affineH (l y : ℝ) : ℝ := R.H l y (R.affineAngle l y)

theorem affineAngle_contact : R.affineAngle R.l_star R.y_star = R.z_star := by
  simp [affineAngle]

theorem hasDerivAt_affineAngle {L Y : ℝ → ℝ} {l' y' u : ℝ}
    (hL : HasDerivAt L l' u) (hY : HasDerivAt Y y' u) :
    HasDerivAt (fun v => R.affineAngle (L v) (Y v)) (14 * l' + 27 * y') u :=
  (((hL.sub_const R.l_star).const_mul 14).const_add R.z_star).add
    ((hY.sub_const R.y_star).const_mul 27)

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R)
include C

theorem differentiableAt_H_contact :
    DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => R.H x.1 x.2.1 x.2.2)
      (R.l_star, R.y_star, R.z_star) := by
  let x := (R.l_star, R.y_star, R.z_star)
  have hl := differentiableAt_fst (𝕜 := ℝ) (p := x)
  have hyz := differentiableAt_snd (𝕜 := ℝ) (p := x)
  have hg := C.hasDerivAt_g_l_star.differentiableAt.comp x hl
  have hw := (hasDerivAt_opening R.y_star_mem).differentiableAt.comp x hyz.fst
  have ha := (C.hasDerivAt_A R.z_star_mem).differentiableAt.comp x hyz.snd
  exact ((hg.const_sub 1).sub (((hl.const_sub 1).const_mul R.U_star).mul
    (hw.sub hyz.snd).sin)).add (hyz.fst.mul ha)

omit C in
private theorem hasDerivAt_line_zero (a b : ℝ) : HasDerivAt (fun u : ℝ => a + u * b) b 0 :=
  (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).congr_deriv (one_mul b)

theorem hasFDerivAt_H_contact :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ => R.H x.1 x.2.1 x.2.2)
      (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (R.l_star, R.y_star, R.z_star) := by
  have dh := C.differentiableAt_H_contact.hasFDerivAt
  refine dh.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := (switchJacobian_bijective R.s_mem).2 w
  have hl := hasDerivAt_line_zero R.l_star v.1
  have hs := hasDerivAt_line_zero R.s v.2.1
  have hp := hasDerivAt_line_zero R.p v.2.2
  have ht := (hasDerivAt_switchT R.s_mem).comp_of_eq 0 hs (by simp)
  have hΦ := (hasFDerivAt_switchCoords R.s_mem R.l_star R.p).comp_hasDerivAt_of_eq 0
    (hl.prodMk (hs.prodMk hp)) (by simp)
  have h := dh.comp_hasDerivAt_of_eq 0 hΦ (by simp [R.switchCoords_contact])
  have hJ : ∀ᶠ u in 𝓝 (0 : ℝ), J (R.s + u * v.2.1) (switchT (R.s + u * v.2.1)) = 0 := by
    have hm : R.s + 0 * v.2.1 ∈ Ioo (0 : ℝ) 1 := by simpa using R.s_mem
    exact (hs.continuousAt.eventually_mem (Icc_mem_nhds hm.1 hm.2)).mono fun _ hx => J_switchT hx
  have h0 := C.hasDerivAt_H_of_J_zero hl hp hs ht (by simp) (by simp) (by simp)
    (by simp [R.switchT_s]) hJ
  exact h.unique h0

theorem hasDerivAt_H_contact {L Y Z : ℝ → ℝ} {l' y' z' u : ℝ}
    (hL : HasDerivAt L l' u) (hY : HasDerivAt Y y' u) (hZ : HasDerivAt Z z' u)
    (hl : L u = R.l_star) (hy : Y u = R.y_star) (hz : Z u = R.z_star) :
    HasDerivAt (fun v => R.H (L v) (Y v) (Z v)) 0 u :=
  C.hasFDerivAt_H_contact.comp_hasDerivAt_of_eq u (hL.prodMk (hY.prodMk hZ))
    (Prod.ext hl.symm (Prod.ext hy.symm hz.symm))

theorem affineH_contact_zero : R.affineH R.l_star R.y_star = 0 := by
  rw [ODERootData.affineH, R.affineAngle_contact, C.H_contact_zero]

theorem hasDerivAt_affineH_contact {L Y : ℝ → ℝ} {l' y' u : ℝ}
    (hL : HasDerivAt L l' u) (hY : HasDerivAt Y y' u)
    (hl : L u = R.l_star) (hy : Y u = R.y_star) :
    HasDerivAt (fun v => R.affineH (L v) (Y v)) 0 u :=
  C.hasDerivAt_H_contact hL hY (R.hasDerivAt_affineAngle hL hY) hl hy
    (by rw [hl, hy, R.affineAngle_contact])

end UpperNumericCertificate
end DelaunayStretch
