import DelaunayDirect.EndRegions.RawReward
import DelaunayDirect.EndRegions.StripHessian

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z s x : ℝ}

structure InFrozenCore (φ z s : ℝ) : Prop where
  hs : s ∈ Ioc 0 bCap
  hj : j z s ∈ Ioo 0 bCap
  hr : r φ z s ∈ Ioo (T M) P.R_zero

def wφ (φ z s : ℝ) := sin (j z s) * Gslope P (r φ z s) / sin s

def wz (φ z s : ℝ) := m P (r φ z s) (j z s)

def wφφ (φ z s : ℝ) :=
  sin (j z s) * coreG'' M.C_circ P.V_ext (r φ z s) / sin s

def wφz (φ z s : ℝ) :=
  let a := j z s
  let x := r φ z s
  (cos a * Gslope P x + sin a * coreG'' M.C_circ P.V_ext x) / (1 + cos a)

def wzz (φ z s : ℝ) :=
  let a := j z s
  let x := r φ z s
  sin s * (-sin a * G P x + 2 * cos a * Gslope P x +
    sin a * coreG'' M.C_circ P.V_ext x + m P x a * sin a) / (1 + cos a) ^ 2

lemma Gslope_regular (hx : x ∈ Icc (T M) P.R_zero) :
    Gslope P x = coreG' M.C_circ P.V_ext x := by
  rw [Gslope_middle P ⟨hx.1, hx.2.trans (R_lt_F P).le⟩, G', B', ite_eq_left hx.2]
  rfl

lemma Gslope_hasDerivAt_regular (hx : x ∈ Ioo (T M) P.R_zero) :
    HasDerivAt (Gslope P) (coreG'' M.C_circ P.V_ext x) x := by
  have hd := differentiableAt_of_deriv_ne_zero
    (P.hV_ext_convex x (mem_ext P (Ioo_subset_Icc_self hx))).ne'
  apply (coreG'_hasDerivAt M.C_circ hd).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using Gslope_regular P hy

namespace InFrozenCore
variable {P} {f l : ℝ → ℝ} {q df dl : ℝ}

lemma j_along (h : InFrozenCore P φ (l q) s) (hl : HasDerivAt l dl q) :
    HasDerivAt (fun y => j (l y) s) (sin s / (1 + cos (j (l q) s)) * dl) q := by
  have hi : s + l q * sin s ∈ Icc 0 (bCap + sin bCap) := by
    constructor
    · exact e_strictMono.le_iff_le.mp (e_zero.le.trans h.hj.1.le)
    exact e_strictMono.le_iff_le.mp (h.hj.2.le.trans_eq (e_of_add_sin bCap).symm)
  have hd := (hl.mul_const (sin s)).const_add s
  refine ((e_hasDerivAt hi).comp_of_eq q hd rfl).congr_deriv ?_
  unfold j
  ring

lemma eventually (h : InFrozenCore P (f q) (l q) s)
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) :
    ∀ᶠ y in 𝓝 q, InFrozenCore P (f y) (l y) s := by
  have dj := h.j_along hl
  have dr := (hf.sub_const s).fun_add dj
  filter_upwards [dj.continuousAt (Ioo_mem_nhds h.hj.1 h.hj.2),
    dr.continuousAt (Ioo_mem_nhds h.hr.1 h.hr.2)] with y hj hr using ⟨h.hs, hj, hr⟩

lemma G_deriv (h : InFrozenCore P φ z s) :
    HasDerivAt (G P) (Gslope P (r φ z s)) (r φ z s) :=
  G_hasDerivAt_of_ne P h.hr.1.ne' (h.hr.2.trans (R_lt_F P)).ne

theorem w_along (h : InFrozenCore P (f q) (l q) s)
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) :
    HasDerivAt (fun y => w P (f y) (l y) s)
      (wφ P (f q) (l q) s * df + wz P (f q) (l q) s * dl) q := by
  have dj := h.j_along hl
  have dg := h.G_deriv.comp q ((hf.sub_const s).fun_add dj)
  have hs := sin_pos_on_cap h.hs
  have hc := cos_pos_on_cap (Ioo_subset_Icc_self h.hj)
  refine ((dj.sin.div_const (sin s)).fun_mul dg).congr_deriv ?_
  simp only [Function.comp_apply, wφ, wz, m, massWith, r]
  field_simp
  ring

theorem wφ_along (h : InFrozenCore P (f q) (l q) s)
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) :
    HasDerivAt (fun y => wφ P (f y) (l y) s)
      (wφφ P (f q) (l q) s * df + wφz P (f q) (l q) s * dl) q := by
  have dj := h.j_along hl
  have dg := (Gslope_hasDerivAt_regular P h.hr).comp q ((hf.sub_const s).fun_add dj)
  have hs := sin_pos_on_cap h.hs
  have hc := cos_pos_on_cap (Ioo_subset_Icc_self h.hj)
  refine ((dj.sin.fun_mul dg).div_const (sin s)).congr_deriv ?_
  simp only [Function.comp_apply, wφφ, wφz, r]
  field_simp
  ring

theorem wz_along (h : InFrozenCore P (f q) (l q) s)
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) :
    HasDerivAt (fun y => wz P (f y) (l y) s)
      (wφz P (f q) (l q) s * df + wzz P (f q) (l q) s * dl) q := by
  have dj := h.j_along hl
  have dr := (hf.sub_const s).fun_add dj
  have dg := h.G_deriv.comp q dr
  have dg' := (Gslope_hasDerivAt_regular P h.hr).comp q dr
  have hc := cos_pos_on_cap (Ioo_subset_Icc_self h.hj)
  have dn := (dj.cos.fun_mul dg).fun_add (dj.sin.fun_mul dg')
  refine (dn.fun_div (dj.cos.const_add 1) (by positivity)).congr_deriv ?_
  simp only [Function.comp_apply, wφz, wzz, m, massWith, r]
  field_simp
  ring

theorem partials (h : InFrozenCore P φ z s) :
    HasDerivAt (fun x => w P x z s) (wφ P φ z s) φ ∧
    HasDerivAt (fun y => w P φ y s) (m P (r φ z s) (j z s)) z := by
  constructor
  · simpa only [mul_one, mul_zero, add_zero] using
      h.w_along (hasDerivAt_id' φ) (hasDerivAt_const φ z)
  simpa only [mul_one, mul_zero, zero_add, wz] using
    h.w_along (hasDerivAt_const z φ) (hasDerivAt_id' z)

theorem hessian (h : InFrozenCore P φ z s) :
    HasDerivAt (deriv (fun x => w P x z s)) (wφφ P φ z s) φ ∧
    HasDerivAt (fun y => deriv (fun x => w P x y s) φ) (wφz P φ z s) z ∧
    HasDerivAt (fun x => deriv (fun y => w P x y s) z) (wφz P φ z s) φ ∧
    HasDerivAt (deriv (fun y => w P φ y s)) (wzz P φ z s) z := by
  have dx := hasDerivAt_id' φ
  have dy := hasDerivAt_id' z
  have cx := hasDerivAt_const z φ
  have cy := hasDerivAt_const φ z
  have hxx := h.wφ_along dx cy
  have hxy := h.wφ_along cx dy
  have hyx := h.wz_along dx cy
  have hyy := h.wz_along cx dy
  simp only [mul_one, mul_zero, add_zero, zero_add] at hxx hxy hyx hyy
  refine ⟨hxx.congr_of_eventuallyEq ?_, hxy.congr_of_eventuallyEq ?_,
    hyx.congr_of_eventuallyEq ?_, hyy.congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.eventually dx cy] with x hx using hx.partials.1.deriv
  · filter_upwards [h.eventually cx dy] with y hy using hy.partials.1.deriv
  · filter_upwards [h.eventually dx cy] with x hx using hx.partials.2.deriv
  · filter_upwards [h.eventually cx dy] with y hy using hy.partials.2.deriv

end InFrozenCore
end DelaunayDirect.EndRegions
