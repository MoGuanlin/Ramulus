module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingCube
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set MeasureTheory Filter
open scoped Topology

variable {b : ℕ} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p c : StripPoint}

theorem ae_cube_off_trace (b : ℕ) (c : StripPoint) :
    ∀ᵐ a ∂volume.restrict (cubeOffsets b), (c + a).1 ≠ 1 := by
  have h : ∀ᵐ a : StripPoint, a.1 ≠ 1 - c.1 := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne _)
  exact ae_restrict_of_ae (h.mono fun _ ha he => ha (eq_sub_of_add_eq' he))

theorem ae_cube_foldedValue (hq : CoreValueSpec b V Q) (hc : c ∈ cubeDomain b) :
    ∀ᵐ a ∂volume.restrict (cubeOffsets b), ContDiffAt ℝ 2 (foldedValue b Q) (c + a) ∧
      valueSlopes (foldedValue b Q) (c + a) = foldedData b Q (c + a) := by
  filter_upwards [ae_restrict_mem (isCompact_cubeOffsets b).measurableSet,
    ae_cube_off_trace b c] with a ha hw
  exact foldedValue_off_trace hq (interior_subset (hc a ha)) hw

theorem integrableOn_cube_foldedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hc : c ∈ cubeDomain b) :
    IntegrableOn (fun a => foldedValue b Q (c + a)) (cubeOffsets b) := by
  apply ContinuousOn.integrableOn_compact (isCompact_cubeOffsets b)
  exact (lipschitzOnWith_foldedValue hq hb hV₀ hV).continuousOn.comp
    (continuous_const.add continuous_id).continuousOn fun a ha => interior_subset (hc a ha)

theorem hasFDerivAt_cubeMean_foldedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hc : c ∈ cubeDomain b) :
    IntegrableOn (fun a => fderiv ℝ (foldedValue b Q) (c + a)) (cubeOffsets b) ∧
    HasFDerivAt (cubeMean b (foldedValue b Q)) (cubeMean b (fderiv ℝ (foldedValue b Q)) c) c := by
  have hi {x} (hx : x ∈ cubeDomain b) := integrableOn_cube_foldedValue hq hb hV₀ hV hx
  have hm : AEStronglyMeasurable (fun a => fderiv ℝ (foldedValue b Q) (c + a))
      (volume.restrict (cubeOffsets b)) :=
    ((measurable_fderiv ℝ _).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hl : ∀ᵐ a ∂volume.restrict (cubeOffsets b), ∀ x ∈ cubeDomain b,
      ‖foldedValue b Q (x + a) - foldedValue b Q (c + a)‖ ≤ 3 * B b * ‖x - c‖ := by
    filter_upwards [ae_restrict_mem (isCompact_cubeOffsets b).measurableSet] with a ha x hx
    simpa only [Real.norm_eq_abs, add_sub_add_right_eq_sub] using abs_foldedValue_sub_le
      hq hb hV₀ hV (interior_subset (hx a ha)) (interior_subset (hc a ha))
  have hd : ∀ᵐ a ∂volume.restrict (cubeOffsets b), HasFDerivAt (fun x => foldedValue b Q (x + a))
      (fderiv ℝ (foldedValue b Q) (c + a)) c := by
    filter_upwards [ae_cube_foldedValue hq hc] with a ha
    exact (ha.1.differentiableAt (by norm_num)).hasFDerivAt.comp c
      ((hasFDerivAt_id (𝕜 := ℝ) c).add_const a)
  obtain ⟨hint, hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun x a => foldedValue b Q (x + a)) (bound := fun _ => 3 * B b)
    ((isOpen_cubeDomain b).mem_nhds hc) (fun _ hx => (hi hx).aestronglyMeasurable)
    (hi hc) hm hl (integrableOn_const (isCompact_cubeOffsets b).measure_lt_top.ne) hd
  refine ⟨hint, ?_⟩
  unfold cubeMean
  simp only [setAverage_eq]
  exact hder.fun_const_smul _

theorem contDiffOn_cubeMean_foldedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) :
    ContDiffOn ℝ 1 (cubeMean b (foldedValue b Q)) (cubeDomain b) := by
  have hd {x} (hx : x ∈ cubeDomain b) := hasFDerivAt_cubeMean_foldedValue hq hb hV₀ hV hx
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_cubeDomain b), contDiffOn_zero]
  refine ⟨fun x hx => (hd hx).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContinuousOn.congr (f := cubeMean b (fderiv ℝ (foldedValue b Q))) ?_
    (fun _ hx => (hd hx).2.fderiv)
  intro x hx
  have h := (isOpen_cubeDomain b).mem_nhds hx
  have hcont : ContinuousAt (fun y => ∫ a in cubeOffsets b, fderiv ℝ (foldedValue b Q) (y + a)) x := by
    refine continuousAt_of_dominated (bound := fun _ => ((3 * B b).toNNReal : ℝ))
      (eventually_of_mem h fun _ hy => (hd hy).1.aestronglyMeasurable) ?_
      (integrableOn_const (isCompact_cubeOffsets b).measure_lt_top.ne) ?_
    · filter_upwards [h] with y hy
      filter_upwards [ae_restrict_mem (isCompact_cubeOffsets b).measurableSet] with a ha
      exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hy a ha))
        (lipschitzOnWith_foldedValue hq hb hV₀ hV)
    · filter_upwards [ae_cube_foldedValue hq hx] with a ha
      exact (ha.1.continuousAt_fderiv (by norm_num)).comp
        (f := fun y => y + a) (continuousAt_id.add_const a)
  unfold cubeMean
  simp only [setAverage_eq]
  exact (hcont.const_smul (volume.real (cubeOffsets b))⁻¹).continuousWithinAt

theorem contDiffAt_sampledValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    ContDiffAt ℝ 1 (sampledValue b Q) p := by
  have hc := (isOpen_cubeDomain b).mem_nhds (cubeCenter_mem_cubeDomain hb hp)
  have hd : ContDiff ℝ 1 (cubeCenter b) := by unfold cubeCenter; fun_prop
  exact ((contDiffOn_cubeMean_foldedValue hq hb hV₀ hV).contDiffAt hc).comp p hd.contDiffAt

theorem cubeMean_foldedData (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hc : c ∈ cubeDomain b) :
    IntegrableOn (fun a => foldedData b Q (c + a)) (cubeOffsets b) ∧
    cubeMean b (foldedData b Q) c = valueSlopes (cubeMean b (foldedValue b Q)) c := by
  have he : (fun a => foldedData b Q (c + a)) =ᵐ[volume.restrict (cubeOffsets b)]
      fun a => valueSlopes (foldedValue b Q) (c + a) :=
    (ae_cube_foldedValue hq hc).mono fun _ ha => ha.2.symm
  have hv := integrableOn_cube_foldedValue hq hb hV₀ hV hc
  obtain ⟨hi, hd⟩ := hasFDerivAt_cubeMean_foldedValue hq hb hV₀ hV hc
  have hw := hi.apply_continuousLinearMap (1, 0, 0)
  have hk := hi.apply_continuousLinearMap (0, 1, 0)
  have hu := hi.apply_continuousLinearMap (0, 0, 1)
  refine ⟨(hv.prodMk (hw.prodMk (hk.prodMk hu))).congr he.symm, ?_⟩
  rw [cubeMean, average_congr he, valueSlopes, hd.fderiv]
  simp only [valueSlopes, cubeMean, average_eq', ContinuousLinearMap.integral_apply hi.to_average,
    integral_pair hv.to_average (hw.prodMk (hk.prodMk hu)).to_average,
    integral_pair hw.to_average (hk.prodMk hu).to_average, integral_pair hk.to_average hu.to_average]

def contractData (b : ℕ) (D : RowData) : RowData :=
  (D.1, (1 - α b) * D.2.1, (1 - α b) * D.2.2.1, D.2.2.2)

private theorem valueSlopes_comp_cubeCenter {P : StripPoint → ℝ}
    (hd : DifferentiableAt ℝ P (cubeCenter b p)) :
    valueSlopes (P ∘ cubeCenter b) p = contractData b (valueSlopes P (cubeCenter b p)) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hc := ((hi.fst.const_mul (1 - α b)).const_add (α b)).prodMk
    ((hi.snd.fst.const_mul (1 - α b)).prodMk hi.snd.snd)
  change HasFDerivAt (cubeCenter b) _ p at hc
  have he (v : StripPoint) : fderiv ℝ (P ∘ cubeCenter b) p v =
      fderiv ℝ P (cubeCenter b p) ((1 - α b) * v.1, (1 - α b) * v.2.1, v.2.2) := by
    rw [(hd.hasFDerivAt.comp p hc).fderiv]
    rfl
  have hw : ((1 - α b, 0, 0) : StripPoint) = (1 - α b) • ((1, 0, 0) : StripPoint) := by simp
  have hk : ((0, 1 - α b, 0) : StripPoint) = (1 - α b) • ((0, 1, 0) : StripPoint) := by simp
  simp only [valueSlopes, he, contractData, Function.comp_apply, mul_zero, mul_one, hw, hk,
    map_smul, smul_eq_mul]

theorem valueSlopes_sampledValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    valueSlopes (sampledValue b Q) p =
      contractData b (cubeMean b (foldedData b Q) (cubeCenter b p)) := by
  have hc := cubeCenter_mem_cubeDomain hb hp
  rw [(cubeMean_foldedData hq hb hV₀ hV hc).2]
  exact valueSlopes_comp_cubeCenter
    (hasFDerivAt_cubeMean_foldedValue hq hb hV₀ hV hc).2.differentiableAt

theorem norm_cubeMean_foldedData_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hc : c ∈ cubeDomain b) :
    ‖cubeMean b (foldedData b Q) c‖ ≤ B b :=
  norm_cubeMean_le fun a ha =>
    ((foldedData_bounds hq hb hV₀ hV (interior_subset (hc a ha))).norm_lt_B hb).le

theorem norm_contractData_le (b : ℕ) (D : RowData) : ‖contractData b D‖ ≤ ‖D‖ := by
  have h (x : ℝ) : ‖(1 - α b) * x‖ ≤ ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (α_le_one b))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (α_pos b).le)
  simp only [contractData, Prod.norm_def]
  exact max_le_max le_rfl (max_le_max (h _) (max_le_max (h _) le_rfl))

theorem norm_valueSlopes_sampledValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    ‖valueSlopes (sampledValue b Q) p‖ ≤ B b := by
  rw [valueSlopes_sampledValue hq hb hV₀ hV hp]
  exact (norm_contractData_le _ _).trans
    (norm_cubeMean_foldedData_le hq hb hV₀ hV (cubeCenter_mem_cubeDomain hb hp))

theorem fderiv_sampledValue_w_nonpos (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    fderiv ℝ (sampledValue b Q) p (1, 0, 0) ≤ 0 := by
  have hc := cubeCenter_mem_cubeDomain hb hp
  have hi := (cubeMean_foldedData hq hb hV₀ hV hc).1
  change (valueSlopes (sampledValue b Q) p).2.1 ≤ 0
  rw [valueSlopes_sampledValue hq hb hV₀ hV hp, contractData]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (α_le_one b))
  rw [cubeMean, setAverage_eq]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (volume_real_cubeOffsets_pos b)).le
  rw [snd_integral hi, fst_integral hi.snd]
  exact setIntegral_nonpos (isCompact_cubeOffsets b).measurableSet fun a ha =>
    (foldedData_bounds hq hb hV₀ hV (interior_subset (hc a ha))).w_nonpos

variable {v : StripPoint} {h : ℝ}

theorem exists_sampledValue_slope (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hh : 0 < h)
    (hp : p ∈ programBox b) (hp' : p + h • v ∈ programBox b) :
    ∃ t ∈ Ioo 0 h, p + t • v ∈ programBox b ∧
      (sampledValue b Q (p + h • v) - sampledValue b Q p) / h =
        fderiv ℝ (sampledValue b Q) (p + t • v) v := by
  have hs : Convex ℝ (programBox b) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hm {t} (ht : t ∈ Icc 0 h) : p + t • v ∈ programBox b := by
    simpa only [smul_smul, div_mul_cancel₀ _ hh.ne'] using hs.add_smul_mem hp hp'
      (show t / h ∈ Icc 0 1 from ⟨div_nonneg ht.1 hh.le, (div_le_one hh).mpr ht.2⟩)
  have hd {t} (ht : t ∈ Icc 0 h) : HasDerivAt (fun r : ℝ => sampledValue b Q (p + r • v))
      (fderiv ℝ (sampledValue b Q) (p + t • v) v) t := by
    have hv : HasDerivAt (fun r : ℝ => p + r • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
    exact (contDiffAt_sampledValue hq hb hV₀ hV (hm ht)).differentiableAt_one.hasFDerivAt
      |>.comp_hasDerivAt (f := fun r : ℝ => p + r • v) t hv
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => sampledValue b Q (p + r • v))
    (fun r => fderiv ℝ (sampledValue b Q) (p + r • v) v) hh
    (fun _ hr => (hd hr).continuousAt.continuousWithinAt) (fun _ hr => hd (Ioo_subset_Icc_self hr))
  exact ⟨t, ht, hm (Ioo_subset_Icc_self ht), by simpa only [zero_smul, add_zero, sub_zero] using he.symm⟩

theorem sampledValue_edge_bounds (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hh : 0 < h)
    (hp : p ∈ programBox b) (hp' : p + h • v ∈ programBox b)
    (hv : v = (1, 0, 0) ∨ v = (0, 1, 0) ∨ v = (0, 0, 1)) :
    let m := (sampledValue b Q (p + h • v) - sampledValue b Q p) / h
    |m| ≤ B b ∧ (v = (1, 0, 0) → m ≤ 0) := by
  obtain ⟨t, _, ht, he⟩ := exists_sampledValue_slope hq hb hV₀ hV hh hp hp'
  dsimp only
  rw [he]
  constructor
  · have hD := norm_valueSlopes_sampledValue_le hq hb hV₀ hV ht
    simp only [valueSlopes, norm_prod_le_iff, Real.norm_eq_abs] at hD
    rcases hv with rfl | rfl | rfl
    · exact hD.2.1
    · exact hD.2.2.1
    · exact hD.2.2.2
  · rintro rfl
    exact fderiv_sampledValue_w_nonpos hq hb hV₀ hV ht

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
