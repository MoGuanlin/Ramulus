module

public import DelaunayDirect.WeakPrice.Repair.ExtendedCoefficients
public import DelaunayDirect.WeakPrice.Repair.GradientBound
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory
open scoped Topology

variable {f : Reading} {p W k U τ : ℝ} {Y : Jet} {y : Triple}

theorem measurePreserving_rightAnglePoint : MeasurePreserving rightAnglePoint volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left (2 : ℝ)).prod
    ((volume.measurePreserving_neg (G := ℝ)).prod (MeasurePreserving.id (volume : Measure ℝ)))

theorem Level.measurePreserving_rightAnglePoint_box (l : Level) :
    MeasurePreserving rightAnglePoint (volume.restrict (rightAnglePoint ⁻¹' l.box))
      (volume.restrict l.box) :=
  measurePreserving_rightAnglePoint.restrict_preimage l.measurableSet_box

theorem Level.ae_lt_one_of_mem_box (l : Level) : ∀ᵐ y ∂volume.restrict l.box, y.1 < 1 := by
  have he : Ico l.s 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-l.T - 1) (l.T + 1) =ᵐ[volume] l.box :=
    Measure.set_prod_ae_eq Ico_ae_eq_Icc .rfl
  rw [← Measure.restrict_congr_set he]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod
    (measurableSet_Icc.prod measurableSet_Icc))] with y hy using hy.1.2

theorem Level.ae_extendedBox_of_reflection (l : Level) {q : Triple → Prop}
    (hq : ∀ᵐ y ∂volume.restrict l.box, q y) (hr : ∀ y, q y → q (rightAnglePoint y)) :
    ∀ᵐ y ∂volume.restrict l.extendedBox, q y := by
  rw [l.extendedBox_eq_union, ae_restrict_union_iff]
  refine ⟨hq, ?_⟩
  filter_upwards [l.measurePreserving_rightAnglePoint_box.quasiMeasurePreserving.ae hq] with y hy
  exact rightAnglePoint_involutive y ▸ hr (rightAnglePoint y) hy

private theorem extendedP_slice_eq (f : Reading) (hW : W ≤ 1) :
    extendedP f W = P (symmReading f) W :=
  funext fun k => funext (extendedP_of_le f hW k)

private theorem extendedP_eventuallyEq (f : Reading) (hW : W < 1) (k U : ℝ) :
    (fun a => extendedP f a k U) =ᶠ[𝓝 W] fun a => P (symmReading f) a k U := by
  filter_upwards [gt_mem_nhds hW] with a ha using extendedP_of_le f ha.le k U

private theorem extendedP_eq_reflected (f : Reading) :
    extendedP f = fun W k U => -extendedP f (2 - W) (-k) U := by
  funext W k U
  rw [extendedP_reflect, neg_neg]

theorem jetAt_extendedP_of_lt (f : Reading) (hy : y.1 < 1) :
    jetAt (extendedP f) y = jetAt (P (symmReading f)) y := by
  rw [jetAt, jetAt, jet, jet, (extendedP_eventuallyEq f hy y.2.1 y.2.2).deriv_eq,
    extendedP_slice_eq f hy.le]

theorem jetAt_extendedP_rightAnglePoint (f : Reading) (y : Triple) :
    jetAt (extendedP f) (rightAnglePoint y) = (jetAt (extendedP f) y).sharp := by
  conv_lhs => rw [extendedP_eq_reflected f]
  simp only [jetAt, jet, rightAnglePoint, Jet.sharp, sub_sub_cancel, neg_neg, deriv.fun_neg,
    deriv_comp_const_sub (fun W => extendedP f W y.2.1 y.2.2),
    deriv_comp_neg (fun k => extendedP f y.1 k y.2.2)]

theorem Input.ae_differentiableAt_extendedP (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.extendedBox, DifferentiableAt ℝ (onTriple (extendedP f)) y := by
  have := volume_triple_isAddHaarMeasure
  have he : interior l.extendedBox =ᵐ[volume] l.extendedBox := by
    simp only [Level.extendedBox, interior_prod_eq, interior_Icc]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
  obtain ⟨_, hK⟩ := hf.exists_lipschitzOnWith_extendedP l
  rw [← Measure.restrict_congr_set he]
  filter_upwards [(hK.mono interior_subset).ae_differentiableWithinAt isOpen_interior.measurableSet,
    ae_restrict_mem isOpen_interior.measurableSet] with y hd hy
  exact hd.differentiableAt (isOpen_interior.mem_nhds hy)

def extendedD (f : Reading) (p : ℝ) (y : Triple) : ℝ :=
  let Y := jetAt (extendedP f) y
  let R := tanh y.2.2
  max Y.d₁ 0 + (extendedConeExcess (-1) p y.1 y.2.1 R Y +
    extendedConeExcess 1 p y.1 y.2.1 R Y)

theorem extendedD_nonneg (f : Reading) (p : ℝ) (y : Triple) : 0 ≤ extendedD f p y :=
  add_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem d₁_le_extendedD (f : Reading) (p : ℝ) (y : Triple) :
    (jetAt (extendedP f) y).d₁ ≤ extendedD f p y :=
  (le_max_left _ _).trans
    (le_add_of_nonneg_right (add_nonneg (le_max_right _ _) (le_max_right _ _)))

theorem cone_le_add_extendedD (f : Reading) (p : ℝ) (y : Triple) (hτ : IsSign τ) :
    let Y := jetAt (extendedP f) y
    let R := tanh y.2.2
    cone (extendedX y.1 * v y.2.1 R Y) (extendedC τ y.1 y.2.1 R Y) ≤
      extendedX y.1 * p + extendedD f p y := by
  dsimp only
  apply sub_le_iff_le_add'.mp
  refine (le_max_left _ 0).trans (le_trans ?_ (le_add_of_nonneg_left (le_max_right _ _)))
  rcases hτ with rfl | rfl
  · exact le_add_of_nonneg_right (le_max_right _ _)
  · exact le_add_of_nonneg_left (le_max_right _ _)

theorem extendedD_of_lt (f : Reading) (p : ℝ) (hy : y.1 < 1) :
    extendedD f p y = D (symmReading f) p y := by
  simp only [extendedD, jetAt_extendedP_of_lt f hy, extendedConeExcess_of_le hy.le, D]

theorem extendedD_reflect (f : Reading) (p : ℝ) (y : Triple) :
    extendedD f p (rightAnglePoint y) = extendedD f p y := by
  unfold extendedD
  rw [jetAt_extendedP_rightAnglePoint]
  simp only [rightAnglePoint, extendedConeExcess_reflect]
  rfl

theorem ae_extendedD_eq (f : Reading) (p : ℝ) (l : Level) :
    extendedD f p =ᵐ[volume.restrict l.box] D (symmReading f) p :=
  l.ae_lt_one_of_mem_box.mono fun _ hy => extendedD_of_lt f p hy

theorem ae_extendedD_eq_reflected (f : Reading) (p : ℝ) (l : Level) :
    extendedD f p =ᵐ[volume.restrict (rightAnglePoint ⁻¹' l.box)]
      D (symmReading f) p ∘ rightAnglePoint := by
  have hr := l.measurePreserving_rightAnglePoint_box.quasiMeasurePreserving
  filter_upwards [hr.ae_eq_comp (ae_extendedD_eq f p l)] with y hy
  exact (extendedD_reflect f p y).symm.trans hy

theorem Input.aemeasurable_extendedD (hf : Input f p) (l : Level) :
    AEMeasurable (extendedD f p) (volume.restrict l.extendedBox) := by
  have hD := hf.symmReading.aemeasurable_D l
  have hr := l.measurePreserving_rightAnglePoint_box.quasiMeasurePreserving
  rw [l.extendedBox_eq_union, aemeasurable_union_iff]
  exact ⟨hD.congr (ae_extendedD_eq f p l).symm,
    (hD.comp_quasiMeasurePreserving hr).congr (ae_extendedD_eq_reflected f p l).symm⟩

theorem Input.ae_extended_transverse_bounds (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.extendedBox,
      let Y := jetAt (extendedP f) y
      let R := tanh y.2.2
      |v y.2.1 R Y| ≤ p ∧ ∀ τ, IsSign τ → 0 ≤ G τ R Y := by
  apply l.ae_extendedBox_of_reflection
  · filter_upwards [l.ae_lt_one_of_mem_box, hf.symmReading.ae_normalized_residuals l] with y hw hy
    obtain ⟨_, hv, _, hG⟩ := hy
    dsimp only
    rw [jetAt_extendedP_of_lt f hw]
    exact ⟨hv, fun τ hτ => (hG τ hτ).1⟩
  · intro y hy
    dsimp only
    rw [jetAt_extendedP_rightAnglePoint]
    simpa only [rightAnglePoint, v_sharp, abs_neg, G_sharp] using hy

theorem Input.ae_extended_gradient_bound (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.extendedBox,
      let Y := jetAt (extendedP f) y
      max |Y.d₁| (max |Y.d₂| |Y.d₃|) ≤ (20 / l.s ^ 2) * (1 + extendedD f p y) := by
  apply l.ae_extendedBox_of_reflection
  · filter_upwards [l.ae_lt_one_of_mem_box, hf.symmReading.ae_gradient_bound l] with y hw hy
    dsimp only
    rw [jetAt_extendedP_of_lt f hw, extendedD_of_lt f p hw]
    exact hy
  · intro y hy
    dsimp only
    rw [jetAt_extendedP_rightAnglePoint, extendedD_reflect]
    simpa only [Jet.sharp, abs_neg] using hy

end DelaunayDirect.WeakPrice.Repair
