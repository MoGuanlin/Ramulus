module

public import DelaunayStretch.NumericInterface
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set

def RailEquationsWithinAt (U : ℝ) (γ : ℝ → RailState) (I : Set ℝ) (θ : ℝ) : Prop :=
  let z := (γ θ).z
  let h := (γ θ).h
  HasDerivWithinAt (fun x => (γ x).z) (G U θ z) I θ ∧
  HasDerivWithinAt (fun x => (γ x).h) (-h / z) I θ ∧
  HasDerivWithinAt (fun x => (γ x).H) (h / (z * d z)) I θ ∧
  HasDerivWithinAt (fun x => (γ x).X) (h * cos θ / d z - h * d z * sin θ / z) I θ ∧
  HasDerivWithinAt (fun x => (γ x).Y) (h * sin θ / d z + h * d z * cos θ / z) I θ

variable {σ : ℝ → ℝ} {U a b l m u θ : ℝ}

@[simp] theorem railWidth_start (σ : ℝ → ℝ) (l u : ℝ) : railWidth σ l u l = u := by
  simp [railWidth]

@[simp] theorem railFlow_start (σ : ℝ → ℝ) (l u : ℝ) :
    railFlow σ l u l = ⟨σ l, u, 0, 0, 0⟩ := by
  simp [railFlow, railIntegral]

theorem railWidth_pos (σ : ℝ → ℝ) (l θ : ℝ) (hu : 0 < u) : 0 < railWidth σ l u θ :=
  mul_pos hu (exp_pos _)

def railRadius (σ : ℝ → ℝ) (l u θ : ℝ) : ℝ := railWidth σ l u θ / σ θ

theorem railWidth_div_radius (σ : ℝ → ℝ) (l θ : ℝ) (hu : 0 < u) :
    railWidth σ l u θ / railRadius σ l u θ = σ θ :=
  div_div_cancel₀ (railWidth_pos σ l θ hu).ne'

theorem railWidth_scale (σ : ℝ → ℝ) (l c u θ : ℝ) :
    railWidth σ l (c * u) θ = c * railWidth σ l u θ :=
  mul_assoc _ _ _

theorem railIntegral_scale (σ : ℝ → ℝ) (l c u : ℝ) (v : ℝ → ℝ) (θ : ℝ) :
    railIntegral σ l (c * u) v θ = c * railIntegral σ l u v θ := by
  simp only [railIntegral, railWidth_scale, mul_assoc, intervalIntegral.integral_const_mul]

theorem railFlow_scale (σ : ℝ → ℝ) (l c u θ : ℝ) :
    railFlow σ l (c * u) θ = (railFlow σ l u θ).scale c := by
  simp only [railFlow, RailState.scale, railWidth_scale, railIntegral_scale]

theorem railFlow_eq_scale (σ : ℝ → ℝ) (l u θ : ℝ) :
    railFlow σ l u θ = (railFlow σ l 1 θ).scale u := by
  simpa only [mul_one] using railFlow_scale σ l u 1 θ

namespace RailState

variable (r : RailState) (c u l b s t : ℝ)

theorem shortLength_scale : (r.scale c).shortLength (c * u) = c * r.shortLength u := by
  simp only [shortLength, scale, mul_add, mul_sub]

theorem longLength_scale : (r.scale c).longLength (c * u) = c * r.longLength u := by
  simp only [longLength, scale, mul_add, mul_sub]

theorem longX_scale : (r.scale c).longX (c * u) l b = c * r.longX u l b := by
  simp only [longX, scale, mul_add, mul_sub, mul_assoc]

theorem longY_scale : (r.scale c).longY (c * u) l b = c * r.longY u l b := by
  simp only [longY, scale, mul_add, mul_sub, mul_assoc]

theorem switchRadius_scale : (r.scale c).switchRadius s = c * r.switchRadius s :=
  mul_div_assoc _ _ _

theorem nextWidth_scale : (r.scale c).nextWidth s t = c * r.nextWidth s t := by
  simp only [nextWidth, scale, mul_assoc, mul_div_assoc]

end RailState

private theorem hasDerivWithinAt_integral {v : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hl : l ∈ Icc a b) (hθ : θ ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ x in l..y, v x) (v θ) (Icc a b) θ := by
  have : Fact (θ ∈ Icc a b) := ⟨hθ⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hv.mono (uIcc_subset_Icc hl hθ)).intervalIntegrable
    (hv.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc θ) (hv θ hθ)

variable (hσ : ∀ x ∈ Icc a b, SolvesAt U σ x)
include hσ

private theorem continuousOn_control : ContinuousOn σ (Icc a b) :=
  fun x hx => (hσ x hx).2.2.continuousAt.continuousWithinAt

private theorem continuousOn_reciprocal : ContinuousOn (fun x => 1 / σ x) (Icc a b) :=
  continuousOn_const.div (continuousOn_control hσ) fun x hx => (hσ x hx).1.1.ne'

private theorem continuousOn_railRates :
    ContinuousOn (railMeanRate σ) (Icc a b) ∧ ContinuousOn (railXRate σ) (Icc a b) ∧
      ContinuousOn (railYRate σ) (Icc a b) := by
  have hc := continuousOn_control hσ
  have hd : ContinuousOn (fun x => d (σ x)) (Icc a b) :=
    (continuousOn_const.sub (hc.pow 2)).sqrt
  have hz₀ := fun x hx => (hσ x hx).1.1.ne'
  have hd₀ := fun x hx => (d_pos (hσ x hx).1).ne'
  exact ⟨continuousOn_const.div (hc.mul hd) (fun x hx => mul_ne_zero (hz₀ x hx) (hd₀ x hx)),
    (continuousOn_cos.div hd hd₀).sub ((hd.mul continuousOn_sin).div hc hz₀),
    (continuousOn_sin.div hd hd₀).add ((hd.mul continuousOn_cos).div hc hz₀)⟩

theorem hasDerivWithinAt_railWidth (hl : l ∈ Icc a b) (u : ℝ) (hθ : θ ∈ Icc a b) :
    HasDerivWithinAt (railWidth σ l u) (-railWidth σ l u θ / σ θ) (Icc a b) θ := by
  have hi := hasDerivWithinAt_integral (continuousOn_reciprocal hσ) hl hθ
  refine (hi.neg.exp.const_mul u).congr_deriv ?_
  simp only [railWidth, Pi.neg_apply, div_eq_mul_inv]
  ring

theorem continuousOn_railWidth (hl : l ∈ Icc a b) (u : ℝ) :
    ContinuousOn (railWidth σ l u) (Icc a b) :=
  fun _ hθ => (hasDerivWithinAt_railWidth hσ hl u hθ).continuousWithinAt

theorem strictAntiOn_railWidth (hl : l ∈ Icc a b) (hu : 0 < u) :
    StrictAntiOn (railWidth σ l u) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_railWidth hσ hl u) ?_
  intro θ hθ
  have ht := interior_subset hθ
  rw [((hasDerivWithinAt_railWidth hσ hl u ht).hasDerivAt (mem_interior_iff_mem_nhds.mp hθ)).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (railWidth_pos σ l θ hu)) (hσ θ ht).1.1

theorem railFlow_width_mem (hl : l ∈ Icc a b) (hθ : θ ∈ Icc a b) (hlt : l < θ) (hu : 0 < u) :
    (railFlow σ l u θ).h ∈ Ioo 0 u :=
  ⟨railWidth_pos σ l θ hu, ((strictAntiOn_railWidth hσ hl hu) hl hθ hlt).trans_eq
    (railWidth_start σ l u)⟩

theorem hasDerivWithinAt_railIntegral (hl : l ∈ Icc a b) (u : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (hθ : θ ∈ Icc a b) :
    HasDerivWithinAt (railIntegral σ l u v) (railWidth σ l u θ * v θ) (Icc a b) θ :=
  hasDerivWithinAt_integral ((continuousOn_railWidth hσ hl u).mul hv) hl hθ

theorem railFlow_equations (hl : l ∈ Icc a b) (u : ℝ) (hθ : θ ∈ Icc a b) :
    RailEquationsWithinAt U (railFlow σ l u) (Icc a b) θ := by
  obtain ⟨hH, hX, hY⟩ := continuousOn_railRates hσ
  refine ⟨(hσ θ hθ).2.2.hasDerivWithinAt, hasDerivWithinAt_railWidth hσ hl u hθ,
    (hasDerivWithinAt_railIntegral hσ hl u hH hθ).congr_deriv ?_,
    (hasDerivWithinAt_railIntegral hσ hl u hX hθ).congr_deriv ?_,
    (hasDerivWithinAt_railIntegral hσ hl u hY hθ).congr_deriv ?_⟩ <;>
    simp only [railFlow, railMeanRate, railXRate, railYRate, div_eq_mul_inv] <;> ring

theorem railWidth_lt_radius (l : ℝ) (hu : 0 < u) (hθ : θ ∈ Icc a b) :
    railWidth σ l u θ < railRadius σ l u θ :=
  (lt_div_iff₀ (hσ θ hθ).1.1).mpr (mul_lt_of_lt_one_right (railWidth_pos σ l θ hu) (hσ θ hθ).1.2)

theorem hasDerivWithinAt_railRadius (hl : l ∈ Icc a b) (u : ℝ) (hθ : θ ∈ Icc a b) :
    HasDerivWithinAt (railRadius σ l u)
      (-railWidth σ l u θ * (1 + G U θ (σ θ)) / σ θ ^ 2) (Icc a b) θ := by
  have hz := (hσ θ hθ).1.1.ne'
  refine ((hasDerivWithinAt_railWidth hσ hl u hθ).div
    (hσ θ hθ).2.2.hasDerivWithinAt hz).congr_deriv ?_
  rw [div_mul_cancel₀ _ hz]
  ring

theorem railFlow_transport (hl : l ∈ Icc a b) (hu : 0 < u) (hθ : θ ∈ Icc a b) :
    let γ := railFlow σ l u
    let h := (γ θ).h
    let r := railRadius σ l u θ
    let d₀ := d (h / r)
    HasDerivWithinAt (fun x => (γ x).h) (-r) (Icc a b) θ ∧
    HasDerivWithinAt (fun x => (γ x).X) (h * cos θ / d₀ - r * d₀ * sin θ) (Icc a b) θ ∧
    HasDerivWithinAt (fun x => (γ x).Y) (h * sin θ / d₀ + r * d₀ * cos θ) (Icc a b) θ ∧
    HasDerivWithinAt (fun x => (γ x).H) (r / d₀) (Icc a b) θ := by
  obtain ⟨_, hh, hH, hX, hY⟩ := railFlow_equations hσ hl u hθ
  simp only [railFlow, railWidth_div_radius σ l θ hu]
  refine ⟨hh.congr_deriv ?_, hX.congr_deriv ?_, hY.congr_deriv ?_, hH.congr_deriv ?_⟩ <;>
    simp only [railFlow, railRadius, neg_div, div_mul_eq_mul_div, div_div]

theorem railWidth_split (hl : l ∈ Icc a b) (hm : m ∈ Icc a b) (hθ : θ ∈ Icc a b) (u : ℝ) :
    railWidth σ l u θ = railWidth σ l u m * railWidth σ m 1 θ := by
  have hv := continuousOn_reciprocal hσ
  unfold railWidth
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv.mono (uIcc_subset_Icc hl hm)).intervalIntegrable
    (hv.mono (uIcc_subset_Icc hm hθ)).intervalIntegrable, neg_add, exp_add, one_mul, mul_assoc]

theorem railIntegral_split (hl : l ∈ Icc a b) (hm : m ∈ Icc a b) (hθ : θ ∈ Icc a b)
    (u : ℝ) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc a b)) :
    railIntegral σ l u v θ =
      railIntegral σ l u v m + railWidth σ l u m * railIntegral σ m 1 v θ := by
  have hf : ContinuousOn (fun x => railWidth σ l u x * v x) (Icc a b) :=
    (continuousOn_railWidth hσ hl u).mul hv
  unfold railIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (uIcc_subset_Icc hl hm)).intervalIntegrable
    (hf.mono (uIcc_subset_Icc hm hθ)).intervalIntegrable,
    ← intervalIntegral.integral_const_mul]
  refine congrArg (_ + ·) (intervalIntegral.integral_congr ?_)
  intro x hx
  simp only [railWidth_split hσ hl hm (uIcc_subset_Icc hm hθ hx) u, mul_assoc]

theorem railFlow_split (hl : l ∈ Icc a b) (hm : m ∈ Icc a b) (hθ : θ ∈ Icc a b) (u : ℝ) :
    railFlow σ l u θ = (railFlow σ l u m).followedBy (railFlow σ m 1 θ) := by
  obtain ⟨hH, hX, hY⟩ := continuousOn_railRates hσ
  simp only [railFlow, RailState.followedBy, railWidth_split hσ hl hm hθ u,
    railIntegral_split hσ hl hm hθ u hH, railIntegral_split hσ hl hm hθ u hX,
    railIntegral_split hσ hl hm hθ u hY]

end DelaunayStretch.Calibration

namespace DelaunayStretch.ODERootData
open Set Calibration

variable (R : ODERootData)

theorem railInitial_split : R.railInitial = R.railPrefix.followedBy R.railRepeat :=
  railFlow_split R.ode (left_mem_Icc.mpr R.neg_D_le_p) R.q_mem (right_mem_Icc.mpr R.neg_D_le_p) 1

theorem railRepeat_width : R.railRepeat.h ∈ Ioo (0 : ℝ) 1 :=
  railFlow_width_mem R.ode R.q_mem (right_mem_Icc.mpr R.neg_D_le_p) R.phase_order.2.1 zero_lt_one

theorem railRepeat_nextWidth : R.railRepeat.nextWidth R.s R.t ∈ Ioo 0 (R.t / R.s) := by
  rw [RailState.nextWidth, mul_div_assoc]
  exact ⟨mul_pos R.railRepeat_width.1 R.ratio_mem.1,
    mul_lt_of_lt_one_left R.ratio_mem.1 R.railRepeat_width.2⟩

theorem railInitial_nextWidth :
    (railFlow R.sigma (-R.D) R.D R.p).nextWidth R.s R.t =
      (railFlow R.sigma (-R.D) R.D R.q).h * R.railRepeat.nextWidth R.s R.t := by
  rw [railFlow_eq_scale, railFlow_eq_scale R.sigma (-R.D) R.D R.q]
  change (R.railInitial.scale R.D).nextWidth R.s R.t =
    (R.railPrefix.scale R.D).h * R.railRepeat.nextWidth R.s R.t
  rw [R.railInitial_split]
  simp only [RailState.nextWidth, RailState.scale, RailState.followedBy, mul_assoc, mul_div_assoc]

end DelaunayStretch.ODERootData
