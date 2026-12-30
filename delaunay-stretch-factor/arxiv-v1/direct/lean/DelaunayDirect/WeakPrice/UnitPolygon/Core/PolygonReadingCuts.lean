module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingRate
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set Filter
open scoped Topology

theorem sub_le_mul_sub_of_frequently_slope_lt {F : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hs : ∀ x ∈ Ico a b, ∀ c > L, ∃ᶠ y in 𝓝[>] x, slope F x y < c) :
    F b - F a ≤ L * (b - a) := by
  let B (x : ℝ) := F a + L * (x - a)
  have hB (x : ℝ) : HasDerivAt B L x := by
    simpa only [B, mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul L).const_add (F a)
  rw [sub_le_iff_le_add']
  exact image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := fun _ => L)
    hF (by simp [B]) (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt) hs (right_mem_Icc.mpr hab)

namespace IsReconstructedReading

variable {P₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {T : EdgeReading.NormalizedFace}
  {r θ : ℝ → ℝ} (hf : IsReconstructedReading P₀ f) (hP : 0 ≤ P₀)

include hf hP

section

variable {x r' θ' : ℝ} (hm : ∃ᶠ y in 𝓝[>] x, (r y, θ y) ∈ T.sector)
  (hr : r x ∈ Ioo 0 (sin (θ x))) (hθ' : 0 ≤ θ')
  (hdr : HasDerivWithinAt r r' (Ici x) x) (hdθ : HasDerivWithinAt θ θ' (Ici x) x)

include hm hr hθ' hdr hdθ

theorem exists_frequent_radialFormula_slope :
    ∃ (g : ReadingPoint → ℝ) (d : ℝ), d ≤ P₀ * √(r' ^ 2 + (r x * θ') ^ 2) ∧
      HasDerivWithinAt (fun z => radialFormula T g (r z) (θ z)) d (Ici x) x ∧
      ∃ᶠ y in 𝓝[>] x, slope (fun z => T.radial (angleProfile f) (r z) (θ z)) x y =
        slope (fun z => radialFormula T g (r z) (θ z)) x y := by
  have hrc := hdr.Ioi_of_Ici.continuousWithinAt.tendsto
  have hθc := hdθ.Ioi_of_Ici.continuousWithinAt.tendsto
  have hθ := T.angle_mem (isClosed_Icc.mem_of_frequently_of_tendsto
    (hm.mono fun _ hy => hy.1) hθc)
  have ht : Tendsto (fun y => transitPoint T (r y) (θ y)) (𝓝[>] x)
      (𝓝 (transitPoint T (r x) (θ x))) :=
    (continuousAt_transitPoint T hθ).tendsto.comp (hrc.prodMk_nhds hθc)
  have hbox := hm.mono fun _ hy => transitPoint_mem_readingBox T hy.1 hy.2
  obtain ⟨g, D, hx, he, hg, hb⟩ :=
    hf.exists_frequent_formula ht hbox (transitPoint_z_mem_Ioo T hr)
  rw [← hx] at hb
  obtain ⟨d, hd, hder⟩ := exists_rightDeriv_radialFormula_le hP hθ hr.1 hθ' hdr hdθ hg hb
  refine ⟨g, d, hd, hder, he.mono ?_⟩
  intro y hy
  simp only [slope_def_field, ← radialFormula_readingAt, radialFormula, hx, hy]

theorem frequently_slope_radial_lt {c : ℝ}
    (hc : P₀ * √(r' ^ 2 + (r x * θ') ^ 2) < c) :
    ∃ᶠ y in 𝓝[>] x, slope (fun z => T.radial (angleProfile f) (r z) (θ z)) x y < c := by
  obtain ⟨_, _, hd, hder, he⟩ := hf.exists_frequent_radialFormula_slope hP hm hr hθ' hdr hdθ
  have hlt := hder.Ioi_of_Ici.limsup_slope_le' self_notMem_Ioi (hd.trans_lt hc)
  exact (he.and_eventually hlt).mono fun _ hy => hy.1.trans_lt hy.2

end

variable {a b C : ℝ}

theorem radial_sub_le_mul_sub_of_speed_le (hab : a ≤ b)
    (hr : ContinuousOn r (Icc a b)) (hθ : ContinuousOn θ (Icc a b))
    (hm : MapsTo (fun x => (r x, θ x)) (Icc a b) T.sector)
    (hi : ∀ x ∈ Ico a b, r x ∈ Ioo 0 (sin (θ x)))
    (hv : ∀ x ∈ Ico a b, ∃ u v : ℝ, HasDerivWithinAt r u (Ici x) x ∧
      HasDerivWithinAt θ v (Ici x) x ∧ 0 ≤ v ∧ √(u ^ 2 + (r x * v) ^ 2) ≤ C) :
    T.radial (angleProfile f) (r b) (θ b) - T.radial (angleProfile f) (r a) (θ a) ≤
      P₀ * C * (b - a) := by
  have hF := (hf.continuousOn_radial T).comp (f := fun x => (r x, θ x)) (hr.prodMk hθ) hm
  refine sub_le_mul_sub_of_frequently_slope_lt hab hF ?_
  intro x hx c hc
  obtain ⟨u, v, hdu, hdv, hv₀, hs⟩ := hv x hx
  have he : ∀ᶠ y in 𝓝[>] x, (r y, θ y) ∈ T.sector := by
    filter_upwards [Ioc_mem_nhdsGT hx.2] with y hy
    exact hm ⟨hx.1.trans hy.1.le, hy.2⟩
  exact hf.frequently_slope_radial_lt hP he.frequently (hi x hx) hv₀ hdu hdv
    ((mul_le_mul_of_nonneg_left hs hP).trans_lt hc)

theorem radial_sub_le_of_speed_le {r' θ' : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) (hθ : ContinuousOn θ (Icc 0 1))
    (hm : MapsTo (fun x => (r x, θ x)) (Icc 0 1) T.sector)
    (hi : ∀ x ∈ Ico (0 : ℝ) 1, r x ∈ Ioo 0 (sin (θ x)))
    (hdr : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt r (r' x) (Ici x) x)
    (hdθ : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt θ (θ' x) (Ici x) x)
    (hθ' : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ θ' x)
    (hs : ∀ x ∈ Ico (0 : ℝ) 1, √(r' x ^ 2 + (r x * θ' x) ^ 2) ≤ C) :
    T.radial (angleProfile f) (r 1) (θ 1) - T.radial (angleProfile f) (r 0) (θ 0) ≤
      P₀ * C := by
  simpa only [sub_zero, mul_one] using
    hf.radial_sub_le_mul_sub_of_speed_le hP zero_le_one hr hθ hm hi
      (fun x hx => ⟨r' x, θ' x, hdr x hx, hdθ x hx, hθ' x hx, hs x hx⟩)

end IsReconstructedReading

end DelaunayDirect.WeakPrice.UnitPolygon
