module

public import DelaunayDirect.WeakPrice.Equivalence.DifferentialSupport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory Filter
open scoped Topology

variable {V a r ν : ℝ} {z : ℝ → ℝ} {w : ℝ → ℝ → ℝ}

def rotatedMark (e a z : ℝ) : ℂ :=
  Complex.exp (↑(-(sin a - sin e)) * Complex.I) * ((cos a : ℂ) + z * Complex.I)

def markVelocity (e a r ν : ℝ) : ℂ :=
  Complex.exp (↑(-(sin a - sin e)) * Complex.I) *
    (↑(-normalSpeed a r) + ↑(ν - cos a ^ 2) * Complex.I)

theorem rotatedMark_eq (e a r : ℝ) :
    rotatedMark e a (sin a * r) = Complex.exp (↑(-Δ 1 1 e a) * Complex.I) * Z a r := by
  simp only [rotatedMark, Δ, one_mul, Z]

@[simp] theorem rotatedMark_start (a r : ℝ) : rotatedMark a a (sin a * r) = Z a r := by
  simp [rotatedMark, Z]

theorem markDistance_pos_pos (e b r s : ℝ) :
    markDistance (Δ 1 1 e b) e b r s =
      ‖rotatedMark e e (sin e * r) - rotatedMark e b (sin b * s)‖ := by
  rw [rotatedMark_start, rotatedMark_eq, markDistance]

theorem hasDerivAt_rotatedMark (e : ℝ) (hz : HasDerivAt z ν a) (hr : z a = sin a * r) :
    HasDerivAt (fun b => rotatedMark e b (z b)) (markVelocity e a r ν) a := by
  have hφ := (((Real.hasDerivAt_sin a).sub_const (sin e)).neg.ofReal_comp.mul_const
    Complex.I).cexp
  have hZ := (Real.hasDerivAt_cos a).ofReal_comp.fun_add (hz.ofReal_comp.mul_const Complex.I)
  refine (hφ.fun_mul hZ).congr_deriv ?_
  simp only [Pi.neg_apply, hr, markVelocity, normalSpeed, mul_assoc, ← mul_add]
  congr 1
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem norm_markVelocity (e a r ν : ℝ) : ‖markVelocity e a r ν‖ = markSpeed a r ν := by
  rw [markVelocity, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_def,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, markSpeed]
  congr 1
  ring

theorem hasDerivAt_partials (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) :
    HasDerivAt (fun b => w b r) (fderiv ℝ (Function.uncurry w) (a, r) (1, 0)) a ∧
    HasDerivAt (w a) (fderiv ℝ (Function.uncurry w) (a, r) (0, 1)) r :=
  ⟨hd.hasFDerivAt.comp_hasDerivAt_of_eq a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a r)) rfl,
   hd.hasFDerivAt.comp_hasDerivAt_of_eq r
    ((hasDerivAt_const r a).prodMk (hasDerivAt_id' r)) rfl⟩

theorem fderiv_uncurry_apply (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) (u v : ℝ) :
    fderiv ℝ (Function.uncurry w) (a, r) (u, v) =
      u * deriv (fun b => w b r) a + v * deriv (w a) r := by
  obtain ⟨ha, hr⟩ := hasDerivAt_partials hd
  have h : (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha.deriv, hr.deriv]

theorem hasDerivAt_transversePosition (ha : a ∈ Ioo 0 π) (hz : HasDerivAt z ν a)
    (hr : z a = sin a * r) :
    HasDerivAt (fun b => z b / sin b) ((ν - cos a * r) / sin a) a := by
  have hn := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  refine (hz.fun_div (Real.hasDerivAt_sin a) hn).congr_deriv ?_
  rw [hr]
  field_simp

theorem hasDerivAt_J (ha : a ∈ Ioo 0 π) (hz : HasDerivAt z ν a) (hr : z a = sin a * r)
    (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) :
    HasDerivAt (fun b => J w 1 b (z b / sin b)) (JRate w a r ν) a := by
  have hn := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have he : z a / sin a = r := by rw [hr, mul_div_cancel_left₀ _ hn]
  have hw : HasDerivAt (fun b => w b (z b / sin b))
      (fderiv ℝ (Function.uncurry w) (a, r) (1, (ν - cos a * r) / sin a)) a :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_transversePosition ha hz hr)) (Prod.ext rfl he.symm)
  simp only [J, one_mul]
  refine (((Real.hasDerivAt_sin a).fun_mul hw).fun_sub (hasDerivAt_id' a)).congr_deriv ?_
  rw [he, fderiv_uncurry_apply hd, JRate]
  field_simp
  ring

private theorem rate_nonneg_of_increments {X : ℝ → ℂ} {F : ℝ → ℝ} {X' : ℂ} {F' : ℝ}
    (hX : HasDerivAt X X' a) (hF : HasDerivAt F F' a)
    (h : ∀ᶠ b in 𝓝[>] a, F a - F b ≤ V * ‖X a - X b‖) :
    0 ≤ F' + V * ‖X'‖ := by
  have hx := (hasDerivAt_iff_tendsto_slope_left_right.mp hX).2.norm
  have hf := (hasDerivAt_iff_tendsto_slope_left_right.mp hF).2
  apply ge_of_tendsto (hf.add (hx.const_mul V))
  filter_upwards [h, self_mem_nhdsWithin] with b hb hab
  have hp : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  rw [slope_def_module, slope_def_module, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp, mul_left_comm V, ← mul_add]
  apply mul_nonneg hp.le
  rwa [norm_sub_rev, ← neg_le_iff_add_nonneg', neg_sub]

theorem direction_of_pairComparison (ha : a ∈ Ioo 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r))
    (hc : ∀ᶠ b in 𝓝[>] a, PairComparison V w 1 1 a b) (ν : ℝ) :
    0 ≤ JRate w a r ν + V * markSpeed a r ν := by
  let z := fun b : ℝ => sin a * r + (b - a) * ν
  have he : z a = sin a * r := by simp [z]
  have hz : HasDerivAt z ν a := by
    simpa only [one_mul] using
      (((hasDerivAt_id' a).sub_const a).mul_const ν).const_add (sin a * r)
  have hp : z a / sin a = r := by
    rw [he, mul_div_cancel_left₀ _ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne']
  have hs : ∀ᶠ b in 𝓝 a, z b / sin b ∈ Ioo (-1 : ℝ) 1 :=
    (hasDerivAt_transversePosition ha hz he).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (by simpa only [hp] using hr))
  rw [← norm_markVelocity a]
  refine rate_nonneg_of_increments (hasDerivAt_rotatedMark a hz he) (hasDerivAt_J ha hz he hd) ?_
  filter_upwards [hc, hs.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT ha.2] with b hb hs' hba
  have hn := (sin_pos_of_pos_of_lt_pi (ha.1.trans hba.1) hba.2).ne'
  have h := hb r (Ioo_subset_Icc_self hr) _ (Ioo_subset_Icc_self hs')
  rw [markDistance_pos_pos, mul_div_cancel₀ _ hn] at h
  rwa [hp, he]

theorem Candidate.ae_differentiableAt (hw : Candidate V w) :
    ∀ᵐ p ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      DifferentiableAt ℝ (Function.uncurry w) p := by
  let U := Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hl : LocallyLipschitzOn U (Function.uncurry w) :=
    hw.2.1.mono (prod_mono_right Ioo_subset_Icc_self)
  choose! L t ht hL using fun p hp => hl (x := p) hp
  have hn (p) (hp : p ∈ U) : interior (t p) ∈ 𝓝[U] p := by
    rw [ho.nhdsWithin_eq hp, interior_mem_nhds, ← ho.nhdsWithin_eq hp]
    exact ht p hp
  obtain ⟨s, hs, hcount, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply ae_restrict_of_ae_restrict_of_subset hcover
  rw [ae_restrict_biUnion_iff _ hcount]
  intro p hp
  rw [ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(hL p (hs hp)).ae_differentiableWithinAt_of_mem] with q hq hmem
  exact (hq (interior_subset hmem)).differentiableAt (mem_interior_iff_mem_nhds.mp hmem)

theorem Candidate.directionalTests_of_pos_pos (hw : Candidate V w)
    (hc : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w 1 1 e b) :
    DirectionalTests V w := by
  filter_upwards [hw.ae_differentiableAt,
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hd hp
  obtain ⟨ha, hr⟩ := hasDerivAt_partials hd
  refine ⟨ha.differentiableAt, hr.differentiableAt, direction_of_pairComparison hp.1 hp.2 hd ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hp.1.2] with b hb
  exact hc hp.1.1 hb.1 hb.2

theorem Candidate.differential_of_pos_pos (hw : Candidate V w)
    (hc : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w 1 1 e b) :
    Differential V w :=
  hw.differential_iff_directionalTests.mpr (hw.directionalTests_of_pos_pos hc)

theorem LocalComparison.differential (h : LocalComparison V w) (hw : Candidate V w) :
    Differential V w :=
  hw.differential_of_pos_pos fun _ _ he heb hb => h (.pos_pos he.le heb hb.le)

theorem LocalComparison.passes (h : LocalComparison V w) (hw : Candidate V w) :
    Passes V w :=
  ⟨hw, h.differential hw, h.corner⟩

end DelaunayDirect.SaturatedPrice
