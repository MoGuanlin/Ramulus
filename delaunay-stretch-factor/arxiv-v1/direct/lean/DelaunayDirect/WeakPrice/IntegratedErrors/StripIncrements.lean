module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TransverseBound
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Real

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory Filter
open scoped ENNReal

variable {x q u : ℝ × ℝ} {r t t₁ t₂ w₀ : ℝ}

def transverseSquare (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Icc x.1 (x.1 + r) ×ˢ Icc x.2 (x.2 + r)

theorem isCompact_transverseSquare (x : ℝ × ℝ) (r : ℝ) : IsCompact (transverseSquare x r) :=
  isCompact_Icc.prod isCompact_Icc

theorem volume_real_transverseSquare (x : ℝ × ℝ) (hr : 0 ≤ r) :
    volume.real (transverseSquare x r) = r ^ 2 := by
  rw [transverseSquare, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr),
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr), add_sub_cancel_left,
    add_sub_cancel_left, sq]

theorem exists_transverseSquare (hq : q ∈ transverseBox) (hr : r ∈ Ioc 0 1) :
    ∃ x, q ∈ transverseSquare x r ∧ transverseSquare x r ⊆ transverseBox := by
  have hm {y : ℝ} (hy : y ≤ 1) : y ∈ Icc (min y (1 - r)) (min y (1 - r) + r) :=
    ⟨min_le_left _ _, sub_le_iff_le_add.mp
      (le_min (sub_le_self _ hr.1.le) (sub_le_sub hy le_rfl))⟩
  have hu (y : ℝ) : min y (1 - r) + r ≤ 1 := le_sub_iff_add_le.mp (min_le_right _ _)
  have h0 := sub_nonneg.mpr hr.2
  refine ⟨(min q.1 (1 - r), min q.2 (1 - r)), ⟨hm hq.1.2, hm hq.2.2⟩, ?_⟩
  exact prod_mono (Icc_subset_Icc (le_min hq.1.1 ((neg_nonpos.mpr zero_le_one).trans h0)) (hu _))
    (Icc_subset_Icc (le_min hq.2.1 h0) (hu _))

namespace ReadingLaws

variable {f : Params → ℝ} {V : ℝ}

theorem abs_sub_transverse_le (hf : ReadingLaws f V) (ht : t ∈ Icc 0 1)
    (hq : q ∈ transverseBox) (hu : u ∈ transverseBox) :
    |f (t, q) - f (t, u)| ≤ |q.1 - u.1| + 2 * |q.2 - u.2| := by
  have hk := (hf.k_secants ht hq.2).dist_le_mul (by norm_num) hq.1 hu.1
  have hz := (hf.z_secants ht hu.1).dist_le_mul le_rfl hq.2 hu.2
  rw [Real.dist_eq, Real.dist_eq, one_mul] at hk
  rw [Real.dist_eq, Real.dist_eq] at hz
  exact (abs_sub_le _ (f (t, u.1, q.2)) _).trans (add_le_add hk
    (hz.trans (mul_le_mul_of_nonneg_right hf.price.2 (abs_nonneg _))))

theorem abs_transverseAverage_sub_le (hf : ReadingLaws f V) (ht : t ∈ Icc 0 1)
    (hr : 0 < r) (hq : q ∈ transverseSquare x r) (hs : transverseSquare x r ⊆ transverseBox)
    (hi : IntegrableOn (fun u => f (t, u)) (transverseSquare x r)) :
    |(⨍ u in transverseSquare x r, f (t, u)) - f (t, q)| ≤ 3 * r := by
  have hc := isCompact_transverseSquare x r
  have h0 : volume (transverseSquare x r) ≠ 0 := by
    rw [← measureReal_ne_zero_iff hc.measure_lt_top.ne, volume_real_transverseSquare x hr.le]
    exact (pow_pos hr 2).ne'
  rw [← Real.dist_eq, ← Metric.mem_closedBall]
  refine (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall h0
    hc.measure_lt_top.ne ?_ hi
  filter_upwards [ae_restrict_mem hc.measurableSet] with u hu
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hk := Real.dist_le_of_mem_Icc hu.1 hq.1
  have hz := Real.dist_le_of_mem_Icc hu.2 hq.2
  rw [Real.dist_eq, add_sub_cancel_left] at hk hz
  exact (hf.abs_sub_transverse_le ht (hs hu) (hs hq)).trans (by linarith only [hk, hz])

end ReadingLaws

private theorem mul_abs_setIntegral_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} {C : ℝ} (hs : MeasurableSet s) (hfin : μ s < ∞)
    (hw₀ : 0 < w₀) (hg : IntegrableOn g s μ) (hle : ∀ x ∈ s, w₀ * |f x| ≤ C + g x) :
    w₀ * |∫ x in s, f x ∂μ| ≤ C * μ.real s + ∫ x in s, g x ∂μ := by
  have hc : IntegrableOn (fun _ => C) s μ := integrableOn_const hfin.ne
  rw [← abs_of_pos hw₀, ← abs_mul, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hc.integrable.fun_add hg) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw₀]
    exact hle x hx
  · rw [integral_add hc hg, setIntegral_const, smul_eq_mul, mul_comm]

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem weighted_angular_increment_le (hp : p.Feasible) (hq : q ∈ transverseBox)
    (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1) (hw₀ : 0 < w₀)
    (hw : ∀ t ∈ uIcc t₁ t₂, w₀ ≤ w t) :
    w₀ * |p.interpolant (t₂, q) - p.interpolant (t₁, q)| ≤ 8 * |t₂ - t₁| +
      ∫ t in uIoc t₁ t₂, E p.interpolant p.V (t, q) + M p.interpolant (t, q) := by
  have hI := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₁ ht₂)
  obtain ⟨he, hm⟩ := hp.readingLaws.integrableOn_residuals_comp
    (μ := volume) (s := uIoc t₁ t₂) (R := fun t => (t, q)) p.continuous_interpolant
    (fun _ h => hp.abs_dt_interpolant_le h) measurableSet_uIoc measure_uIoc_lt_top
    (by fun_prop) (fun _ ht => ⟨hI ht, hq⟩)
  have hvol : volume.real (uIoc t₁ t₂) = |t₂ - t₁| := by
    rw [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← hp.integral_dt_eq_sub hq.1 hq.2 ht₁ ht₂,
    intervalIntegral.abs_integral_eq_abs_integral_uIoc, ← hvol]
  refine mul_abs_setIntegral_le_add measurableSet_uIoc measure_uIoc_lt_top hw₀
    (he.add hm) fun t ht => ?_
  rw [← add_assoc]
  exact (mul_le_mul_of_nonneg_right (hw t (uIoc_subset_uIcc ht)) (abs_nonneg _)).trans
    (hp.readingLaws.weighted_abs_dt_le (P := (t, q)) ⟨hI ht, hq⟩)

private theorem integrableOn_slice (p : Trial m) {s : Set (ℝ × ℝ)} (hs : IsCompact s) (t : ℝ) :
    IntegrableOn (fun q => p.interpolant (t, q)) s :=
  (p.continuous_interpolant.comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hs

theorem abs_transverseAverage_increment_le (hp : p.Feasible) {s : Set (ℝ × ℝ)}
    (hc : IsCompact s) (hs : s ⊆ transverseBox) (hpos : 0 < volume.real s)
    (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1) (hw₀ : 0 < w₀)
    (hw : ∀ t ∈ uIcc t₁ t₂, w₀ ≤ w t) :
    |(⨍ q in s, p.interpolant (t₂, q)) - (⨍ q in s, p.interpolant (t₁, q))| ≤
      (8 * |t₂ - t₁| + A p.interpolant p.V / volume.real s) / w₀ := by
  let F := fun P => E p.interpolant p.V P + M p.interpolant P
  have hsub : uIoc t₁ t₂ ×ˢ s ⊆ Q :=
    prod_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₁ ht₂)) hs
  have hi : Integrable F ((volume.restrict (uIoc t₁ t₂)).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    exact hp.integrableOn_E_add_M.mono_set hsub
  rw [← setAverage_fun_sub (integrableOn_slice p hc t₂) (integrableOn_slice p hc t₁),
    setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hpos,
    le_div_iff₀' hw₀, ← mul_div_assoc, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  refine (mul_abs_setIntegral_le_add hc.measurableSet hc.measure_lt_top hw₀
    hi.integral_prod_right (fun q hq => hp.weighted_angular_increment_le (hs hq)
      ht₁ ht₂ hw₀ hw)).trans (add_le_add le_rfl ?_)
  rw [← integral_prod_symm F hi, Measure.prod_restrict]
  exact setIntegral_mono_set hp.integrableOn_E_add_M
    (Eventually.of_forall fun P => add_nonneg (E_nonneg _ _ P) (M_nonneg _ P))
    (Eventually.of_forall fun _ h => hsub h)

variable {a b : ℝ}

theorem abs_angular_increment_le (hp : p.Feasible) (hI : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hw₀ : 0 < w₀) (hw : ∀ t ∈ Icc a b, w₀ ≤ w t) (hr : r ∈ Ioc 0 1)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hq : q ∈ transverseBox) :
    |p.interpolant (t₂, q) - p.interpolant (t₁, q)| ≤
      6 * r + (8 * |t₂ - t₁| + A p.interpolant p.V / r ^ 2) / w₀ := by
  obtain ⟨x, hqx, hs⟩ := exists_transverseSquare hq hr
  have hc := isCompact_transverseSquare x r
  have hv := volume_real_transverseSquare x hr.1.le
  have hpos : 0 < volume.real (transverseSquare x r) := hv.symm ▸ pow_pos hr.1 2
  have ht := hI.trans Ioo_subset_Icc_self
  have hav := hp.abs_transverseAverage_increment_le hc hs hpos (ht ht₁) (ht ht₂) hw₀
    (fun t h => hw t (uIcc_subset_Icc ht₁ ht₂ h))
  rw [hv] at hav
  have hcost {t : ℝ} (h : t ∈ Icc a b) := hp.readingLaws.abs_transverseAverage_sub_le
    (ht h) hr.1 hqx hs (integrableOn_slice p hc t)
  have h₂ := hcost ht₂
  rw [abs_sub_comm] at h₂
  let g (t : ℝ) := ⨍ u in transverseSquare x r, p.interpolant (t, u)
  calc
    _ ≤ |p.interpolant (t₂, q) - g t₂| + (|g t₂ - g t₁| + |g t₁ - p.interpolant (t₁, q)|) :=
      (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ 3 * r + ((8 * |t₂ - t₁| + A p.interpolant p.V / r ^ 2) / w₀ + 3 * r) :=
      add_le_add h₂ (add_le_add hav (hcost ht₁))
    _ = _ := by ring

theorem abs_strip_increment_le (hp : p.Feasible) (hI : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hw₀ : 0 < w₀) (hw : ∀ t ∈ Icc a b, w₀ ≤ w t) (hr : r ∈ Ioc 0 1)
    {P R : Params} (hP : P ∈ Icc a b ×ˢ transverseBox) (hR : R ∈ Icc a b ×ˢ transverseBox) :
    |p.interpolant R - p.interpolant P| ≤
      6 * r + (8 * |R.1 - P.1| + A p.interpolant p.V / r ^ 2) / w₀ +
        (|R.2.1 - P.2.1| + 2 * |R.2.2 - P.2.2|) :=
  (abs_sub_le _ (p.interpolant (P.1, R.2)) _).trans (add_le_add
    (hp.abs_angular_increment_le hI hw₀ hw hr hP.1 hR.1 hR.2)
    (hp.readingLaws.abs_sub_transverse_le (Ioo_subset_Icc_self (hI hP.1)) hR.2 hP.2))

theorem dist_strip_le (hp : p.Feasible) (hI : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hw₀ : 0 < w₀) (hw : ∀ t ∈ Icc a b, w₀ ≤ w t) (hr : r ∈ Ioc 0 1)
    {P R : Params} (hP : P ∈ Icc a b ×ˢ transverseBox) (hR : R ∈ Icc a b ×ˢ transverseBox) :
    dist (p.interpolant P) (p.interpolant R) ≤
      6 * r + A p.interpolant p.V / r ^ 2 / w₀ + (8 / w₀ + 3) * dist P R := by
  have ⟨ht, hk, hz⟩ : |P.1 - R.1| ≤ dist P R ∧ |P.2.1 - R.2.1| ≤ dist P R ∧
      |P.2.2 - R.2.2| ≤ dist P R := by
    simp only [Prod.dist_eq, Real.dist_eq, ← max_le_iff, le_refl]
  rw [Real.dist_eq]
  refine (hp.abs_strip_increment_le hI hw₀ hw hr hR hP).trans ?_
  calc
    _ ≤ 6 * r + (8 * dist P R + A p.interpolant p.V / r ^ 2) / w₀ +
        (dist P R + 2 * dist P R) := by gcongr
    _ = _ := by ring

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
