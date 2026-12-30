module

public import DelaunayDirect.WeakPrice.IntegratedErrors.StripPartials
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryEdgeAverage
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory
open scoped NNReal

variable {n : WithTop ℕ∞} {a b : ℝ} {ψ f : Params → ℝ} {L : ℝ≥0}

theorem contDiff_lam : ContDiff ℝ n lam := by unfold lam; fun_prop

theorem contDiff_w : ContDiff ℝ n w := by unfold w; fun_prop

theorem contDiff_l : ContDiff ℝ n l :=
  (contDiff_const.mul contDiff_w).fun_div contDiff_lam fun t => (lam_pos t).ne'

theorem contDiff_c : ContDiff ℝ n c :=
  (contDiff_const.sub (contDiff_const.mul contDiff_id)).fun_div contDiff_lam
    fun t => (lam_pos t).ne'

namespace readingH

def tCoeff (v : ℝ × ℝ) (P : Params) : ℝ := v.2 * w P.1

def kCoeff (v : ℝ × ℝ) (P : Params) : ℝ := v.2 * (1 - c P.1 * P.2.1)

def zCoeff (v : ℝ × ℝ) (P : Params) : ℝ := P.2.2 * (v.1 * l P.1 - v.2 * c P.1)

def valueCoeff (v : ℝ × ℝ) (P : Params) : ℝ := v.2 * c P.1

def priceCoeff (P : Params) : ℝ := l P.1 * P.2.2

theorem contDiff_tCoeff (v : ℝ × ℝ) : ContDiff ℝ n (tCoeff v) :=
  contDiff_const.mul contDiff_w.fst'

theorem contDiff_kCoeff (v : ℝ × ℝ) : ContDiff ℝ n (kCoeff v) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_c.fst'.mul contDiff_snd.fst))

theorem contDiff_zCoeff (v : ℝ × ℝ) : ContDiff ℝ n (zCoeff v) :=
  contDiff_snd.snd.mul ((contDiff_const.mul contDiff_l.fst').sub
    (contDiff_const.mul contDiff_c.fst'))

theorem contDiff_valueCoeff (v : ℝ × ℝ) : ContDiff ℝ n (valueCoeff v) :=
  contDiff_const.mul contDiff_c.fst'

theorem contDiff_priceCoeff : ContDiff ℝ n priceCoeff :=
  contDiff_l.fst'.mul contDiff_snd.snd

def valueWeight (v : ℝ × ℝ) (ψ : Params → ℝ) (P : Params) : ℝ :=
  (ψ * valueCoeff v) P - (dt (ψ * tCoeff v) P + dk (ψ * kCoeff v) P + dz (ψ * zCoeff v) P)

def priceWeight (ψ : Params → ℝ) : Params → ℝ := ψ * priceCoeff

theorem mul_eq (v : ℝ × ℝ) (ψ f : Params → ℝ) (V : ℝ) (P : Params) :
    ψ P * readingH v f V P =
      (ψ * valueCoeff v) P * f P +
        ((ψ * tCoeff v) P * dt f P + (ψ * kCoeff v) P * dk f P +
          (ψ * zCoeff v) P * dz f P) - priceWeight ψ P * V := by
  simp only [readingH, H, angular, priceWeight, Pi.mul_apply, valueCoeff, tCoeff, kCoeff,
    zCoeff, priceCoeff]
  ring

end readingH

structure IsStripTest (ψ : Params → ℝ) (a b : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 ψ (Icc a b ×ˢ transverseBox)
  zero_t : ∀ q ∈ transverseBox, ψ (a, q) = 0 ∧ ψ (b, q) = 0
  zero_k : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1, ψ (t, -1, z) = 0 ∧ ψ (t, 1, z) = 0
  zero_z : ∀ t ∈ Icc a b, ∀ k ∈ Icc (-1 : ℝ) 1, ψ (t, k, 0) = 0 ∧ ψ (t, k, 1) = 0

namespace IsStripTest

open readingH

theorem of_support_subset (hψ : ContDiffOn ℝ 1 ψ (Icc a b ×ˢ transverseBox))
    (hs : Function.support ψ ⊆ Ioo a b ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1) :
    IsStripTest ψ a b := by
  have hzero (P : Params) (hP : P ∉ Ioo a b ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1) : ψ P = 0 :=
    Function.notMem_support.mp fun h => hP (hs h)
  exact ⟨hψ, fun _ _ => ⟨hzero _ (by simp), hzero _ (by simp)⟩,
    fun _ _ _ _ => ⟨hzero _ (by simp), hzero _ (by simp)⟩,
    fun _ _ _ _ => ⟨hzero _ (by simp), hzero _ (by simp)⟩⟩

theorem mul (hψ : IsStripTest ψ a b) {g : Params → ℝ} (hg : ContDiff ℝ 1 g) :
    IsStripTest (ψ * g) a b where
  contDiffOn := hψ.contDiffOn.mul hg.contDiffOn
  zero_t q hq := by simp [(hψ.zero_t q hq).1, (hψ.zero_t q hq).2]
  zero_k t ht z hz := by simp [(hψ.zero_k t ht z hz).1, (hψ.zero_k t ht z hz).2]
  zero_z t ht k hk := by simp [(hψ.zero_z t ht k hk).1, (hψ.zero_z t ht k hk).2]

theorem exists_lipschitzOnWith (hψ : IsStripTest ψ a b) :
    ∃ C, LipschitzOnWith C ψ (Icc a b ×ˢ transverseBox) :=
  hψ.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    isCompact_Icc_prod_transverseBox

theorem integrableOn_partials (hψ : IsStripTest ψ a b) :
    IntegrableOn (dt ψ) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dk ψ) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dz ψ) (Icc a b ×ˢ transverseBox) := by
  obtain ⟨_, hL⟩ := hψ.exists_lipschitzOnWith
  exact integrableOn_partials_of_lipschitzOnWith hL

theorem integrableOn_valueWeight (hψ : IsStripTest ψ a b) (v : ℝ × ℝ) :
    IntegrableOn (valueWeight v ψ) (Icc a b ×ˢ transverseBox) := by
  have hF := (hψ.mul (contDiff_valueCoeff v)).contDiffOn.continuousOn
  have ht := (hψ.mul (contDiff_tCoeff v)).integrableOn_partials.1
  have hk := (hψ.mul (contDiff_kCoeff v)).integrableOn_partials.2.1
  have hz := (hψ.mul (contDiff_zCoeff v)).integrableOn_partials.2.2
  exact (hF.integrableOn_compact isCompact_Icc_prod_transverseBox).sub ((ht.add hk).add hz)

theorem integrableOn_priceWeight (hψ : IsStripTest ψ a b) :
    IntegrableOn (priceWeight ψ) (Icc a b ×ˢ transverseBox) :=
  (hψ.mul contDiff_priceCoeff).contDiffOn.continuousOn.integrableOn_compact
    isCompact_Icc_prod_transverseBox

variable (hψ : IsStripTest ψ a b) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
  (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox))

include hψ ha hab hb hf

theorem integral_mul_readingH (v : ℝ × ℝ) (V : ℝ) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * readingH v f V P) =
      (∫ P in Icc a b ×ˢ transverseBox, valueWeight v ψ P * f P) -
        (∫ P in Icc a b ×ˢ transverseBox, priceWeight ψ P) * V := by
  have ht := hψ.mul (contDiff_tCoeff v)
  have hk := hψ.mul (contDiff_kCoeff v)
  have hz := hψ.mul (contDiff_zCoeff v)
  obtain ⟨_, hLt⟩ := ht.exists_lipschitzOnWith
  obtain ⟨_, hLk⟩ := hk.exists_lipschitzOnWith
  obtain ⟨_, hLz⟩ := hz.exists_lipschitzOnWith
  have hK := isCompact_Icc_prod_transverseBox (a := a) (b := b)
  obtain ⟨hft, hfk, hfz⟩ := integrableOn_partials_of_lipschitzOnWith hf
  have hF := (hψ.mul (contDiff_valueCoeff v)).contDiffOn.continuousOn
  have iF := (hF.fun_mul hf.continuousOn).integrableOn_compact (μ := volume) hK
  have iV := hψ.integrableOn_priceWeight.integrable.mul_const V
  have it := IntegrableOn.continuousOn_mul hLt.continuousOn hft hK
  have ik := IntegrableOn.continuousOn_mul hLk.continuousOn hfk hK
  have iz := IntegrableOn.continuousOn_mul hLz.continuousOn hfz hK
  have jt := ht.integrableOn_partials.1.mul_continuousOn hf.continuousOn hK
  have jk := hk.integrableOn_partials.2.1.mul_continuousOn hf.continuousOn hK
  have jz := hz.integrableOn_partials.2.2.mul_continuousOn hf.continuousOn hK
  simp only [readingH.mul_eq, valueWeight, sub_mul, add_mul]
  rw [integral_sub (iF.fun_add ((it.fun_add ik).fun_add iz)) iV, integral_mul_const,
    integral_add iF ((it.fun_add ik).fun_add iz), integral_add (it.fun_add ik) iz,
    integral_add it ik, integral_mul_dt_eq_neg_of_lipschitzOnWith ha hab hb hLt hf ht.zero_t,
    integral_mul_dk_eq_neg_of_lipschitzOnWith hLk hf hk.zero_k,
    integral_mul_dz_eq_neg_of_lipschitzOnWith hLz hf hz.zero_z,
    integral_sub iF ((jt.fun_add jk).fun_add jz), integral_add (jt.fun_add jk) jz,
    integral_add jt jk]
  ring

theorem integral_mul_neg_dt :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * -dt f P) =
      ∫ P in Icc a b ×ˢ transverseBox, dt ψ P * f P := by
  obtain ⟨_, hL⟩ := hψ.exists_lipschitzOnWith
  simp only [mul_neg, integral_neg,
    integral_mul_dt_eq_neg_of_lipschitzOnWith ha hab hb hL hf hψ.zero_t, neg_neg]

end IsStripTest

end DelaunayDirect.WeakPrice.IntegratedErrors
