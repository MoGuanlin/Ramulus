module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueColumns
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Columns

private def columnDet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrixOf.matrix_det

theorem contDiffAt_det_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : E → ι → ι → ℝ} {p : E} {n : ℕ∞ω}
    (hC : ∀ i, ContDiffAt ℝ n (fun q => C q i) p) :
    ContDiffAt ℝ n (fun q => Matrix.detRowAlternating (C q)) p :=
  (columnDet ι).contDiffAt.comp p (contDiffAt_pi.mpr hC : ContDiffAt ℝ n C p)

variable {C : ℝ → ι → ι → ℝ} {V : ι → ι → ℝ} {t : ℝ}

theorem hasDerivAt_det_columns (hC : ∀ i, HasDerivAt (fun s => C s i) (V i) t) :
    HasDerivAt (fun s => Matrix.detRowAlternating (C s))
      (∑ i, Matrix.detRowAlternating (update (C t) i (V i))) t := by
  have h : HasDerivAt C V t := hasDerivAt_pi.mpr hC
  exact (((columnDet ι).hasFDerivAt (C t)).comp_hasDerivAt t h).congr_deriv
    ((columnDet ι).linearDeriv_apply (C t) V)

theorem hasDerivAt_det_columns_update {b : ℝ → ι → ℝ} {b' : ι → ℝ} (j : ι)
    (hC : ∀ i, i ≠ j → HasDerivAt (fun s => C s i) (V i) t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => Matrix.detRowAlternating (update (C s) j (b s)))
      (Matrix.detRowAlternating (update (C t) j b') +
        ∑ i ∈ Finset.univ.erase j,
          Matrix.detRowAlternating (update (update (C t) j (b t)) i (V i))) t := by
  have hu : ∀ i, HasDerivAt (fun s => update (C s) j (b s) i) (update V j b' i) t := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [update_self] using hb
    · simpa only [update_of_ne hi] using hC i hi
  refine (hasDerivAt_det_columns (C := fun s => update (C s) j (b s))
    (V := update V j b') hu).congr_deriv ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self, update_idem]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [update_of_ne (Finset.mem_erase.mp hi).1]

end Columns

variable {F : ℝ → (ι → ℝ) → ι → ℝ} {t : ℝ} {x : ι → ℝ} {p : ℝ × (ι → ℝ)}

theorem contDiffAt_det_spatialJacobian (hF : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => (spatialJacobian F q.1 q.2).det) p := by
  simp_rw [det_spatialJacobian_eq_columns]
  apply contDiffAt_det_columns
  exact contDiffAt_spatialPartial hF

theorem contDiffAt_det_spatial_fderiv (hF : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => (fderiv ℝ (F q.1) q.2).det) p := by
  simpa only [det_spatialJacobian] using contDiffAt_det_spatialJacobian hF

theorem contDiffAt_replacedDet (hF : ContDiffAt ℝ ∞ (uncurry F) p) (j : ι) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => replacedDet F q.1 q.2 j) p := by
  simp_rw [replacedDet_eq_columns]
  apply contDiffAt_det_columns
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [update_self] using contDiffAt_deriv_time hF
  · simpa only [update_of_ne hi] using contDiffAt_spatialPartial hF i

theorem hasDerivAt_det_spatial_fderiv (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    HasDerivAt (fun s => (fderiv ℝ (F s) x).det)
      (∑ j, Matrix.detRowAlternating (update (spatialPartial (F t) x) j
        (deriv (fun s => spatialPartial (F s) x j) t))) t := by
  simp_rw [← det_spatialJacobian, det_spatialJacobian_eq_columns]
  apply hasDerivAt_det_columns
  intro j
  have hd : DifferentiableAt ℝ (fun s => spatialPartial (F s) x j) t :=
    ((contDiffAt_spatialPartial hF j).differentiableAt (by simp)).comp t
      (hasFDerivAt_prodMk_left t x).differentiableAt
  exact hd.hasDerivAt

variable (F t x) in
def mixedColumnTerm (j i : ι) : ℝ :=
  Matrix.detRowAlternating
    (update (update (spatialPartial (F t) x) j (deriv (fun s => F s x) t)) i
      (spatialPartial (fun y => spatialPartial (F t) y i) x j))

theorem hasDerivAt_replacedDet_update (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) (j : ι) :
    HasDerivAt (fun u => replacedDet F t (update x j u) j)
      (Matrix.detRowAlternating (update (spatialPartial (F t) x) j
          (spatialPartial (fun y => deriv (fun s => F s y) t) x j)) +
        ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i) (x j) := by
  have hC (i : ι) : DifferentiableAt ℝ (fun y => spatialPartial (F t) y i) x :=
    ((contDiffAt_spatialPartial hF i).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hb : DifferentiableAt ℝ (fun y => deriv (fun s => F s y) t) x :=
    ((contDiffAt_deriv_time hF).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have h := hasDerivAt_det_columns_update
    (C := fun u => spatialPartial (F t) (update x j u))
    (V := fun i => spatialPartial (fun y => spatialPartial (F t) y i) x j)
    j (fun i _ => hasDerivAt_spatialPartial (hC i) j) (hasDerivAt_spatialPartial hb j)
  simpa only [replacedDet_eq_columns, mixedColumnTerm, update_eq_self] using h

theorem spatialPartial_replacedDet (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) (j : ι) :
    spatialPartial (fun y => replacedDet F t y j) x j =
      Matrix.detRowAlternating (update (spatialPartial (F t) x) j
        (spatialPartial (fun y => deriv (fun s => F s y) t) x j)) +
      ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i := by
  have hd : DifferentiableAt ℝ (fun y => replacedDet F t y j) x :=
    ((contDiffAt_replacedDet hF j).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  exact (hasDerivAt_spatialPartial hd j).unique (hasDerivAt_replacedDet_update hF j)

end DelaunayDirect.SaturatedPrice.SimultaneousValue
