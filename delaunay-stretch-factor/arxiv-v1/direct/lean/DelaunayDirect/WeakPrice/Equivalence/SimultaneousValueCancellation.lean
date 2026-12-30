module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueDeterminant
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Alternating.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} {x : ι → ℝ}

section MixedPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → (ι → ℝ) → E}

omit [DecidableEq ι] in
private theorem hasFDerivAt_jointColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x))
    (v : ℝ × (ι → ℝ)) {c : ℝ × (ι → ℝ) → E}
    (hc : ∀ s y, DifferentiableAt ℝ (uncurry H) (s, y) →
      c (s, y) = fderiv ℝ (uncurry H) (s, y) v) :
    HasFDerivAt c ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip v) (t, x) := by
  have hd := (hH.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have he := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp (t, x) hd.hasFDerivAt
  apply he.congr_of_eventuallyEq
  exact (hH.eventually (by simp)).mono fun q hq => hc q.1 q.2 (hq.differentiableAt two_ne_zero)

omit [DecidableEq ι] in
theorem hasFDerivAt_timeColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) :
    HasFDerivAt (fun q : ℝ × (ι → ℝ) => deriv (fun s => H s q.2) q.1)
      ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip (1, 0)) (t, x) :=
  hasFDerivAt_jointColumn hH (1, 0) fun _ _ h => deriv_time_eq_fderiv_uncurry h

theorem hasFDerivAt_spatialColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (i : ι) :
    HasFDerivAt (fun q : ℝ × (ι → ℝ) => spatialPartial (H q.1) q.2 i)
      ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip (0, Pi.single i 1)) (t, x) :=
  hasFDerivAt_jointColumn hH (0, Pi.single i 1) fun _ _ h =>
    spatialPartial_eq_fderiv_uncurry h i

theorem spatialPartial_deriv_time (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (j : ι) :
    spatialPartial (fun y => deriv (fun s => H s y) t) x j =
      deriv (fun s => spatialPartial (H s) x j) t := by
  have ht := (hasFDerivAt_timeColumn hH).comp x (hasFDerivAt_prodMk_right t x)
  have hj := (hasFDerivAt_spatialColumn hH j).comp t (hasFDerivAt_prodMk_left t x)
  calc
    _ = fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (0, Pi.single j 1) (1, 0) :=
      DFunLike.congr_fun ht.fderiv (Pi.single j 1)
    _ = fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (1, 0) (0, Pi.single j 1) :=
      (hH.isSymmSndFDerivAt (by simp)).eq _ _
    _ = _ := hj.hasDerivAt.deriv.symm

theorem spatialPartial_comm (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (i j : ι) :
    spatialPartial (fun y => spatialPartial (H t) y i) x j =
      spatialPartial (fun y => spatialPartial (H t) y j) x i := by
  have h (a b : ι) : spatialPartial (fun y => spatialPartial (H t) y a) x b =
      fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (0, Pi.single b 1) (0, Pi.single a 1) :=
    DFunLike.congr_fun
      ((hasFDerivAt_spatialColumn hH a).comp x (hasFDerivAt_prodMk_right t x)).fderiv
      (Pi.single b 1)
  rw [h i j, h j i]
  exact (hH.isSymmSndFDerivAt (by simp)).eq _ _

end MixedPartials

variable {F : ℝ → (ι → ℝ) → ι → ℝ} {i j : ι}

theorem det_columns_update_swap (C : ι → ι → ℝ) (u v : ι → ℝ) (hij : i ≠ j) :
    Matrix.detRowAlternating (update (update C j u) i v) =
      -Matrix.detRowAlternating (update (update C i u) j v) := by
  have hs : update (update C i u) j v ∘ Equiv.swap i j = update (update C j u) i v := by
    rw [Equiv.comp_swap_eq_update, update_of_ne hij, update_self, update_self,
      update_idem, update_comm hij u u C, update_idem]
  rw [← hs]
  exact (Matrix.detRowAlternating (R := ℝ)).map_swap _ hij

theorem mixedColumnTerm_swap (hF : ContDiffAt ℝ 2 (uncurry F) (t, x)) (hij : i ≠ j) :
    mixedColumnTerm F t x j i = -mixedColumnTerm F t x i j := by
  unfold mixedColumnTerm
  rw [spatialPartial_comm hF i j]
  exact det_columns_update_swap _ _ _ hij

theorem sum_mixedColumnTerm_eq_zero (hF : ContDiffAt ℝ 2 (uncurry F) (t, x)) :
    ∑ j, ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i = 0 := by
  apply self_eq_neg.mp
  calc
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, mixedColumnTerm F t x j i :=
      Finset.sum_comm' fun j i => by simp [ne_comm]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, -mixedColumnTerm F t x i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      exact mixedColumnTerm_swap hF (Finset.mem_erase.mp hj).1.symm
    _ = _ := by simp only [Finset.sum_neg_distrib]

theorem hasDerivAt_det_spatial_fderiv_sum (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    HasDerivAt (fun s => (fderiv ℝ (F s) x).det)
      (∑ j, spatialPartial (fun y => replacedDet F t y j) x j) t := by
  have h₂ : ContDiffAt ℝ 2 (uncurry F) (t, x) := hF.of_le (by simp)
  refine (hasDerivAt_det_spatial_fderiv hF).congr_deriv ?_
  simp_rw [spatialPartial_replacedDet hF, spatialPartial_deriv_time h₂]
  rw [Finset.sum_add_distrib, sum_mixedColumnTerm_eq_zero h₂, add_zero]

end DelaunayDirect.SaturatedPrice.SimultaneousValue
