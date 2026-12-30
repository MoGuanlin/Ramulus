module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueJacobian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ι → ℝ} {φ : (ι → ℝ) → ℝ} {t : ℝ} {x : ι → ℝ}

section Partials

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (ι → ℝ) → E} {g : E → V}
    {H : ℝ → (ι → ℝ) → E}

def spatialPartial (f : (ι → ℝ) → E) (x : ι → ℝ) (j : ι) : E :=
  fderiv ℝ f x (Pi.single j 1)

theorem hasDerivAt_spatialPartial (hf : DifferentiableAt ℝ f x) (j : ι) :
    HasDerivAt (fun u => f (update x j u)) (spatialPartial f x j) (x j) :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (x j) (hasDerivAt_update x j (x j))
    (update_eq_self j x).symm

omit [Fintype ι] in
theorem spatialPartial_comp (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (j : ι) :
    spatialPartial (g ∘ f) x j = fderiv ℝ g (f x) (spatialPartial f x j) := by
  rw [spatialPartial, fderiv_comp x hg hf]
  rfl

theorem spatialPartial_eq_fderiv_uncurry (h : DifferentiableAt ℝ (uncurry H) (t, x)) (j : ι) :
    spatialPartial (H t) x j = fderiv ℝ (uncurry H) (t, x) (0, Pi.single j 1) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    (Pi.single j 1)

theorem deriv_time_eq_fderiv_uncurry {H : ℝ → E → V} {x : E}
    (h : DifferentiableAt ℝ (uncurry H) (t, x)) :
    deriv (fun s => H s x) t = fderiv ℝ (uncurry H) (t, x) (1, 0) := by
  have ht := h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)
  exact ht.hasDerivAt.deriv

theorem contDiffAt_deriv_time {H : ℝ → E → V} {p : ℝ × E} (h : ContDiffAt ℝ ∞ (uncurry H) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => deriv (fun s => H s q.2) q.1) p := by
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun s => H s q.2) q.1) p := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × E => fun s => H s q.2)
      (g := Prod.fst) ?_ contDiffAt_fst (by simp)
    exact h.comp (p, p.1) (f := fun q : (ℝ × E) × ℝ => (q.2, q.1.2))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

end Partials

theorem contDiffAt_spatialPartial {p : ℝ × (ι → ℝ)}
    (h : ContDiffAt ℝ ∞ (uncurry F) p) (j : ι) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => spatialPartial (F q.1) q.2 j) p :=
  (contDiffAt_spatial_fderiv h).clm_apply contDiffAt_const

section Columns

variable (F t x)

def spatialJacobian : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (F t) x).toLinearMap

theorem spatialJacobian_apply (i j : ι) :
    spatialJacobian F t x i j = spatialPartial (F t) x j i :=
  LinearMap.toMatrix'_apply _ i j

theorem det_spatialJacobian :
    (spatialJacobian F t x).det = (fderiv ℝ (F t) x).det :=
  LinearMap.det_toMatrix' _

def replacedDet (j : ι) : ℝ :=
  ((spatialJacobian F t x).updateCol j (deriv (fun s => F s x) t)).det

theorem det_spatialJacobian_eq_columns :
    (spatialJacobian F t x).det = Matrix.detRowAlternating (spatialPartial (F t) x) :=
  (Matrix.det_transpose (spatialJacobian F t x)).symm

theorem replacedDet_eq_columns (j : ι) :
    replacedDet F t x j = Matrix.detRowAlternating
      (update (spatialPartial (F t) x) j (deriv (fun s => F s x) t)) := by
  rw [replacedDet, ← Matrix.det_transpose, ← Matrix.updateRow_transpose]
  rfl

theorem sum_replacedDet_smul :
    ∑ j, replacedDet F t x j • spatialPartial (F t) x j =
      (fderiv ℝ (F t) x).det • deriv (fun s => F s x) t := by
  rw [← det_spatialJacobian, ← Matrix.mulVec_cramer]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    Matrix.cramer_apply, spatialJacobian_apply, replacedDet, mul_comm]

end Columns

theorem sum_replacedDet_mul_spatialPartial (hF : DifferentiableAt ℝ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) :
    ∑ j, replacedDet F t x j * spatialPartial (φ ∘ F t) x j =
      (fderiv ℝ (F t) x).det * deriv (fun s => φ (F s x)) t := by
  have hx : DifferentiableAt ℝ (F t) x :=
    (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt
  have ht : DifferentiableAt ℝ (fun s => F s x) t :=
    (hF.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).differentiableAt
  have hd : deriv (fun s => φ (F s x)) t =
      fderiv ℝ φ (F t x) (deriv (fun s => F s x) t) :=
    (hφ.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  simp_rw [spatialPartial_comp hφ hx, hd]
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fderiv ℝ φ (F t x)) (sum_replacedDet_smul F t x)

end DelaunayDirect.SaturatedPrice.SimultaneousValue
