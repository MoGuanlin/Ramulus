module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPathBasis
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinBoundary
import Mathlib.Basic.Complex.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open SimpleGraph
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def vertexDisplacement (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  D.normalizedVertex u v - D.develop v

@[simp] theorem vertexDisplacement_zero (v : D.boundary.Vertex) :
    D.vertexDisplacement 0 v = 0 := by
  rw [vertexDisplacement, D.normalizedVertex_zero, sub_self]

theorem analyticAt_vertexDisplacement (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.vertexDisplacement u v) 0 :=
  (D.analyticAt_normalizedVertex_apply v).fun_sub analyticAt_const

def dartVariation (u : Fin (n + 1) → ℂ) (d : D.boundary.H.Dart) : ℂ :=
  let z := D.develop d.snd - D.develop d.fst
  conj z / (‖z‖ : ℂ) * (D.vertexDisplacement u d.snd - D.vertexDisplacement u d.fst)

@[simp] theorem dartVariation_zero (d : D.boundary.H.Dart) :
    D.dartVariation 0 d = 0 := by
  simp [dartVariation]

theorem analyticAt_dartVariation (d : D.boundary.H.Dart) :
    AnalyticAt ℂ (fun u => D.dartVariation u d) 0 :=
  analyticAt_const.fun_mul ((D.analyticAt_vertexDisplacement d.snd).fun_sub
    (D.analyticAt_vertexDisplacement d.fst))

def edgeVariation (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) : ℂ :=
  D.dartVariation u (D.boundary.orient D.develop e)

@[simp] theorem edgeVariation_zero (e : D.boundary.H.edgeSet) :
    D.edgeVariation 0 e = 0 :=
  D.dartVariation_zero _

theorem analyticAt_edgeVariation (e : D.boundary.H.edgeSet) :
    AnalyticAt ℂ (fun u => D.edgeVariation u e) 0 :=
  D.analyticAt_dartVariation _

private theorem norm_add_projection {z : ℂ} (hz : 0 < ‖z‖) (w : ℂ) :
    ‖(‖z‖ : ℂ) + conj z / (‖z‖ : ℂ) * (w - z)‖ = ‖w‖ := by
  have h : conj z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  rw [mul_sub, h, add_sub_cancel, norm_mul, norm_div, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne', one_mul]

theorem norm_add_edgeVariation (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) :
    ‖(D.boundary.edgeLength D.develop e.val : ℂ) + D.edgeVariation u e‖ =
      D.boundary.edgeLength (D.normalizedVertex u) e.val := by
  let d := D.boundary.orient D.develop e
  have h (p : D.boundary.Vertex → ℂ) :
      D.boundary.edgeLength p e.val = ‖p d.snd - p d.fst‖ := by
    rw [← D.boundary.edge_orient D.develop e, Dart.edge, BoundaryLists.edgeLength_mk,
      dist_comm, dist_eq_norm]
  rw [h, h, edgeVariation, dartVariation, vertexDisplacement, vertexDisplacement,
    sub_sub_sub_comm]
  exact norm_add_projection ((D.edgeLength_pos e.property).trans_eq (h D.develop)) _

theorem re_edgeVariation_le (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) :
    (D.edgeVariation u e).re ≤ D.boundary.edgeLength (D.normalizedVertex u) e.val -
      D.boundary.edgeLength D.develop e.val := by
  rw [le_sub_iff_add_le', ← D.norm_add_edgeVariation u e]
  simpa only [Complex.add_re, Complex.ofReal_re] using
    Complex.re_le_norm ((D.boundary.edgeLength D.develop e.val : ℂ) + D.edgeVariation u e)

def weightedVariation (u : Fin (n + 1) → ℂ) : (D.boundary.H.edgeSet → ℝ) →ₗ[ℝ] ℂ :=
  Fintype.linearCombination ℝ (D.edgeVariation u)

theorem weightedVariation_apply (u : Fin (n + 1) → ℂ) (f : D.boundary.H.edgeSet → ℝ) :
    D.weightedVariation u f = ∑ e, f e • D.edgeVariation u e := rfl

@[simp] theorem weightedVariation_zero (f : D.boundary.H.edgeSet → ℝ) :
    D.weightedVariation 0 f = 0 := by
  simp [weightedVariation_apply]

theorem analyticAt_weightedVariation (f : D.boundary.H.edgeSet → ℝ) :
    AnalyticAt ℂ (fun u => D.weightedVariation u f) 0 := by
  simp only [weightedVariation_apply, Complex.real_smul]
  exact Finset.univ.analyticAt_fun_sum fun e _ =>
    analyticAt_const.fun_mul (D.analyticAt_edgeVariation e)

theorem re_weightedVariation_le (u : Fin (n + 1) → ℂ) {f : D.boundary.H.edgeSet → ℝ}
    (hf : 0 ≤ f) :
    (D.weightedVariation u f).re ≤
      (∑ e, f e * D.boundary.edgeLength (D.normalizedVertex u) e.val) -
        ∑ e, f e * D.boundary.edgeLength D.develop e.val := by
  rw [weightedVariation_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Complex.smul_re, smul_eq_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (D.re_edgeVariation_le u e) (hf e)

variable {x y : D.boundary.Vertex}

theorem re_weightedVariation_pathVector_le (u : Fin (n + 1) → ℂ) (P : D.boundary.H.Path x y) :
    (D.weightedVariation u (D.boundary.pathVector P)).re ≤
      D.boundary.walkLength (D.normalizedVertex u) P.val -
        D.boundary.walkLength D.develop P.val := by
  have hp : 0 ≤ D.boundary.pathVector P := by
    intro e
    rcases D.boundary.pathVector_zero_or_one P e with h | h <;> simp [h]
  simpa only [D.boundary.sum_pathVector_mul_edgeLength] using D.re_weightedVariation_le u hp

def perimeterVariation (u : Fin (n + 1) → ℂ) : ℂ :=
  ∑ v, D.edgeVariation u ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

@[simp] theorem perimeterVariation_zero : D.perimeterVariation 0 = 0 := by
  simp [perimeterVariation]

theorem analyticAt_perimeterVariation : AnalyticAt ℂ D.perimeterVariation 0 :=
  Finset.univ.analyticAt_fun_sum fun v _ =>
    D.analyticAt_edgeVariation ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

theorem re_perimeterVariation_le (u : Fin (n + 1) → ℂ) :
    (D.perimeterVariation u).re ≤
      (∑ v, D.boundary.edgeLength (D.normalizedVertex u) (D.boundary.boundarySide v)) -
        D.perimeter := by
  rw [perimeterVariation, Complex.re_sum, perimeter, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ =>
    D.re_edgeVariation_le u ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
