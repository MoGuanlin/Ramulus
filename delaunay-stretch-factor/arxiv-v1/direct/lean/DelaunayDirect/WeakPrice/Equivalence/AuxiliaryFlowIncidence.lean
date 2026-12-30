module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryShortestOrientation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Matrix Module SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

def flowIncidence : Matrix B.Vertex B.H.edgeSet ℝ :=
  Matrix.of fun x e =>
    (if x = (B.orient p e).fst then 1 else 0) - (if x = (B.orient p e).snd then 1 else 0)

@[simp] theorem flowIncidence_fst (e : B.H.edgeSet) :
    B.flowIncidence p (B.orient p e).fst e = 1 := by
  simp [flowIncidence]

@[simp] theorem flowIncidence_snd (e : B.H.edgeSet) :
    B.flowIncidence p (B.orient p e).snd e = -1 := by
  simp [flowIncidence]

theorem flowIncidence_col (e : B.H.edgeSet) :
    (B.flowIncidence p).col e =
      Pi.single (B.orient p e).fst 1 - Pi.single (B.orient p e).snd 1 := by
  funext x
  simp [Matrix.col, flowIncidence, Pi.single_apply]

abbrev netOutflow : (B.H.edgeSet → ℝ) →ₗ[ℝ] (B.Vertex → ℝ) :=
  (B.flowIncidence p).mulVecLin

theorem netOutflow_single (e : B.H.edgeSet) :
    B.netOutflow p (Pi.single e 1) =
      Pi.single (B.orient p e).fst 1 - Pi.single (B.orient p e).snd 1 := by
  rw [netOutflow, mulVecLin_apply, mulVec_single_one, flowIncidence_col]

theorem transpose_flowIncidence_mulVec (h : B.Vertex → ℝ) (e : B.H.edgeSet) :
    ((B.flowIncidence p)ᵀ *ᵥ h) e = h (B.orient p e).fst - h (B.orient p e).snd := by
  rw [mulVec_apply, row_transpose, flowIncidence_col, sub_dotProduct,
    single_one_dotProduct, single_one_dotProduct]

theorem transpose_flowIncidence_mulVec_eq_zero_iff (h : B.Vertex → ℝ) :
    (B.flowIncidence p)ᵀ *ᵥ h = 0 ↔ ∀ ⦃x y⦄, B.H.Adj x y → h x = h y := by
  simp only [funext_iff, transpose_flowIncidence_mulVec, Pi.zero_apply, sub_eq_zero]
  constructor
  · intro he x y hxy
    let e : B.H.edgeSet := ⟨s(x, y), hxy⟩
    have hval := he e
    rcases Sym2.eq_iff.mp (B.edge_orient p e) with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hx, hy] at hval
      exact hval
    · rw [hy, hx] at hval
      exact hval.symm
  · exact fun ha e => ha (B.orient p e).adj

theorem mem_ker_transpose_flowIncidence_iff (h : B.Vertex → ℝ) :
    h ∈ LinearMap.ker (B.flowIncidence p)ᵀ.mulVecLin ↔ ∀ x y, h x = h y := by
  rw [LinearMap.mem_ker, mulVecLin_apply, transpose_flowIncidence_mulVec_eq_zero_iff]
  constructor
  · intro ha x y
    obtain ⟨w⟩ := B.connected x y
    induction w with
    | nil => rfl
    | cons hxy _ ih => exact (ha hxy).trans ih
  · exact fun h _ _ _ => h _ _

theorem ker_transpose_flowIncidence :
    LinearMap.ker (B.flowIncidence p)ᵀ.mulVecLin = ℝ ∙ (1 : B.Vertex → ℝ) := by
  ext h
  rw [mem_ker_transpose_flowIncidence_iff, Submodule.mem_span_singleton]
  constructor
  · intro hc
    exact ⟨h B.source, funext fun x => by simp [hc B.source x]⟩
  · rintro ⟨c, rfl⟩ x y
    simp

theorem rank_flowIncidence_add_one : (B.flowIncidence p).rank + 1 = B.L + B.U := by
  have h := (B.flowIncidence p)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, rank_transpose, ker_transpose_flowIncidence,
    finrank_span_singleton one_ne_zero, finrank_pi, Fintype.card_fin] at h
  exact h

theorem sum_netOutflow (f : B.H.edgeSet → ℝ) : ∑ x, B.netOutflow p f x = 0 := by
  have h : (B.flowIncidence p)ᵀ *ᵥ (1 : B.Vertex → ℝ) = 0 :=
    (B.transpose_flowIncidence_mulVec_eq_zero_iff p _).mpr fun _ _ _ => rfl
  rw [← one_dotProduct, netOutflow, mulVecLin_apply, ← dotProduct_transpose_mulVec,
    h, dotProduct_zero]

theorem mem_range_netOutflow_iff (b : B.Vertex → ℝ) :
    b ∈ LinearMap.range (B.netOutflow p) ↔ ∑ x, b x = 0 := by
  let σ := dotProductEquiv ℝ B.Vertex 1
  have hσ : σ ≠ 0 := (dotProductEquiv ℝ B.Vertex).map_ne_zero_iff.mpr one_ne_zero
  have hs (v : B.Vertex → ℝ) : σ v = ∑ x, v x := one_dotProduct v
  have hr : LinearMap.range (B.netOutflow p) = LinearMap.ker σ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker, hs, sum_netOutflow]
    · apply Nat.add_right_cancel (m := 1)
      rw [Dual.finrank_ker_add_one_of_ne_zero hσ, finrank_pi, Fintype.card_fin,
        netOutflow, finrank_range_mulVecLin, rank_flowIncidence_add_one]
  rw [hr, LinearMap.mem_ker, hs]

def circulations : Submodule ℝ (B.H.edgeSet → ℝ) := LinearMap.ker (B.netOutflow p)

theorem finrank_circulations (hs : n = 0 → 3 ≤ B.L + B.U) :
    finrank ℝ (B.circulations p) = n + 1 := by
  have h := (B.netOutflow p).finrank_range_add_finrank_ker
  rw [← circulations, netOutflow, finrank_range_mulVecLin, finrank_pi,
    SimpleGraph.card_edgeSet, edgeFinset_H, card_edges _ hs] at h
  rw [add_comm n 1, ← Nat.add_left_cancel_iff (n := (B.flowIncidence p).rank),
    h, ← add_assoc, rank_flowIncidence_add_one]

end BoundaryLists

end DelaunayDirect.SaturatedPrice
