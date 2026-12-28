module

public import DelaunayDirect.WeakPrice.IntegratedErrors.CellPartials
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

theorem H_affine_combination (v : ℝ × ℝ) (R : Params) (V : ℝ)
    {F₁ T₁ K₁ Z₁ F₂ T₂ K₂ Z₂ a b : ℝ} (hab : a + b = 1) :
    H v R (a * F₁ + b * F₂) (a * T₁ + b * T₂) (a * K₁ + b * K₂) (a * Z₁ + b * Z₂) V =
      a * H v R F₁ T₁ K₁ Z₁ V + b * H v R F₂ T₂ K₂ Z₂ V := by
  unfold H angular
  linear_combination l R.1 * R.2.2 * V * hab

theorem convex_H_le (v : ℝ × ℝ) (R : Params) (V s : ℝ) :
    Convex ℝ {q : ℝ × ℝ × ℝ × ℝ | H v R q.1 q.2.1 q.2.2.1 q.2.2.2 V ≤ s} := by
  refine convex_iff_add_mem.mpr ?_
  rintro ⟨F₁, T₁, K₁, Z₁⟩ h₁ ⟨F₂, T₂, K₂, Z₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rw [H_affine_combination v R V hab]
  exact (convex_Iic s) h₁ h₂ ha hb hab

namespace Grid

variable {n : ℕ} {G : Node n → ℝ} {C : Cell n} {P : Params}

def cellData (G : Node n → ℝ) (C : Cell n) : Set (ℝ × ℝ × ℝ × ℝ) :=
  range (fun a => G (corner C a)) ×ˢ
    range (cellT G C) ×ˢ range (cellK G C) ×ˢ range (cellZ G C)

theorem convexHull_cellData_subset_iff {S : Set (ℝ × ℝ × ℝ × ℝ)} (hS : Convex ℝ S) :
    convexHull ℝ (cellData G C) ⊆ S ↔
      ∀ a b d e, (G (corner C a), cellT G C b, cellK G C d, cellZ G C e) ∈ S := by
  rw [hS.convexHull_subset_iff]
  simp only [cellData, prod_subset_iff, forall_prod_set, forall_mem_range]

theorem H_le_on_convexHull_cellData_iff {v : ℝ × ℝ} {R : Params} {V s : ℝ} :
    (∀ q ∈ convexHull ℝ (cellData G C), H v R q.1 q.2.1 q.2.2.1 q.2.2.2 V ≤ s) ↔
      ∀ a b d e, H v R (G (corner C a)) (cellT G C b) (cellK G C d) (cellZ G C e) V ≤ s :=
  convexHull_cellData_subset_iff (convex_H_le v R V s)

theorem trilinear_mem_convexHull_corner (G : Node n → ℝ) (hP : P ∈ cellBox C) :
    trilinear G P ∈ convexHull ℝ (range fun a => G (corner C a)) :=
  trilinear_mem_of_corner hP (convex_convexHull _ _) fun a =>
    subset_convexHull _ _ (mem_range_self a)

theorem dt_trilinear_mem_convexHull_cellT (G : Node n → ℝ)
    (hP : P ∈ interior (cellBox C)) :
    dt (trilinear G) P ∈ convexHull ℝ (range (cellT G C)) :=
  dt_trilinear_mem_of_cellT hP (convex_convexHull _ _) fun b =>
    subset_convexHull _ _ (mem_range_self b)

theorem dk_trilinear_mem_convexHull_cellK (G : Node n → ℝ)
    (hP : P ∈ interior (cellBox C)) :
    dk (trilinear G) P ∈ convexHull ℝ (range (cellK G C)) :=
  dk_trilinear_mem_of_cellK hP (convex_convexHull _ _) fun d =>
    subset_convexHull _ _ (mem_range_self d)

theorem dz_trilinear_mem_convexHull_cellZ (G : Node n → ℝ)
    (hP : P ∈ interior (cellBox C)) :
    dz (trilinear G) P ∈ convexHull ℝ (range (cellZ G C)) :=
  dz_trilinear_mem_of_cellZ hP (convex_convexHull _ _) fun e =>
    subset_convexHull _ _ (mem_range_self e)

theorem trilinear_data_mem_convexHull_cellData (G : Node n → ℝ)
    (hP : P ∈ interior (cellBox C)) :
    (trilinear G P, dt (trilinear G) P, dk (trilinear G) P, dz (trilinear G) P) ∈
      convexHull ℝ (cellData G C) :=
  mk_mem_convexHull_prod (trilinear_mem_convexHull_corner G (interior_subset hP))
    (mk_mem_convexHull_prod (dt_trilinear_mem_convexHull_cellT G hP)
      (mk_mem_convexHull_prod (dk_trilinear_mem_convexHull_cellK G hP)
        (dz_trilinear_mem_convexHull_cellZ G hP)))

theorem H_trilinear_le_of_cell_tests {v : ℝ × ℝ} {R : Params} {V s : ℝ}
    (hP : P ∈ interior (cellBox C))
    (htest : ∀ a b d e,
      H v R (G (corner C a)) (cellT G C b) (cellK G C d) (cellZ G C e) V ≤ s) :
    H v R (trilinear G P) (dt (trilinear G) P) (dk (trilinear G) P) (dz (trilinear G) P) V ≤ s :=
  H_le_on_convexHull_cellData_iff.mpr htest _ (trilinear_data_mem_convexHull_cellData G hP)

end Grid

open Grid

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m} {C : Cell (m ^ 2)} {P : Params}

theorem H_interpolant_cellCenter_le (hp : p.Feasible) (hP : P ∈ interior (cellBox C))
    (r : Fin (2 * m ^ 2 + 1)) :
    H (sampleDirection r) (cellCenter C) (p.interpolant P)
      (dt p.interpolant P) (dk p.interpolant P) (dz p.interpolant P) p.V ≤ p.s C :=
  H_trilinear_le_of_cell_tests (G := p.values) hP fun a b d e => hp.test C a b d e r

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
