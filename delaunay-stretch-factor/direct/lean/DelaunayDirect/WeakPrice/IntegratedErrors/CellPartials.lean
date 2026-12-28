module

public import DelaunayDirect.WeakPrice.IntegratedErrors.AveragedPartials

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

namespace Grid

variable {n : ℕ}

theorem interior_cellBox (C : Cell n) :
    interior (cellBox C) =
      Ioo (unitNode C.1.castSucc) (unitNode C.1.succ) ×ˢ
        Ioo (labelNode C.2.1.castSucc) (labelNode C.2.1.succ) ×ˢ
        Ioo (unitNode C.2.2.castSucc) (unitNode C.2.2.succ) := by
  simp only [cellBox, interior_prod_eq, interior_Icc]

theorem forwardSlope_lineInterp (x y : Fin (n + 1) → ℝ)
    (g : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) (u : ℝ) :
    forwardSlope x (fun a => lineInterp y (g a) u) i =
      lineInterp y (fun b => forwardSlope x (fun a => g a b) i) u := by
  simp only [forwardSlope, div_eq_inv_mul, lineInterp_mul, lineInterp_sub]

theorem lineInterp_mem_of_endpoint {x g : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {i : Fin n} {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ))
    {s : Set ℝ} (hs : Convex ℝ s) (hg : ∀ b, g (endpoint i b) ∈ s) :
    lineInterp x g u ∈ s := by
  rw [lineInterp_eq_lineMap hx hu]
  exact hs.lineMap_mem (hg false) (hg true) (fraction_mem hx hu)

variable (F : Node n → ℝ)

theorem trilinear_t_affine (k z : ℝ) (i : Fin n) :
    AffineOnEdge unitNode i (fun t => trilinear F (t, k, z)) := by
  intro t ht
  simp only [trilinear, lineInterp_eq_lineMap (strictMono_unitNode n) ht,
    lineInterp_node (strictMono_unitNode n)]

theorem dt_trilinear {i : Fin n} {t : ℝ} (k z : ℝ)
    (ht : t ∈ Ioo (unitNode i.castSucc) (unitNode i.succ)) :
    dt (trilinear F) (t, k, z) =
      lineInterp labelNode (fun j => lineInterp unitNode (fun h => tSlope F i j h) z) k := by
  refine ((trilinear_t_affine F k z i).lineDeriv_eq
    (unitNode_mem i.pos _).1 (unitNode_mem i.pos _).2 ht).trans ?_
  simp only [Function.comp_def, trilinear, lineInterp_node (strictMono_unitNode n),
    forwardSlope_lineInterp, tSlope]

theorem dk_trilinear {j : Fin n} {k : ℝ} (t z : ℝ)
    (hk : k ∈ Ioo (labelNode j.castSucc) (labelNode j.succ)) :
    dk (trilinear F) (t, k, z) =
      lineInterp unitNode (fun i => lineInterp unitNode (fun h => kSlope F i j h) z) t := by
  rw [(trilinear_transverseBilinear F).dk_eq_forwardSlope t z hk]
  simp only [trilinear, lineInterp_node (strictMono_labelNode n),
    forwardSlope_lineInterp, kSlope]

theorem dz_trilinear {h : Fin n} {z : ℝ} (t k : ℝ)
    (hz : z ∈ Ioo (unitNode h.castSucc) (unitNode h.succ)) :
    dz (trilinear F) (t, k, z) =
      lineInterp unitNode (fun i => lineInterp labelNode (fun j => zSlope F i j h) k) t := by
  rw [(trilinear_transverseBilinear F).dz_eq_forwardSlope t k hz]
  simp only [trilinear, lineInterp_node (strictMono_unitNode n),
    forwardSlope_lineInterp, zSlope]

variable {F} {C : Cell n} {P : Params} {s : Set ℝ}

theorem dt_trilinear_mem_of_cellT (hP : P ∈ interior (cellBox C))
    (hs : Convex ℝ s) (hT : ∀ b, cellT F C b ∈ s) :
    dt (trilinear F) P ∈ s := by
  have hc := interior_subset hP
  rw [interior_cellBox] at hP
  rw [dt_trilinear F P.2.1 P.2.2 hP.1]
  refine lineInterp_mem_of_endpoint (strictMono_labelNode n) hc.2.1 hs fun b => ?_
  exact lineInterp_mem_of_endpoint (strictMono_unitNode n) hc.2.2 hs fun d => hT (b, d)

theorem dk_trilinear_mem_of_cellK (hP : P ∈ interior (cellBox C))
    (hs : Convex ℝ s) (hK : ∀ b, cellK F C b ∈ s) :
    dk (trilinear F) P ∈ s := by
  have hc := interior_subset hP
  rw [interior_cellBox] at hP
  rw [dk_trilinear F P.1 P.2.2 hP.2.1]
  refine lineInterp_mem_of_endpoint (strictMono_unitNode n) hc.1 hs fun a => ?_
  exact lineInterp_mem_of_endpoint (strictMono_unitNode n) hc.2.2 hs fun d => hK (a, d)

theorem dz_trilinear_mem_of_cellZ (hP : P ∈ interior (cellBox C))
    (hs : Convex ℝ s) (hZ : ∀ b, cellZ F C b ∈ s) :
    dz (trilinear F) P ∈ s := by
  have hc := interior_subset hP
  rw [interior_cellBox] at hP
  rw [dz_trilinear F P.1 P.2.1 hP.2.2]
  refine lineInterp_mem_of_endpoint (strictMono_unitNode n) hc.1 hs fun a => ?_
  exact lineInterp_mem_of_endpoint (strictMono_labelNode n) hc.2.1 hs fun b => hZ (a, b)

def cellMaxT (F : Node n → ℝ) (C : Cell n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun b => |cellT F C b|

theorem abs_cellT_le_cellMaxT (F : Node n → ℝ) (C : Cell n) (b : EdgeChoice) :
    |cellT F C b| ≤ cellMaxT F C :=
  Finset.le_sup' (fun d => |cellT F C d|) (Finset.mem_univ b)

theorem cellMaxT_nonneg (F : Node n → ℝ) (C : Cell n) : 0 ≤ cellMaxT F C :=
  (abs_nonneg _).trans (abs_cellT_le_cellMaxT F C (false, false))

theorem cellMaxT_le_iff {R : ℝ} :
    cellMaxT F C ≤ R ↔ ∀ b, |cellT F C b| ≤ R := by
  simp only [cellMaxT, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem cellMaxT_le_sum_abs_cellT (F : Node n → ℝ) (C : Cell n) :
    cellMaxT F C ≤ ∑ b, |cellT F C b| :=
  cellMaxT_le_iff.mpr fun b =>
    Finset.single_le_sum (fun d _ => abs_nonneg (cellT F C d)) (Finset.mem_univ b)

theorem abs_dt_trilinear_le_cellMaxT (F : Node n → ℝ) (hP : P ∈ interior (cellBox C)) :
    |dt (trilinear F) P| ≤ cellMaxT F C :=
  abs_le.mpr (dt_trilinear_mem_of_cellT hP (convex_Icc _ _)
    fun b => abs_le.mp (abs_cellT_le_cellMaxT F C b))

end Grid

open Grid

namespace Trial

variable {m : ℕ} {p : Trial m} {C : Cell (m ^ 2)} {P : Params}

theorem abs_dt_interpolant_le_cellMaxT (p : Trial m) (hP : P ∈ interior (cellBox C)) :
    |dt p.interpolant P| ≤ cellMaxT p.values C :=
  abs_dt_trilinear_le_cellMaxT p.values hP

theorem Feasible.M_interpolant_le_monoSlack (hp : p.Feasible)
    (hP : P ∈ interior (cellBox C)) : M p.interpolant P ≤ p.monoSlack C := by
  refine max_le (neg_le.mpr ?_) (hp.monoSlack_nonneg C)
  exact dt_trilinear_mem_of_cellT hP (convex_Ici (-p.monoSlack C))
    fun b => neg_le.mp (hp.neg_t_le C b)

end Trial

end DelaunayDirect.WeakPrice.IntegratedErrors
