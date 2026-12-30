module

public import DelaunayDirect.WeakPrice.IntegratedErrors.LineInterpolation

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

namespace Grid

variable {n : ℕ}

def trilinear (F : Node n → ℝ) (P : Params) : ℝ :=
  lineInterp unitNode (fun i =>
    lineInterp labelNode (fun j =>
      lineInterp unitNode (fun h => F (i, j, h)) P.2.2) P.2.1) P.1

theorem continuous_trilinear (F : Node n → ℝ) : Continuous (trilinear F) := by
  unfold trilinear
  refine continuous_lineInterp_apply _ (fun i => ?_) continuous_fst
  refine continuous_lineInterp_apply _ (fun j => ?_) continuous_snd.fst
  exact (continuous_lineInterp _ _).comp continuous_snd.snd

def interpolatePair (r : ℝ) (g : Bool → ℝ) : ℝ := AffineMap.lineMap (g false) (g true) r

theorem interpolatePair_mem {s : Set ℝ} (hs : Convex ℝ s) {r : ℝ} (hr : r ∈ Icc 0 1)
    {g : Bool → ℝ} (hg : ∀ b, g b ∈ s) : interpolatePair r g ∈ s :=
  hs.lineMap_mem (hg false) (hg true) hr

theorem trilinear_eq_on_cell (F : Node n → ℝ) {C : Cell n} {P : Params} (hP : P ∈ cellBox C) :
    trilinear F P =
      interpolatePair (fraction unitNode C.1 P.1) fun a =>
        interpolatePair (fraction labelNode C.2.1 P.2.1) fun b =>
          interpolatePair (fraction unitNode C.2.2 P.2.2) fun d => F (corner C (a, b, d)) := by
  simp only [trilinear, lineInterp_eq_lineMap (strictMono_unitNode n) hP.1,
    lineInterp_eq_lineMap (strictMono_labelNode n) hP.2.1,
    lineInterp_eq_lineMap (strictMono_unitNode n) hP.2.2, interpolatePair, corner, endpoint]

theorem trilinear_mem_of_corner {F : Node n → ℝ} {C : Cell n} {P : Params}
    (hP : P ∈ cellBox C) {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ a, F (corner C a) ∈ s) :
    trilinear F P ∈ s := by
  rw [trilinear_eq_on_cell F hP]
  refine interpolatePair_mem hs (fraction_mem (strictMono_unitNode n) hP.1) fun a => ?_
  refine interpolatePair_mem hs (fraction_mem (strictMono_labelNode n) hP.2.1) fun b => ?_
  exact interpolatePair_mem hs (fraction_mem (strictMono_unitNode n) hP.2.2)
    fun d => hF (a, b, d)

theorem mem_unitNode_interval (hn : 0 < n) {y : ℝ} (hy : y ∈ Icc 0 1) :
    y ∈ Icc (unitNode (0 : Fin (n + 1))) (unitNode (Fin.last n)) := by
  rwa [unitNode_zero, unitNode_last hn]

theorem mem_labelNode_interval (hn : 0 < n) {y : ℝ} (hy : y ∈ Icc (-1) 1) :
    y ∈ Icc (labelNode (0 : Fin (n + 1))) (labelNode (Fin.last n)) := by
  rwa [labelNode_zero, labelNode_last hn]

variable {F : Node n → ℝ} {lo hi t k z : ℝ}

theorem trilinear_t_secants (hn : 0 < n) (hs : ∀ i j h, tSlope F i j h ∈ Icc lo hi)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    Secants (fun t => trilinear F (t, k, z)) 0 1 lo hi := by
  have hk' := mem_labelNode_interval hn hk
  have hz' := mem_unitNode_interval hn hz
  simp only [trilinear, lineInterp_comm hn (strictMono_labelNode n) hk' unitNode,
    lineInterp_comm hn (strictMono_unitNode n) hz' unitNode]
  refine secants_lineInterp_family hn (strictMono_labelNode n) hk' fun j => ?_
  refine secants_lineInterp_family hn (strictMono_unitNode n) hz' fun h => ?_
  simpa only [unitNode_zero, unitNode_last hn] using secants_lineInterp hn (strictMono_unitNode n)
    (g := fun i => F (i, j, h)) (lo := lo) (hi := hi) (fun i => hs i j h)

theorem trilinear_k_secants (hn : 0 < n) (hs : ∀ i j h, kSlope F i j h ∈ Icc lo hi)
    (ht : t ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    Secants (fun k => trilinear F (t, k, z)) (-1) 1 lo hi := by
  have hz' := mem_unitNode_interval hn hz
  simp only [trilinear, lineInterp_comm hn (strictMono_unitNode n) hz' labelNode]
  refine secants_lineInterp_family hn (strictMono_unitNode n) (mem_unitNode_interval hn ht)
    fun i => ?_
  refine secants_lineInterp_family hn (strictMono_unitNode n) hz' fun h => ?_
  simpa only [labelNode_zero, labelNode_last hn] using secants_lineInterp hn (strictMono_labelNode n)
    (g := fun j => F (i, j, h)) (lo := lo) (hi := hi) (fun j => hs i j h)

theorem trilinear_z_secants (hn : 0 < n) (hs : ∀ i j h, zSlope F i j h ∈ Icc lo hi)
    (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    Secants (fun z => trilinear F (t, k, z)) 0 1 lo hi := by
  unfold trilinear
  refine secants_lineInterp_family hn (strictMono_unitNode n) (mem_unitNode_interval hn ht)
    fun i => ?_
  refine secants_lineInterp_family hn (strictMono_labelNode n) (mem_labelNode_interval hn hk)
    fun j => ?_
  simpa only [unitNode_zero, unitNode_last hn] using secants_lineInterp hn (strictMono_unitNode n)
    (g := fun h => F (i, j, h)) (lo := lo) (hi := hi) (hs i j)

end Grid

open Grid

namespace NodalLaws

variable {n : ℕ} {F : Node n → ℝ} {V : ℝ}

theorem trilinear_reverse (hf : NodalLaws F V) (hn : 0 < n) {t k z : ℝ}
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    trilinear F (t, k, z) = k + trilinear F (t, -k, 1 - z) := by
  have hF : F = fun p => labelNode p.2.1 + F (p.1, p.2.1.rev, p.2.2.rev) :=
    funext fun p => hf.reverse p.1 p.2.1 p.2.2
  have hk' := mem_labelNode_interval hn hk
  have hr := lineInterp_reflect hn (strictMono_labelNode n) (d := 0)
    (fun j => by rw [zero_sub, labelNode_rev hn]) hk'
  simp only [zero_sub] at hr
  have hrz := lineInterp_reflect hn (strictMono_unitNode n) (unitNode_rev hn)
    (mem_unitNode_interval hn hz)
  conv_lhs => rw [hF]
  simp only [trilinear, lineInterp_add, lineInterp_const,
    lineInterp_self hn (strictMono_labelNode n) hk', hr, hrz]

theorem readingLaws (hf : NodalLaws F V) (hn : 0 < n) : ReadingLaws (trilinear F) V := by
  refine ⟨hf.price, ?_, ?_, fun _ _ _ hP => hf.trilinear_reverse hn hP.2.1 hP.2.2,
    fun _ _ => trilinear_k_secants hn hf.k_slope,
    fun _ _ => trilinear_z_secants hn hf.z_slope⟩
  · intro t k _ _
    have h0 (g : Fin (n + 1) → ℝ) : lineInterp unitNode g 0 = g 0 := by
      simpa only [unitNode_zero] using lineInterp_node (strictMono_unitNode n) g 0
    simp only [trilinear, h0, hf.left, lineInterp_const]
  · intro t k _ hk
    have h1 (g : Fin (n + 1) → ℝ) : lineInterp unitNode g 1 = g (Fin.last n) := by
      simpa only [unitNode_last hn] using lineInterp_node (strictMono_unitNode n) g (Fin.last n)
    simp only [trilinear, h1, hf.right, lineInterp_const,
      lineInterp_self hn (strictMono_labelNode n) (mem_labelNode_interval hn hk)]

end NodalLaws

namespace Trial

variable {m : ℕ}

def interpolant (p : Trial m) : Params → ℝ := trilinear p.values

theorem continuous_interpolant (p : Trial m) : Continuous p.interpolant :=
  continuous_trilinear p.values

theorem Feasible.readingLaws {p : Trial m} (hp : p.Feasible) : ReadingLaws p.interpolant p.V :=
  hp.toNodalLaws.readingLaws hp.grid_pos

end Trial

end DelaunayDirect.WeakPrice.IntegratedErrors
