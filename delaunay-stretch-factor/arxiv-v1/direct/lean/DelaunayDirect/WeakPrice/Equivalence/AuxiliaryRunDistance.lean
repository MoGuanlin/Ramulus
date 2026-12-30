module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDistance
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunTraversal
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.BoundaryLists

variable {n : ℕ} {B C : BoundaryLists n} {p : B.Vertex → ℂ} {q : C.Vertex → ℂ}

theorem exists_runLabel {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a b : ℝ} (hab : |a - b| ≤ ∑ i, w i) :
    ∃ f : Fin (k + 1) → ℝ, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, |f i.castSucc - f i.succ| ≤ w i := by
  have hlast : Fin.partialSum w (Fin.last k) = ∑ i, w i := by
    rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]
  obtain ⟨ha, hb⟩ := abs_sub_le_iff.mp hab
  refine ⟨fun j => min (a + Fin.partialSum w j) (b + (∑ i, w i) - Fin.partialSum w j),
    ?_, ?_, fun i => ?_⟩
  all_goals dsimp only
  · rw [Fin.partialSum_zero, add_zero, sub_zero, min_eq_left (sub_le_iff_le_add'.mp ha)]
  · rw [hlast, add_sub_cancel_right, min_eq_right (sub_le_iff_le_add'.mp hb)]
  · rw [Fin.partialSum_succ]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_of_nonneg (hw i)]
    · rw [sub_sub_sub_cancel_left, add_sub_cancel_left, abs_of_nonneg (hw i)]

variable {h : B.Vertex → ℝ}

theorem SideAdmissible.neg (hh : B.SideAdmissible p h) : B.SideAdmissible p (-h) := by
  intro x y e
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hh e

theorem SideAdmissible.abs_sub_le_lowerRunLength (hh : B.SideAdmissible p h)
    (i : Fin (n + 1)) :
    |h (B.lowerCut i.castSucc) - h (B.lowerCut i.succ)| ≤ B.lowerRunLength p i := by
  refine abs_sub_le_iff.mpr ⟨?_, hh.sub_le_lowerRunLength i⟩
  simpa only [Pi.neg_apply, neg_sub_neg] using hh.neg.sub_le_lowerRunLength i

theorem SideAdmissible.abs_sub_le_upperRunLength (hh : B.SideAdmissible p h)
    (i : Fin (n + 1)) :
    |h (B.upperCut i.castSucc) - h (B.upperCut i.succ)| ≤ B.upperRunLength p i := by
  refine abs_sub_le_iff.mpr ⟨?_, hh.sub_le_upperRunLength i⟩
  simpa only [Pi.neg_apply, neg_sub_neg] using hh.neg.sub_le_upperRunLength i

theorem sideAdmissible_iff_runs (B : BoundaryLists n) (p : B.Vertex → ℂ) (h : B.Vertex → ℝ) :
    B.SideAdmissible p h ↔
      (∀ i (x : Fin (B.lowerSteps i)),
        |h (B.lowerRunVertex i x.castSucc) - h (B.lowerRunVertex i x.succ)| ≤
          B.edgeLength p (B.lowerRunEdge i x)) ∧
      (∀ i (y : Fin (B.upperSteps i)),
        |h (B.upperRunVertex i y.castSucc) - h (B.upperRunVertex i y.succ)| ≤
          B.edgeLength p (B.upperRunEdge i y)) ∧
      ∀ j, |h (B.joinLower j) - h (B.joinUpper j)| ≤ B.edgeLength p (B.joiningSide j) := by
  constructor
  · exact fun hh => ⟨fun i x => hh (B.adj_lower_run i x), fun i y => hh (B.adj_upper_run i y),
      fun j => hh (B.adj_join j)⟩
  · intro hs x y e
    let diff : Sym2 B.Vertex → ℝ :=
      Sym2.lift ⟨fun v w => |h v - h w|, fun _ _ => abs_sub_comm _ _⟩
    exact (B.forall_edges_iff (fun z => diff z ≤ B.edgeLength p z)).mpr hs
      s(x, y) ((B.adj_iff x y).mp e)

structure CutAdmissible (B : BoundaryLists n) (p : B.Vertex → ℂ)
    (l u : Fin (n + 2) → ℝ) : Prop where
  source : l 0 = u 0
  target : l (Fin.last _) = u (Fin.last _)
  lower : ∀ i : Fin (n + 1), |l i.castSucc - l i.succ| ≤ B.lowerRunLength p i
  upper : ∀ i : Fin (n + 1), |u i.castSucc - u i.succ| ≤ B.upperRunLength p i
  join : ∀ j : Fin n, |l j.castSucc.succ - u j.castSucc.succ| ≤ B.edgeLength p (B.joiningSide j)

theorem SideAdmissible.cutAdmissible (hh : B.SideAdmissible p h) :
    B.CutAdmissible p (h ∘ B.lowerCut) (h ∘ B.upperCut) :=
  ⟨by simp, by simp, hh.abs_sub_le_lowerRunLength, hh.abs_sub_le_upperRunLength,
    fun j => hh (B.adj_join j)⟩

variable {l u : Fin (n + 2) → ℝ}

theorem CutAdmissible.exists_extension (hc : B.CutAdmissible p l u) :
    ∃ f, B.SideAdmissible p f ∧ f ∘ B.lowerCut = l ∧ f ∘ B.upperCut = u := by
  choose L L₀ L₁ hL using fun i => exists_runLabel
    (fun x => B.edgeLength p (B.lowerRunEdge i x)) (fun _ => B.edgeLength_nonneg p _) (hc.lower i)
  choose U U₀ U₁ hU using fun i => exists_runLabel
    (fun y => B.edgeLength p (B.upperRunEdge i y)) (fun _ => B.edgeLength_nonneg p _) (hc.upper i)
  have glue := (B.compatible_runs_iff_existsUnique L U).mp
    ⟨fun i j hij => by rw [L₁, L₀, hij], fun i j hij => by rw [U₁, U₀, hij],
      by rw [L₀, U₀, Fin.castSucc_zero, hc.source], by rw [L₁, U₁, Fin.succ_last, hc.target]⟩
  obtain ⟨f, ⟨fl, fu⟩, _⟩ := glue
  change ∀ i x, f (B.lowerRunVertex i x) = L i x at fl
  change ∀ i y, f (B.upperRunVertex i y) = U i y at fu
  have hl : f ∘ B.lowerCut = l := by
    funext a
    cases a using Fin.cases with
    | zero => simpa only [Function.comp_apply, lowerRunVertex_zero, Fin.castSucc_zero]
        using (fl 0 0).trans (L₀ 0)
    | succ i => simpa only [Function.comp_apply, lowerRunVertex_last]
        using (fl i (Fin.last _)).trans (L₁ i)
  have hu : f ∘ B.upperCut = u := by
    funext a
    cases a using Fin.cases with
    | zero => simpa only [Function.comp_apply, upperRunVertex_zero, Fin.castSucc_zero]
        using (fu 0 0).trans (U₀ 0)
    | succ i => simpa only [Function.comp_apply, upperRunVertex_last]
        using (fu i (Fin.last _)).trans (U₁ i)
  refine ⟨f, (B.sideAdmissible_iff_runs p f).mpr ⟨?_, ?_, ?_⟩, hl, hu⟩
  · intro i x
    rw [fl, fl]
    exact hL i x
  · intro i y
    rw [fu, fu]
    exact hU i y
  · intro j
    rw [← hl, ← hu] at hc
    exact hc.join j

theorem terminalDistance_isGreatest_cutLabels (B : BoundaryLists n) (p : B.Vertex → ℂ) :
    IsGreatest {d | ∃ l u, B.CutAdmissible p l u ∧ l 0 = 0 ∧ l (Fin.last _) = d}
      (B.terminalDistance p) := by
  refine ⟨⟨_, _, (B.sourceLabel_admissible p).cutAdmissible, by simp, by simp⟩, ?_⟩
  rintro d ⟨l, u, hc, hs, ht⟩
  obtain ⟨f, hf, rfl, rfl⟩ := hc.exists_extension
  exact (B.terminalDistance_isGreatest p).2 ⟨f, hf, by simpa using hs, by simpa using ht⟩

theorem CutAdmissible.mono (hc : B.CutAdmissible p l u)
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q)
    (hj : ∀ j, B.edgeLength p (B.joiningSide j) ≤ C.edgeLength q (C.joiningSide j)) :
    C.CutAdmissible q l u :=
  ⟨hc.source, hc.target, fun i => (hc.lower i).trans (hl i),
    fun i => (hc.upper i).trans (hu i), fun j => (hc.join j).trans (hj j)⟩

theorem terminalDistance_le_of_lengths_le
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q)
    (hj : ∀ j, B.edgeLength p (B.joiningSide j) ≤ C.edgeLength q (C.joiningSide j)) :
    B.terminalDistance p ≤ C.terminalDistance q := by
  obtain ⟨l, u, hc, hs, ht⟩ := (B.terminalDistance_isGreatest_cutLabels p).1
  exact (C.terminalDistance_isGreatest_cutLabels q).2 ⟨l, u, hc.mono hl hu hj, hs, ht⟩

theorem terminalDistance_le_of_runLengths_le
    (hL : ∀ a, p (B.lowerCut a) = q (C.lowerCut a))
    (hU : ∀ a, p (B.upperCut a) = q (C.upperCut a))
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q) :
    B.terminalDistance p ≤ C.terminalDistance q := by
  refine terminalDistance_le_of_lengths_le hl hu fun j => ?_
  rw [joiningSide, joiningSide, edgeLength_mk, edgeLength_mk, joinLower, joinUpper, hL, hU]
  exact le_rfl

private theorem sum_dist_eq_of_points {k m : ℕ} {f : Fin (k + 1) → ℂ} {g : Fin (m + 1) → ℂ}
    (hfg : List.ofFn f = List.ofFn g) :
    ∑ i : Fin k, dist (f i.castSucc) (f i.succ) =
      ∑ j : Fin m, dist (g j.castSucc) (g j.succ) := by
  have hkm : k = m := by
    simpa only [List.length_ofFn, Nat.succ.injEq] using congrArg List.length hfg
  subst m
  rw [List.ofFn_injective hfg]

theorem lowerRunLength_eq_of_points {i : Fin (n + 1)}
    (hi : List.ofFn (p ∘ B.lowerRunVertex i) = List.ofFn (q ∘ C.lowerRunVertex i)) :
    B.lowerRunLength p i = C.lowerRunLength q i :=
  sum_dist_eq_of_points hi

theorem upperRunLength_eq_of_points {i : Fin (n + 1)}
    (hi : List.ofFn (p ∘ B.upperRunVertex i) = List.ofFn (q ∘ C.upperRunVertex i)) :
    B.upperRunLength p i = C.upperRunLength q i :=
  sum_dist_eq_of_points hi

end DelaunayDirect.SaturatedPrice.BoundaryLists
