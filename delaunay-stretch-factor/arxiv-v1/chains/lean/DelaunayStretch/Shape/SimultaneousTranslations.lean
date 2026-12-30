module

public import DelaunayStretch.Shape.MarkTranslation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder SignedCircleCosts
open scoped Topology

variable {n m : ℕ}

theorem Ladder.pathIncrement_eq_sum_rails {w w' : Edge n → ℝ}
    (marks : Finset (Fin (n + 1))) (Δ : Fin (n + 1) → ℝ)
    (hmark : ∀ i ∈ marks, ∀ s, w' (.rail i s) - w (.rail i s) = Δ i)
    (hord : ∀ i ∉ marks, ∀ s, w' (.rail i s) = w (.rail i s))
    (hrung : ∀ j, w' (.rung j) = w (.rung j)) (q : TerminalPath n) :
    pathIncrement w w' q = ∑ i ∈ marks, Δ i := by
  choose σ hσ using fun i => (existsUnique_rail q i).exists
  rw [pathIncrement_eq_sum]
  symm
  refine Finset.sum_of_injOn (fun i => Edge.rail i (σ i)) ?_ (fun i _ => hσ i) ?_
    (fun i hi => (hmark i hi _).symm)
  · intro i _ j _ he
    exact (Edge.rail.inj he).1
  · rintro (⟨i, s⟩ | ⟨j⟩) he h
    · have hi : i ∉ marks := fun hi =>
        h ⟨i, hi, congrArg (Edge.rail i) (rail_side_eq (hσ i) he)⟩
      exact sub_eq_zero.mpr (hord i hi s)
    · exact sub_eq_zero.mpr (hrung j)

namespace DiskChain

variable (C : DiskChain n) (marks : Finset (Fin (n + 1))) (v : Fin (n + 1) → ℝ)

def markVelocity : Pt :=
  ∑ i ∈ marks, v i • C.normal i.castSucc

def markPrefixVelocity : Fin (n + 2) → Pt :=
  Fin.partialSum fun i => if i ∈ marks then v i • C.normal i.castSucc else 0

@[simp] theorem markPrefixVelocity_zero : C.markPrefixVelocity marks v 0 = 0 :=
  Fin.partialSum_zero _

theorem markPrefixVelocity_succ (i : Fin (n + 1)) :
    C.markPrefixVelocity marks v i.succ = C.markPrefixVelocity marks v i.castSucc +
      if i ∈ marks then v i • C.normal i.castSucc else 0 :=
  Fin.partialSum_succ _ i

theorem markPrefixVelocity_last :
    C.markPrefixVelocity marks v (Fin.last (n + 1)) = C.markVelocity marks v := by
  rw [markPrefixVelocity, Fin.partialSum, List.take_of_length_le, Fin.sum_ofFn]
  · exact Finset.sum_ite_mem_eq marks (fun i => v i • C.normal i.castSucc)
  · simp

def markFrame (k : Fin (n + 2)) (t : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt :=
  AffineIsometryEquiv.vaddConst ℝ (t • C.markPrefixVelocity marks v k)

theorem markFrame_apply (k : Fin (n + 2)) (t : ℝ) (p : Pt) :
    C.markFrame marks v k t p = p + t • C.markPrefixVelocity marks v k := rfl

@[simp] theorem markFrame_zero (k : Fin (n + 2)) (p : Pt) :
    C.markFrame marks v k 0 p = p := by simp [markFrame_apply]

theorem markFrame_succ_of_mem {i : Fin (n + 1)} (hi : i ∈ marks) (t : ℝ) :
    C.markFrame marks v i.succ t =
      (C.markShift i (t * v i)).trans (C.markFrame marks v i.castSucc t) := by
  ext p : 1
  rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, markFrame_apply, markFrame_apply,
    markShift_apply, markPrefixVelocity_succ, ite_eq_left hi, smul_add, smul_smul, add_assoc,
    add_comm (t • _)]

theorem markFrame_succ_of_notMem {i : Fin (n + 1)} (hi : i ∉ marks) (t : ℝ) :
    C.markFrame marks v i.succ t = C.markFrame marks v i.castSucc t := by
  rw [markFrame, markFrame, markPrefixVelocity_succ, ite_eq_right hi, add_zero]

def markIncrement (t : ℝ) : ℝ :=
  ∑ i ∈ marks, (parallelRail (C.h i.castSucc) (midpointDistance C i + t * v i) -
    parallelRail (C.h i.castSucc) (midpointDistance C i))

@[simp] theorem markIncrement_zero : C.markIncrement marks v 0 = 0 := by
  simp [markIncrement]

namespace Admissible

variable {C marks} (hb : C.Admissible m marks) (v : Fin (n + 1) → ℝ)

def simultaneousTranslations : C.Motion ℝ where
  pos t a := C.markFrame marks v a.level t (C.pos a)
  disk t i := (if hi : i ∈ marks then (hb.eligible i hi).redraw (t * v i)
    else C.disk i).map (C.markFrame marks v i.castSucc t)
  pos_zero _ := C.markFrame_zero marks v _ _
  disk_zero i := by
    by_cases hi : i ∈ marks <;> simp [hi, Disk.map]
  continuousAt_pos _ := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  continuousAt_center i := by
    simp only [Disk.map, markFrame_apply]
    refine ContinuousAt.add ?_ (continuousAt_id.smul continuousAt_const)
    by_cases hi : i ∈ marks
    · simp only [dite_eq_left hi]
      exact (hb.eligible i hi).contDiff_redraw_center.continuous.continuousAt.comp
        (continuousAt_id.mul continuousAt_const)
    · simp only [dite_eq_right hi]
      exact continuousAt_const

variable (t : ℝ) {i : Fin (n + 1)}

theorem simultaneousTranslations_movesGate (k : Fin (n + 2)) :
    (hb.simultaneousTranslations v).MovesGate t k (C.markFrame marks v k t) := by
  intro s
  simp only [simultaneousTranslations, level_tag]

theorem simultaneousTranslations_translatesMark (hi : i ∈ marks) :
    (hb.simultaneousTranslations v).TranslatesMark t i (hb.eligible i hi) (t * v i) := by
  refine ⟨C.markFrame marks v i.castSucc t, ?_, hb.simultaneousTranslations_movesGate v t _, ?_⟩
  · simp only [simultaneousTranslations, dite_eq_left hi]
  · rw [← C.markFrame_succ_of_mem marks v hi]
    exact hb.simultaneousTranslations_movesGate v t _

theorem simultaneousTranslations_rigid (hi : i ∉ marks) :
    (hb.simultaneousTranslations v).RigidAt t i (C.markFrame marks v i.castSucc t) := by
  refine ⟨LinearEquiv.det_refl, ?_, hb.simultaneousTranslations_movesGate v t _, ?_⟩
  · simp only [simultaneousTranslations, dite_eq_right hi]
  · rw [← C.markFrame_succ_of_notMem marks v hi]
    exact hb.simultaneousTranslations_movesGate v t _

theorem simultaneousTranslations_incident : (hb.simultaneousTranslations v).Incident t := by
  intro i s
  by_cases hi : i ∈ marks
  · exact (hb.simultaneousTranslations_translatesMark v t hi).incident s
  · exact (hb.simultaneousTranslations_rigid v t hi).incident s

theorem simultaneousTranslations_preserves_tie (s : Side) (hz : C.rail i s = 0) :
    (hb.simultaneousTranslations v).pos t (tag i.castSucc s) =
      (hb.simultaneousTranslations v).pos t (tag i.succ s) := by
  have hi : i ∉ marks := fun hi => ((hb.eligible i hi).isStump s).ne' hz
  exact (hb.simultaneousTranslations_rigid v t hi).preserves_tie s hz

theorem eventually_admissible_simultaneousTranslations :
    ∀ᶠ t in 𝓝 0, (hb.simultaneousTranslations v).Admissible t := by
  filter_upwards [(hb.simultaneousTranslations v).eventually_admissible] with t ht
  exact ht (hb.simultaneousTranslations_incident v t)
    fun _ s hz => Or.inl (hb.simultaneousTranslations_preserves_tie v t s hz)

theorem simultaneousTranslations_preservesMarks :
    (hb.simultaneousTranslations v).PreservesMarks t marks :=
  fun _ hi => (hb.simultaneousTranslations_translatesMark v t hi).formalChord_eq

include hb in
theorem eventually_separated_simultaneousTranslations :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ marks, 0 < midpointDistance C i + t * v i := by
  rw [eventually_all_finset]
  intro i hi
  have ht : Tendsto (fun t : ℝ => t * v i) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (v i)
  exact ht.eventually (hb.eligible i hi).eventually_separated

theorem simultaneousTranslations_source :
    (hb.simultaneousTranslations v).pos t .source = C.pos .source := by
  change C.markFrame marks v 0 t _ = _
  rw [markFrame_apply, markPrefixVelocity_zero, smul_zero, add_zero]

theorem simultaneousTranslations_sink :
    (hb.simultaneousTranslations v).pos t .sink = C.pos .sink + t • C.markVelocity marks v := by
  change C.markFrame marks v (Fin.last (n + 1)) t _ = _
  rw [markFrame_apply, markPrefixVelocity_last]

theorem simultaneousTranslations_displacement :
    (hb.simultaneousTranslations v).pos t .sink - (hb.simultaneousTranslations v).pos t .source =
      C.pos .sink - C.pos .source + t • C.markVelocity marks v := by
  rw [hb.simultaneousTranslations_source, hb.simultaneousTranslations_sink, add_sub_right_comm]

theorem simultaneousTranslations_span :
    (hb.simultaneousTranslations v).span t =
      ‖C.pos .sink - C.pos .source + t • C.markVelocity marks v‖ := by
  rw [Motion.span, dist_eq_norm', hb.simultaneousTranslations_displacement]

section

variable {t} (ha : (hb.simultaneousTranslations v).Admissible t)
  (hp : ∀ i ∈ marks, 0 < midpointDistance C i + t * v i)
include ha

include hp

theorem simultaneousTranslations_pathIncrement (q : TerminalPath n) :
    pathIncrement C.weight ((hb.simultaneousTranslations v).weight t) q =
      C.markIncrement marks v t := by
  unfold markIncrement
  apply pathIncrement_eq_sum_rails
  · exact fun i hi => (hb.simultaneousTranslations_translatesMark v t hi).weight_rail_sub
      ha (hp i hi)
  · exact fun _ hi => (hb.simultaneousTranslations_rigid v t hi).weight_rail ha
  · exact fun j => (hb.simultaneousTranslations_movesGate v t j.castSucc.succ).weight_rung

theorem simultaneousTranslations_P_sub :
    (hb.simultaneousTranslations v).P t - C.P = C.markIncrement marks v t :=
  P_sub_eq_of_pathIncrement C.weight_nonneg ((hb.simultaneousTranslations v).weight_nonneg ha)
    (hb.simultaneousTranslations_pathIncrement v ha hp)

end

theorem eventuallyEq_simultaneousTranslations_P_sub :
    (fun t => (hb.simultaneousTranslations v).P t - C.P) =ᶠ[𝓝 0] C.markIncrement marks v := by
  filter_upwards [hb.eventually_admissible_simultaneousTranslations v,
    hb.eventually_separated_simultaneousTranslations v] with t ha hp
  exact hb.simultaneousTranslations_P_sub v ha hp

end Admissible

theorem IsBudgetMaximizer.isLocalMax_markIncrement {C : DiskChain n}
    {marks : Finset (Fin (n + 1))} (h : C.IsBudgetMaximizer m marks) (v : Fin (n + 1) → ℝ) :
    IsLocalMax (fun t => C.markIncrement marks v t -
      B_m m * ‖C.pos .sink - C.pos .source + t • C.markVelocity marks v‖) 0 := by
  have hb := h.admissible
  have hm := ((hb.simultaneousTranslations v).isMaxFilter_budget_increment h
    (hb.eventually_admissible_simultaneousTranslations v)
    (Eventually.of_forall (hb.simultaneousTranslations_preservesMarks v))
    (hb.eventuallyEq_simultaneousTranslations_P_sub v) (C.markIncrement_zero marks v)).1
  simp only [hb.simultaneousTranslations_span] at hm
  exact hm

end DiskChain
end DelaunayStretch
