import DelaunayDirect.SaturatedTrials.Attainment
import DelaunayDirect.SaturatedTrials.PatternMoves

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real FaceData Wall

noncomputable section

variable {V v : ℝ} {k m : ℕ}

theorem FaceData.ClosedTrial.jump_eq {F G : FaceData} (h : F.ClosedTrial G)
    (hi : F.dst.t ∈ Set.Ioo 0 π) (hj : G.src.t ∈ Set.Ioo 0 π) :
    F.μ G = F.w * sin F.dst.t * (cos F.dst.t / sin F.dst.t - cos G.src.t / sin G.src.t) := by
  have si := sin_pos_of_mem_Ioo hi
  have sj := sin_pos_of_mem_Ioo hj
  rw [μ, trialMu, mul_sub, h.width]
  congr 1
  · rw [← h.width]
    field_simp
  · field_simp

namespace Pattern

variable {P : Pattern m}

structure Strict (P : Pattern m) : Prop extends Feasible P where
  isEntry : (P 0).src.IsEntry
  isExit : (P (Fin.last m)).dst.IsExit
  weight_pos : ∀ i, 0 < (P i).w
  width_pos : ∀ j : Fin m, 0 < (P j.castSucc).w * sin (P j.castSucc).dst.t
  interior : ∀ j : Fin m, (P j.castSucc).dst.IsInterior ∧ (P j.succ).src.IsInterior
  decrease : ∀ i, (P i).dst.t < (P i).src.t
  increase : ∀ j : Fin m, (P j.castSucc).dst.t < (P j.succ).src.t
  outer_slack : SlackEnds P.moves

theorem Strict.src_interior (h : P.Strict) {i : Fin (m + 1)} (hi : i ≠ 0) :
    (P i).src.IsInterior := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ j => exact (h.interior j).2

theorem Strict.dst_interior (h : P.Strict) {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    (P i).dst.IsInterior := by
  cases i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j => exact (h.interior j).1

theorem Strict.directions (h : P.Strict) (i : Fin (m + 1)) :
    (P i).src.φ ∈ Set.Ioo 0 π ∧ (P i).dst.φ ∈ Set.Ioo 0 π := by
  constructor
  · rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨h.isEntry.1, h.isEntry.2.1⟩
    · exact ⟨(h.src_interior hi).1, (h.src_interior hi).2.1⟩
  · rcases eq_or_ne i (Fin.last m) with rfl | hi
    · exact ⟨h.isExit.1, h.isExit.2.1⟩
    · exact ⟨(h.dst_interior hi).1, (h.dst_interior hi).2.1⟩

theorem Strict.outer_guards (h : P.Strict) :
    |(P 0).dst.φ - (P 0).src.φ| < (P 0).src.t - (P 0).dst.t ∧
    |(P (Fin.last m)).dst.φ - (P (Fin.last m)).src.φ| <
      (P (Fin.last m)).src.t - (P (Fin.last m)).dst.t :=
  h.outer_slack _ _ P.endpoints.1 P.endpoints.2

theorem Strict.outer_turn_bound (h : P.Strict) (i : Fin (m + 1)) (hi : i = 0 ∨ i = Fin.last m) :
    |(P i).dst.φ - (P i).src.φ| ≤ sin ((P i).src.t - (P i).dst.t) ∧
      sin ((P i).src.t - (P i).dst.t) < (P i).src.t - (P i).dst.t := by
  have hz := (h.faces i).residual
  unfold PhysState.alpha at hz
  have e : (P i).dst.φ - (P i).src.φ = (P i).src.e - (P i).dst.e := by linarith only [hz]
  refine ⟨?_, sin_lt (sub_pos.mpr (h.decrease i))⟩
  rw [e]
  rcases hi with rfl | rfl
  · rw [h.entry.2.1, zero_sub, abs_neg, h.entry.1, sin_pi_sub]
    exact (h.faces 0).finish.label
  · rw [h.exit.2.1, sub_zero, h.exit.1, sub_zero]
    exact (h.faces (Fin.last m)).start.label

theorem Strict.jump_pos (h : P.Strict) (j : Fin m) : 0 < (P j.castSucc).μ (P j.succ) := by
  obtain ⟨a, b⟩ := h.interior j
  have hi : (P j.castSucc).dst.t ∈ Set.Ioo 0 π := ⟨a.2.2.1, a.2.2.2.1⟩
  have hj : (P j.succ).src.t ∈ Set.Ioo 0 π := ⟨b.2.2.1, b.2.2.2.1⟩
  rw [(h.trials j).jump_eq hi hj]
  exact mul_pos (h.width_pos j) ((sub_pos.mpr (h.increase j)).trans_le
    (angle_change_le_cot hi hj (h.increase j).le))

end Pattern

def objective (v : ℝ) (W : PhysWord) := totalFaceGain W.moves - v * W.X_denom

theorem FirstFailure.objective_nonpos (h : FirstFailure V k v) (U : PhysWord)
    (hc : faceCount U.moves ≤ k) : objective v U ≤ 0 :=
  sub_nonpos.mpr ((ratio_le_iff U).mp (h.supremum.1 ⟨U, hc, rfl⟩))

namespace Pattern

def penalty (P : Pattern m) := ∑ i, (P i).w * |(P i).dst.alpha - (P i).src.alpha|

theorem Feasible.penalty_zero {P : Pattern m} (h : P.Feasible) : P.penalty = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [(h.faces i).residual]

private theorem gain_eq (P : Pattern m) (v : ℝ) :
    faceCount P.moves = m + 1 ∧ gain v P.moves =
      P.D - v * (∑ j : Fin m, (P j.castSucc).μ (P j.succ) * sin (P j.castSucc).dst.φ) -
        P.penalty := by
  induction m with
  | zero =>
    simp [moves, face, faceCount, MoveStep.isFace, gain, totalFaceGain, totalTrialX,
      MoveStep.faceContrib, MoveStep.trialXContrib, faceGain, D, penalty, mul_sub]
  | succ n ih =>
    obtain ⟨hc, hg⟩ := ih (fun i => P i.succ)
    simp only [moves, faceCount, gain_cons, hc, hg, face, trial, MoveStep.isFace,
      MoveStep.faceContrib, MoveStep.trialXContrib, faceGain, D, penalty, μ,
      Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ]
    constructor
    · simp [Nat.add_comm]
    · ring

theorem objective_eq {P : Pattern m} {U : PhysWord} (hm : P.moves = U.moves) (v : ℝ) :
    faceCount U.moves = m + 1 ∧ objective v U = P.D - v * P.X - P.penalty := by
  obtain ⟨hc, hg⟩ := P.gain_eq v
  rw [objective, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out, PhysWord.φ_in,
    PhysWord.φ_out, ← hm, P.endpoints.1, P.endpoints.2]
  refine ⟨hc, ?_⟩
  simp only [face, MoveStep.srcWeight, MoveStep.dstWeight, MoveStep.src, MoveStep.dst, X]
  unfold gain at hg
  linear_combination hg

end Pattern

structure Attainment (V : ℝ) (k : ℕ) (v : ℝ) (P : Pattern (k - 1)) (W : PhysWord) : Prop where
  first : FirstFailure V k v
  strict : P.Strict
  moves : P.moves = W.moves
  candidate : IsCandidate W
  fails : ¬W.PassesAt V
  count : faceCount W.moves = k
  normalized : P.S = 1
  floor : 1 - 2 / π ≤ P.X
  total : P.D = v * P.X

namespace Attainment

variable {P : Pattern (k - 1)} {W : PhysWord}

theorem totals (h : Attainment V k v P W) :
    mass W = 1 ∧ 1 - 2 / π ≤ W.X_denom ∧ totalFaceGain W.moves = v * W.X_denom := by
  obtain ⟨hs, hx, hd⟩ := Pattern.totals h.moves h.strict.toFeasible
  rw [hs, hx, hd]
  exact ⟨h.normalized, h.floor, h.total⟩

theorem ratio_eq (h : Attainment V k v P W) : ratio W = v :=
  (div_eq_iff (denom_floor_pos.trans_le h.totals.2.1).ne').mpr h.totals.2.2

theorem greatest_ratio (h : Attainment V k v P W) :
    IsGreatest {r | ∃ U : PhysWord, faceCount U.moves ≤ k ∧ ratio U = r} v :=
  ⟨⟨W, h.count.le, h.ratio_eq⟩, h.first.supremum.1⟩

theorem objective_zero (h : Attainment V k v P W) : objective v W = 0 :=
  sub_eq_zero.mpr h.totals.2.2

theorem maximal (h : Attainment V k v P W) :
    IsMaxOn (objective v) {U : PhysWord | faceCount U.moves ≤ k} W := by
  apply isMaxOn_iff.mpr
  intro U hc
  exact (h.first.objective_nonpos U hc).trans_eq h.objective_zero.symm

theorem comparison (h : Attainment V k v P W) {Q : Pattern (k - 1)} {U : PhysWord}
    (hu : Q.moves = U.moves) : Q.D - v * Q.X - Q.penalty ≤ 0 := by
  obtain ⟨hc, he⟩ := Pattern.objective_eq hu v
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (le_trans (by decide) h.first.two_le)
  rw [← he, ← h.objective_zero]
  exact isMaxOn_iff.mp h.maximal U (hc.trans hk).le

end Attainment

end

end DelaunayDirect.SaturatedTrials
