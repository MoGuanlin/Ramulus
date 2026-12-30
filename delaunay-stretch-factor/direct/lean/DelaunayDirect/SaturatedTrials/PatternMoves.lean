import DelaunayDirect.SaturatedTrials.ClosedPattern
import DelaunayDirect.SaturatedTrials.Normalization

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real FaceData

noncomputable section

theorem closed_of_physical {s : PhysState} (hs : s.IsPhysical) : ClosedState s := by
  rcases hs with h | h | h
  · exact ⟨⟨h.1.le, h.2.1.le⟩, by simp [h.2.2.1, pi_pos.le],
      by simp [h.2.2.1, h.2.2.2.1], by simp [h.2.2.1, h.2.2.2.2]⟩
  · exact ⟨⟨h.1.le, h.2.1.le⟩, by simp [h.2.2.1, pi_pos.le],
      by simp [h.2.2.1, h.2.2.2.1], by simp [h.2.2.1, h.2.2.2.2]⟩
  · exact ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.1.le⟩, h.2.2.2.2.1,
      h.2.2.2.2.2.1.le, h.2.2.2.2.2.2.le⟩

theorem closed_of_face {F : FaceData} (hf : F.face.IsValid) (hz : ZeroResidual F.face) :
    F.ClosedFace :=
  ⟨hf.1.le, closed_of_physical hf.2.1, closed_of_physical hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, hz⟩

theorem closed_of_trial {F G : FaceData} (ht : (F.trial G).IsValid) : F.ClosedTrial G := by
  have hb := trial_height_bound ht
  obtain ⟨hw, _, hs, _, hφ, ho, hx, he, hh⟩ := ht
  have hμ := (mul_nonneg (mul_pos hw (sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1)).le
    (abs_nonneg _)).trans hb
  refine ⟨hφ, ho, hμ, hx, he, ?_⟩
  unfold μ trialMu
  rw [← hφ] at hh
  linear_combination hh

namespace Pattern

variable {m : ℕ}

def moves : {m : ℕ} → Pattern m → List MoveStep
  | 0, P => [(P 0).face]
  | n + 1, P => (P 0).face :: (P 0).trial (P (Fin.succ 0)) ::
      moves (fun i : Fin (n + 1) => P i.succ)

theorem endpoints (P : Pattern m) : P.moves.head? = some (P 0).face ∧
    P.moves.getLast? = some (P (Fin.last m)).face := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih (fun i => P i.succ)
    refine ⟨rfl, ?_⟩
    rw [moves, List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil]
    · exact hb
    · intro e
      simp [e] at ha

theorem shape (P : Pattern m) : P.moves.length = 2 * m + 1 ∧ IsAlternating P.moves := by
  induction m with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    obtain ⟨hl, ha⟩ := ih (fun i => P i.succ)
    obtain ⟨l, he⟩ := List.head?_eq_some_iff.mp (endpoints (m := n) (fun i => P i.succ)).1
    rw [moves, he]
    rw [he] at hl ha
    refine ⟨?_, (by decide : true ≠ false), (by decide : false ≠ true), ha⟩
    simp only [List.length_cons] at hl ⊢
    omega

theorem zero (P : Pattern m) (hf : ∀ i, (P i).ClosedFace) :
    ∀ a ∈ P.moves, ZeroResidual a := by
  induction m with
  | zero => simp [moves, face, ZeroResidual, (hf 0).residual]
  | succ n ih =>
    rw [moves, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨(hf 0).residual, trivial, ih (fun i => P i.succ) (fun i => hf i.succ)⟩

private theorem index_aux {F : FaceData} {l : List MoveStep} (hc : IsComposable (F.face :: l))
    (ha : IsAlternating (F.face :: l)) (hz : ∀ a ∈ F.face :: l, ZeroResidual a)
    (he : ∃ b, (F.face :: l).getLast? = some b ∧ b.dst.IsExit) (hk : faceCount l = m) :
    ∃ P : Pattern m, P 0 = F ∧ P.moves = F.face :: l ∧ (∀ i, (P i).ClosedFace) ∧
      (∀ j : Fin m, (P j.castSucc).ClosedTrial (P j.succ)) := by
  induction l using List.twoStepInduction generalizing F m with
  | singleton a =>
    cases a with
    | face => exact (ha.1 rfl).elim
    | trial w w' s s' =>
      have ht : IsTrialStep w w' s s' := hc.2.2.2
      simp at he
      exact (ht.2.2.2.1.2.2.1.ne' he.2.2.1).elim
  | nil =>
    subst m
    exact ⟨fun _ => F, rfl, rfl, fun _ => closed_of_face hc (hz F.face (by simp)), Fin.elim0⟩
  | cons_cons a b l ih _ =>
    cases a with
    | face => exact (ha.1 rfl).elim
    | trial u v s t =>
      cases b with
      | trial => exact (ha.2.1 rfl).elim
      | face w x y =>
        let G := ofStates w x y
        obtain ⟨hf, hs, hu, ht, ht', hv, hc'⟩ := hc
        change F.dst = s at hs
        change F.w = u at hu
        change t = x at ht'
        change v = w at hv
        subst s u t v
        simp only [List.getLast?_cons_cons] at he
        simp [faceCount, MoveStep.isFace, Nat.one_add] at hk
        subst m
        obtain ⟨Q, hq, hmov, hfs, hts⟩ := ih (F := G) hc' ha.2.2
          (fun a h => hz a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) he rfl
        refine ⟨Fin.cons F Q, Fin.cons_zero .., ?_, ?_, ?_⟩
        · simp only [moves, Fin.cons_zero, Fin.cons_succ, hq, hmov]
          rfl
        · intro i
          cases i using Fin.cases with
          | zero => exact closed_of_face hf (hz F.face (by simp))
          | succ i => simpa only [Fin.cons_succ] using hfs i
        · intro j
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hq]
            exact closed_of_trial ht
          | succ j =>
            simp only [Fin.castSucc_succ, Fin.cons_succ]
            exact hts j

theorem index {W : PhysWord} (h : IsCandidate W) (hk : faceCount W.moves = m + 1) :
    ∃ P : Pattern m, P.moves = W.moves ∧ P.Feasible := by
  obtain ⟨a, ha, he⟩ := W.hhead
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp ha
  have hc := W.hcomp
  have halt := h.1
  have hz := h.zero
  have hx := W.hlast
  rw [hl] at hc halt hz hx hk ⊢
  cases a with
  | trial w w' s s' =>
    have ht : IsTrialStep w w' s s' := by cases l <;> [exact hc; exact hc.1]
    exact (ht.2.2.1.2.2.2.1.ne he.2.2.1).elim
  | face w s s' =>
    simp [faceCount, MoveStep.isFace, Nat.one_add] at hk
    obtain ⟨P, hp, hm, hf, ht⟩ := index_aux (F := ofStates w s s') hc halt hz hx hk
    change P.moves = .face w s s' :: l at hm
    refine ⟨P, hm, hf, ht, by rw [hp]; exact he.2.2, ?_⟩
    rw [← hm, (endpoints P).2] at hx
    simp at hx
    exact hx.2.2

theorem sums (P : Pattern m) (hf : ∀ i, (P i).ClosedFace) :
    faceCount P.moves = m + 1 ∧
    jumps P.moves = (∑ j : Fin m, (P j.castSucc).μ (P j.succ)) ∧
    totalTrialX P.moves =
      (∑ j : Fin m, (P j.castSucc).μ (P j.succ) * sin (P j.castSucc).dst.φ) ∧
    totalFaceGain P.moves = P.D := by
  induction m with
  | zero =>
    simp [moves, face, faceCount, MoveStep.isFace, jumps, jump, totalTrialX,
      MoveStep.trialXContrib, totalFaceGain, MoveStep.faceContrib, faceGain, D, (hf 0).residual]
  | succ n ih =>
    obtain ⟨hk, hj, hx, hg⟩ := ih (fun i => P i.succ) (fun i => hf i.succ)
    simp only [moves, face, trial, faceCount, MoveStep.isFace, jumps, jump, totalTrialX,
      MoveStep.trialXContrib, totalFaceGain, MoveStep.faceContrib, faceGain, (hf 0).residual,
      hk, hj, hx, hg, D, μ, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ]
    simp [Nat.add_comm]

theorem totals {P : Pattern m} {W : PhysWord} (hm : P.moves = W.moves) (h : P.Feasible) :
    mass W = P.S ∧ W.X_denom = P.X ∧ totalFaceGain W.moves = P.D := by
  obtain ⟨ha, hb⟩ := P.endpoints
  obtain ⟨_, hj, hx, hg⟩ := P.sums h.faces
  rw [mass, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out, PhysWord.φ_in,
    PhysWord.φ_out, ← hm, ha, hb, hj, hx]
  exact ⟨rfl, rfl, hg⟩

end Pattern

namespace Wall

def gain (V : ℝ) (l : List MoveStep) := totalFaceGain l - V * totalTrialX l

theorem gain_cons (V : ℝ) (m : MoveStep) (l : List MoveStep) :
    gain V (m :: l) = m.faceContrib - V * m.trialXContrib + gain V l := by
  unfold gain
  rw [totalFaceGain, totalTrialX]
  ring

def SlackEnds (l : List MoveStep) : Prop :=
  ∀ m n : MoveStep, l.head? = some m → l.getLast? = some n →
    |m.dst.φ - m.src.φ| < m.src.t - m.dst.t ∧ |n.dst.φ - n.src.φ| < n.src.t - n.dst.t

end Wall

end

end DelaunayDirect.SaturatedTrials
