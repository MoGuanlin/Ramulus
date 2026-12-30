import DelaunayDirect.SaturatedTrials.ZeroWidthCuts
import DelaunayDirect.SaturatedTrials.Maximizer

namespace DelaunayDirect.SaturatedTrials

open DirectModel Interfaces Real FaceData Wall

noncomputable section

variable {V v : ℝ} {k m : ℕ}

theorem valid_of_mem {l : List MoveStep} (hc : IsComposable l) {a : MoveStep}
    (ha : a ∈ l) : a.IsValid := by
  induction l using IsComposable.induct with
  | case1 => exact False.elim hc
  | case2 b => rw [List.mem_singleton.mp ha]; exact hc
  | case3 b c l ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact hc.1
    · exact ih hc.2.2.2 ht

namespace Pattern

variable {P : Pattern m}

theorem Feasible.apices (hp : P.Feasible) (hs : Shortest V P.initial P.moves P.terminal)
    (lo : 159 / 100 ≤ V) : (P 0).src.IsEntry ∧ (P (Fin.last m)).dst.IsExit := by
  have open_dir {s : PhysState} (h : ClosedState s) (hn : ¬Horizontal s) :
      0 < s.φ ∧ s.φ < π :=
    ⟨h.direction.1.lt_of_ne (fun e => hn (.inl e.symm)),
      h.direction.2.lt_of_ne (fun e => hn (.inr e))⟩
  obtain ⟨⟨_, _, ha, _⟩, _, _, hb, _⟩ := hs.sides lo
  obtain ⟨a, b⟩ := open_dir (hp.faces 0).start ha
  obtain ⟨c, d⟩ := open_dir (hp.faces (Fin.last m)).finish hb
  exact ⟨⟨a, b, hp.entry⟩, c, d, hp.exit⟩

theorem Feasible.recover (hp : P.Feasible) (hs : Shortest V P.initial P.moves P.terminal)
    (lo : 159 / 100 ≤ V) :
    P.Strict ∧ ∃ W : PhysWord, P.moves = W.moves ∧ IsCandidate W ∧ ¬W.PassesAt V := by
  obtain ⟨he, hx⟩ := hp.apices hs lo
  obtain ⟨W, hm, hf⟩ := hs.physical he hx
  have hc : IsComposable P.moves := hm ▸ W.hcomp
  obtain ⟨hw, hwid⟩ := P.positive_of_path hs.path
  have hz := P.zero hp.faces
  refine ⟨⟨hp, he, hx, hw, hwid, ?_, ?_, ?_, hs.outer_slack lo hp.entry.1 hp.exit.1⟩,
    W, hm.symm, ?_, hf⟩
  · intro j
    have ht : IsTrialStep (P j.castSucc).w (P j.succ).w (P j.castSucc).dst (P j.succ).src :=
      valid_of_mem hc (P.trial_mem j)
    exact ⟨ht.2.2.1, ht.2.2.2.1⟩
  · exact fun i => hs.decrease (P.face_mem i) (hp.faces i).residual
  · exact fun j => hs.strict_trial (P.trial_mem j)
  · rw [IsCandidate, hm]
    refine ⟨P.shape.2, ?_⟩
    intro a ha
    cases a with
    | face => exact ⟨hs.decrease ha (hz _ ha), hz _ ha⟩
    | trial => exact hs.strict_trial ha

end Pattern

theorem FirstFailure.attained (h : FirstFailure V k v) (C : MinimalFailureContract)
    (lo : 159 / 100 ≤ V) : ∃ P : Pattern (k - 1), ∃ W, Attainment V k v P W := by
  obtain ⟨P, hp, hs, hx, hd, hc, short⟩ := h.shortest_limit C lo
  obtain ⟨strict, W, hm, hw, hf⟩ := hp.recover short lo
  exact ⟨P, W, h, strict, hm, hw, hf, hm ▸ hc, hs, hx, hd⟩

theorem physical_attainment (C : MinimalFailureContract) (cap : ∀ W : PhysWord, W.PassesAt U0_cap)
    (lo : 159 / 100 ≤ V) (W : PhysWord) (hf : ¬W.PassesAt V) :
    ∃ k v, ∃ P : Pattern (k - 1), ∃ U, Attainment V k v P U := by
  obtain ⟨k, v, h⟩ := first_failure cap lo W hf
  exact ⟨k, v, h.attained C lo⟩

end

end DelaunayDirect.SaturatedTrials
