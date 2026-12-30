import DelaunayDirect.SaturatedTrials.Symmetry
import DelaunayDirect.SaturatedTrials.SlackCurvature

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real FaceData

noncomputable section

variable {m : ℕ}

namespace Pattern

variable (P : Pattern m)

def reverse : Pattern m := fun f => (P f.rev).reverse

def reflect : Pattern m := fun f => (P f).reflect

@[simp] theorem reverse_reverse : P.reverse.reverse = P := by
  funext f
  simp only [reverse, Fin.rev_rev, FaceData.reverse_reverse]

@[simp] theorem reflect_reflect : P.reflect.reflect = P := by
  funext f
  simp only [reflect, FaceData.reflect_reflect]

@[simp] theorem reverse_p (f : Fin (m + 1)) : P.reverse.p f = P.p f.rev :=
  Symmetry.reverse_turn _ _

@[simp] theorem reflect_p (f : Fin (m + 1)) : P.reflect.p f = -P.p f :=
  Symmetry.reflect_turn _ _

@[simp] theorem reverse_decrease (f : Fin (m + 1)) :
    P.reverse.A f - P.reverse.B f = P.A f.rev - P.B f.rev :=
  Symmetry.reverse_decrease _ _

@[simp] theorem reflect_decrease (f : Fin (m + 1)) :
    P.reflect.A f - P.reflect.B f = P.A f - P.B f := rfl

@[simp] theorem reverse_tight (f : Fin (m + 1)) : P.reverse.Tight f ↔ P.Tight f.rev := by
  rw [Tight, reverse_p, reverse_decrease, Tight]

@[simp] theorem reflect_tight (f : Fin (m + 1)) : P.reflect.Tight f ↔ P.Tight f := by
  rw [Tight, reflect_p, abs_neg, reflect_decrease, Tight]

theorem reverse_S : P.reverse.S = P.S := by
  unfold S
  conv_lhs => lhs; rhs; rw [← Equiv.sum_comp Fin.revPerm]
  simp only [reverse, Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last, Fin.rev_castSucc,
    Fin.rev_succ, Fin.rev_rev, reverse_w, reverse_μ]
  ac_rfl

theorem reflect_S : P.reflect.S = P.S := rfl

theorem reverse_D : P.reverse.D = P.D := by
  unfold D
  exact Fintype.sum_equiv Fin.revPerm _ _ fun f =>
    congrArg ((P f.rev).w * ·) (P.reverse_decrease f)

theorem reflect_D : P.reflect.D = P.D := rfl

theorem reverse_penalty : P.reverse.penalty = P.penalty := by
  unfold penalty
  exact Fintype.sum_equiv Fin.revPerm _ _ fun f =>
    Symmetry.reverse_cost (P f.rev).src (P f.rev).dst (P f.rev).w

theorem reflect_penalty : P.reflect.penalty = P.penalty := by
  apply Finset.sum_congr rfl
  exact fun f _ => Symmetry.reflect_cost (P f).src (P f).dst (P f).w

theorem reverse_X (hd : ∀ j : Fin m, (P j.castSucc).dst.φ = (P j.succ).src.φ) :
    P.reverse.X = P.X := by
  unfold X
  conv_lhs => lhs; rhs; rw [← Equiv.sum_comp Fin.revPerm]
  simp only [reverse, Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last, Fin.rev_castSucc,
    Fin.rev_succ, Fin.rev_rev, reverse_w, reverse_src, reverse_dst, reverse_μ,
    Symmetry.reverse_sin_φ, ← hd]
  ac_rfl

theorem reflect_X : P.reflect.X = P.X := by
  simp only [X, reflect, reflect_w, reflect_src, reflect_dst, reflect_μ,
    Symmetry.reflect_sin_φ]

private theorem slackEnds_of_guards (hl : |P.p 0| < P.A 0 - P.B 0)
    (hr : |P.p (Fin.last m)| < P.A (Fin.last m) - P.B (Fin.last m)) :
    Wall.SlackEnds P.moves := by
  intro a b ha hb
  rw [P.endpoints.1, Option.some.injEq] at ha
  rw [P.endpoints.2, Option.some.injEq] at hb
  subst a b
  exact ⟨hl, hr⟩

variable {P}

theorem Strict.reverse (h : P.Strict) : P.reverse.Strict := by
  have he : (P.reverse 0).src.IsEntry := by
    rw [Pattern.reverse, Fin.rev_zero, reverse_src, Symmetry.reverse_entry]
    exact h.isExit
  have hx : (P.reverse (Fin.last m)).dst.IsExit := by
    rw [Pattern.reverse, Fin.rev_last, reverse_dst, Symmetry.reverse_exit]
    exact h.isEntry
  refine ⟨⟨fun f => (h.faces f.rev).reverse, ?_, he.2.2, hx.2.2⟩, he, hx,
    fun f => h.weight_pos f.rev, ?_, ?_, ?_, ?_, P.reverse.slackEnds_of_guards ?_ ?_⟩
  · intro j
    simp only [Pattern.reverse, Fin.rev_castSucc, Fin.rev_succ]
    exact (h.trials j.rev).reverse
  · intro j
    rw [Pattern.reverse, Fin.rev_castSucc, (h.trials j.rev).reverse_width]
    exact h.width_pos _
  · intro j
    simp only [Pattern.reverse, Fin.rev_castSucc, Fin.rev_succ, reverse_dst, reverse_src,
      Symmetry.reverse_interior]
    exact (h.interior j.rev).symm
  · exact fun f => (Symmetry.reverse_lt _ _).mpr (h.decrease f.rev)
  · intro j
    simp only [Pattern.reverse, Fin.rev_castSucc, Fin.rev_succ, reverse_dst, reverse_src,
      Symmetry.reverse_lt]
    exact h.increase _
  · rw [reverse_p, reverse_decrease, Fin.rev_zero]
    exact h.outer_guards.2
  · rw [reverse_p, reverse_decrease, Fin.rev_last]
    exact h.outer_guards.1

theorem Strict.reflect (h : P.Strict) : P.reflect.Strict := by
  have he : (P.reflect 0).src.IsEntry := (Symmetry.reflect_entry _).mpr h.isEntry
  have hx : (P.reflect (Fin.last m)).dst.IsExit := (Symmetry.reflect_exit _).mpr h.isExit
  refine ⟨⟨fun f => (h.faces f).reflect, fun j => (h.trials j).reflect, he.2.2, hx.2.2⟩,
    he, hx, h.weight_pos, h.width_pos, ?_, h.decrease, h.increase,
    P.reflect.slackEnds_of_guards ?_ ?_⟩
  · intro j
    exact ⟨(Symmetry.reflect_interior _).mpr (h.interior j).1,
      (Symmetry.reflect_interior _).mpr (h.interior j).2⟩
  · rw [reflect_p, abs_neg, reflect_decrease]
    exact h.outer_guards.1
  · rw [reflect_p, abs_neg, reflect_decrease]
    exact h.outer_guards.2

theorem Strict.reverse_z (h : P.Strict) (j : Fin m) :
    P.reverse.z j.rev.castSucc.succ = -P.z j.castSucc.succ := by
  rw [z_trial, h.z_trial_right, B, A, Pattern.reverse, Fin.rev_castSucc, Fin.rev_rev,
    reverse_dst, Symmetry.reverse_z]

theorem reflect_z (P : Pattern m) (j : Fin m) :
    P.reflect.z j.castSucc.succ = -P.z j.castSucc.succ :=
  (P.reflect.z_trial j).trans ((Symmetry.reflect_z _).trans (congrArg Neg.neg (P.z_trial j).symm))

def Strict.reverseFree (h : P.Strict) (j : P.FreeTrial) : P.reverse.FreeTrial :=
  ⟨j.val.rev, by rw [h.reverse_z, abs_neg]; exact j.property⟩

def reflectFree (j : P.FreeTrial) : P.reflect.FreeTrial :=
  ⟨j.val, by rw [reflect_z, abs_neg]; exact j.property⟩

@[simp] theorem Strict.reverseFree_val (h : P.Strict) (j : P.FreeTrial) :
    (h.reverseFree j).val = j.val.rev := rfl

@[simp] theorem reflectFree_val (j : P.FreeTrial) : (reflectFree j).val = j.val := rfl

theorem Strict.reverse_turns (h : P.Strict) (j : P.FreeTrial) :
    P.reverse.p (h.reverseFree j).val.castSucc = P.p j.val.succ ∧
    P.reverse.p (h.reverseFree j).val.succ = P.p j.val.castSucc := by
  simp only [reverseFree_val, reverse_p, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, and_self]

theorem reflect_turns (j : P.FreeTrial) :
    P.reflect.p (reflectFree j).val.castSucc = -P.p j.val.castSucc ∧
    P.reflect.p (reflectFree j).val.succ = -P.p j.val.succ :=
  ⟨P.reflect_p _, P.reflect_p _⟩

theorem forall_moves (P : Pattern m) {q : MoveStep → Prop}
    (hf : ∀ f, q (P f).face) (ht : ∀ j : Fin m, q ((P j.castSucc).trial (P j.succ))) :
    ∀ a ∈ P.moves, q a := by
  induction m with
  | zero => simpa only [moves, List.forall_mem_singleton] using hf 0
  | succ n ih =>
    rw [moves, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨hf 0, ht 0, ih (fun i => P i.succ) (fun i => hf i.succ) (fun j => ht j.succ)⟩

theorem Strict.trial_valid (h : P.Strict) (j : Fin m) :
    ((P j.castSucc).trial (P j.succ)).IsValid := by
  have ht := h.trials j
  refine ⟨h.weight_pos _, h.weight_pos _, (h.interior j).1, (h.interior j).2,
    ht.direction, ht.order, ht.width, ht.label, ?_⟩
  have hh := ht.height
  unfold μ trialMu at hh
  rw [← ht.direction]
  linear_combination hh

def Strict.word (h : P.Strict) : PhysWord where
  moves := P.moves
  hcomp := P.composable (P.valid_faces h.isEntry h.isExit h.trial_valid h.weight_pos
    (fun f => (h.faces f).height) (fun f => (h.faces f).guard)) h.trial_valid
  hhead := ⟨_, P.endpoints.1, h.isEntry⟩
  hlast := ⟨_, P.endpoints.2, h.isExit⟩

theorem Strict.candidate (h : P.Strict) : IsCandidate h.word := by
  refine ⟨P.shape.2, ?_⟩
  refine P.forall_moves ?_ ?_
  · exact fun f => ⟨h.decrease f, (h.faces f).residual⟩
  · exact h.increase

end Pattern

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}

theorem transport (h : Attainment V k v P W) {Q : Pattern (k - 1)} (hq : Q.Strict)
    (hs : Q.S = P.S) (hd : Q.D = P.D) (hx : Q.X = P.X) :
    Attainment V k v Q hq.word := by
  have ht : Q.D = v * Q.X := by rw [hd, hx, h.total]
  refine ⟨h.first, hq, rfl, hq.candidate, ?_, ?_, hs.trans h.normalized,
    h.floor.trans_eq hx.symm, ht⟩
  · obtain ⟨_, hx', hd'⟩ := Pattern.totals (W := hq.word) rfl hq.toFeasible
    rw [PhysWord.PassesAt, hd', hx', ht]
    exact (mul_lt_mul_of_pos_right h.first.levels.1 hq.X_pos).not_ge
  · exact (Q.sums hq.faces).1.trans (Nat.sub_add_cancel (le_trans (by decide) h.first.two_le))

theorem reverse (h : Attainment V k v P W) :
    Attainment V k v P.reverse h.strict.reverse.word :=
  h.transport h.strict.reverse P.reverse_S P.reverse_D
    (P.reverse_X fun j => (h.strict.trials j).direction)

theorem reflect (h : Attainment V k v P W) :
    Attainment V k v P.reflect h.strict.reflect.word :=
  h.transport h.strict.reflect P.reflect_S P.reflect_D P.reflect_X

theorem orient_free_trial (h : Attainment V k v P W) (lo : 159 / 100 ≤ V)
    (j : P.FreeTrial) :
    ∃ Q : Pattern (k - 1), ∃ U, Attainment V k v Q U ∧
      ∃ i : Q.FreeTrial, Q.Tight i.val.castSucc ∧ 0 < Q.p i.val.castSucc := by
  obtain ⟨Q, U, hq, i, ht⟩ : ∃ Q : Pattern (k - 1), ∃ U, Attainment V k v Q U ∧
      ∃ i : Q.FreeTrial, Q.Tight i.val.castSucc := by
    rcases h.free_trial_tight_neighbor lo j with hl | hr
    · exact ⟨P, W, h, j, hl⟩
    · refine ⟨P.reverse, _, h.reverse, h.strict.reverseFree j, ?_⟩
      rw [Pattern.reverse_tight, h.strict.reverseFree_val, Fin.rev_castSucc, Fin.rev_rev]
      exact hr
  rcases lt_or_ge 0 (Q.p i.val.castSucc) with hp | hn
  · exact ⟨Q, U, hq, i, ht, hp⟩
  · refine ⟨Q.reflect, _, hq.reflect, Pattern.reflectFree i, (Q.reflect_tight _).mpr ht, ?_⟩
    rw [Pattern.reflectFree_val, Pattern.reflect_p, ← abs_of_nonpos hn, ht]
    exact sub_pos.mpr (hq.strict.decrease _)

end Attainment

end

end DelaunayDirect.SaturatedTrials
