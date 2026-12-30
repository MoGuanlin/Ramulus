import DelaunayDirect.WordTransfer.Continuations

namespace DelaunayDirect.WordTransfer

open DirectModel Real

noncomputable section

variable {C w w' : ℝ} {s s' : PhysState}

def H (C : ℝ) (s : PhysState) : ℝ :=
  if s.t = π then C * sin s.φ
  else if s.t = 0 then -C * sin s.φ
  else sSup (payoffs C 1 s)

theorem H_entry (he : s.IsEntry) : H C s = C * sin s.φ := by
  rw [H, ite_eq_left he.2.2.1]

theorem H_exit (hx : s.IsExit) : H C s = -C * sin s.φ := by
  rw [H, hx.2.2.1, ite_eq_right pi_ne_zero.symm, ite_eq_left rfl]

theorem H_interior (hi : s.IsInterior) : H C s = sSup (payoffs C 1 s) := by
  rw [H, ite_eq_right hi.2.2.2.1.ne, ite_eq_right hi.2.2.1.ne']

theorem H_isLUB_unit (hpass : ∀ W : PhysWord, W.PassesAt C)
    (hs : s.IsExit ∨ s.IsInterior) : IsLUB (payoffs C 1 s) (H C s) := by
  rcases hs with hx | hi
  · rw [H_exit hx, payoffs_exit C one_pos hx, one_mul]
    exact isLUB_singleton
  · rw [H_interior hi]
    exact isLUB_csSup (payoffs_nonempty C hi) (payoffs_bddAbove hpass hi)

theorem H_isLUB (hpass : ∀ W : PhysWord, W.PassesAt C) (hw : 0 < w)
    (hs : s.IsExit ∨ s.IsInterior) : IsLUB (payoffs C w s) (w * H C s) := by
  rw [payoffs_scale C hw]
  exact (H_isLUB_unit hpass hs).mul_left hw.le

theorem face_apex_identity (hf : IsFaceStep s s') (hap : s.IsExit ∨ s'.IsEntry) :
    s = s' := by
  obtain ⟨hs, hs', hh, hg⟩ := hf
  have ht := sub_nonneg.mp ((abs_nonneg _).trans hg)
  have same : s.t = s'.t ∧ s.e = s'.e := by
    rcases hap with hx | he'
    · rcases hs' with he' | hx' | hi'
      · linarith only [ht, hx.2.2.1, he'.2.2.1, pi_pos]
      · exact ⟨hx.2.2.1.trans hx'.2.2.1.symm, hx.2.2.2.1.trans hx'.2.2.2.1.symm⟩
      · linarith only [ht, hx.2.2.1, hi'.2.2.1]
    · rcases hs with he | hx | hi
      · exact ⟨he.2.2.1.trans he'.2.2.1.symm, he.2.2.2.1.trans he'.2.2.2.1.symm⟩
      · linarith only [ht, hx.2.2.1, he'.2.2.1, pi_pos]
      · linarith only [ht, hi.2.2.2.1, he'.2.2.1]
  rw [same.1, sub_self, abs_nonpos_iff, sub_eq_zero] at hg
  cases s
  cases s'
  rw [PhysState.mk.injEq]
  exact ⟨hg.symm, same.1, same.2, hh⟩

theorem H_face (hpass : ∀ W : PhysWord, W.PassesAt C) (hf : IsFaceStep s s') :
    faceGain s s' + H C s' ≤ H C s := by
  by_cases hap : s.IsExit ∨ s'.IsEntry
  · rw [face_apex_identity hf hap]
    simp [faceGain]
  have ⟨hne, hne'⟩ := not_or.mp hap
  rw [← le_sub_iff_add_le']
  apply (H_isLUB_unit hpass (hf.2.1.resolve_left hne')).2
  intro y hy
  rw [le_sub_iff_add_le']
  rcases hf.1 with he | hx | hi
  · rw [H_entry he]
    exact entry_face_bound hpass he hf hy
  · exact (hne hx).elim
  · exact (H_isLUB_unit hpass (.inr hi)).1 (HasPayoff.face hi hf hy)

theorem H_trial (hpass : ∀ W : PhysWord, W.PassesAt C) (ht : IsTrialStep w w' s s') :
    -C * trialMu w w' s s' * sin s.φ + w' * H C s' ≤ w * H C s := by
  have hin := H_isLUB hpass ht.1 (.inr ht.2.2.1)
  have hout := H_isLUB hpass ht.2.1 (.inr ht.2.2.2.1)
  rw [← le_sub_iff_add_le']
  apply hout.2
  intro y hy
  exact le_sub_iff_add_le'.mpr (hin.1 (HasPayoff.trial ht hy))

end

end DelaunayDirect.WordTransfer
