import DelaunayDirect.Interfaces

namespace DelaunayDirect.WordTransfer

open DirectModel Real

noncomputable section

variable {C : ℝ} {J : PhysState → ℝ} {s s' : PhysState} {w w' : ℝ}

def trialIndex (C : ℝ) (J : PhysState → ℝ) (s : PhysState) : ℝ :=
  (J s + C * cos s.t * sin s.φ) / sin s.t

def StepBound (C : ℝ) (J : PhysState → ℝ) (m : MoveStep) : Prop :=
  m.faceContrib + m.dstWeight * J m.dst ≤
    m.srcWeight * J m.src + C * m.trialXContrib

theorem StepBound.face (hw : 0 < w) (h : faceGain s s' + J s' ≤ J s) :
    StepBound C J (.face w s s') := by
  change w * faceGain s s' + w * J s' ≤ w * J s + C * 0
  rw [mul_zero, add_zero, ← mul_add]
  exact mul_le_mul_of_nonneg_left h hw.le

theorem StepBound.trial (ht : IsTrialStep w w' s s')
    (h : trialIndex C J s' ≤ trialIndex C J s) :
    StepBound C J (.trial w w' s s') := by
  obtain ⟨hw, _, hs, hs', hφ, _, hx, _⟩ := ht
  have hp := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
  have hp' := sin_pos_of_pos_of_lt_pi hs'.2.2.1 hs'.2.2.2.1
  have hmul : w' * sin s'.t * trialIndex C J s' ≤ w * sin s.t * trialIndex C J s := by
    rw [← hx]
    exact mul_le_mul_of_nonneg_left h (mul_pos hw hp).le
  unfold trialIndex at hmul
  rw [mul_assoc, mul_div_cancel₀ _ hp'.ne', mul_assoc w, mul_div_cancel₀ _ hp.ne', ← hφ] at hmul
  change 0 + w' * J s' ≤ w * J s + C * (trialMu w w' s s' * sin s.φ)
  unfold trialMu
  linarith only [hmul]

theorem telescope {ms : List MoveStep} {first last : MoveStep} (hc : IsComposable ms)
    (hf : ms.head? = some first) (hl : ms.getLast? = some last)
    (hstep : ∀ m ∈ ms, m.IsValid → StepBound C J m) :
    totalFaceGain ms + last.dstWeight * J last.dst ≤
      first.srcWeight * J first.src + C * totalTrialX ms := by
  induction ms generalizing first with
  | nil => cases hf
  | cons m ms ih =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst first
    have hm := hstep m List.mem_cons_self
    cases ms with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst last
      simpa only [totalFaceGain, totalTrialX, add_zero, StepBound] using hm hc
    | cons n ns =>
      obtain ⟨hv, hs, hw, ht⟩ := hc
      rw [List.getLast?_cons_cons] at hl
      have htail := ih ht (first := n) rfl hl (fun k hk => hstep k (List.mem_cons_of_mem _ hk))
      have hhead := hm hv
      rw [StepBound, hs, hw] at hhead
      rw [totalFaceGain, totalTrialX]
      linarith only [hhead, htail]

theorem passes_of_stepBounds (J : PhysState → ℝ)
    (hin : ∀ s : PhysState, s.IsEntry → J s = C * sin s.φ)
    (hout : ∀ s : PhysState, s.IsExit → J s = -C * sin s.φ)
    (W : PhysWord) (hstep : ∀ m ∈ W.moves, m.IsValid → StepBound C J m) :
    W.PassesAt C := by
  obtain ⟨first, hf, he⟩ := W.hhead
  obtain ⟨last, hl, hx⟩ := W.hlast
  have h := telescope W.hcomp hf hl hstep
  rw [hin _ he, hout _ hx] at h
  simp only [PhysWord.PassesAt, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out,
    PhysWord.φ_in, PhysWord.φ_out, hf, hl]
  linarith only [h]

end

end DelaunayDirect.WordTransfer
