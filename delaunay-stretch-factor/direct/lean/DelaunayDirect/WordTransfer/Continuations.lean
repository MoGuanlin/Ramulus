import DelaunayDirect.WordTransfer.CapFaces

namespace DelaunayDirect.WordTransfer

open DirectModel Real

noncomputable section

variable {C w w' y : ℝ} {s s' : PhysState}

theorem interior_iff_angles :
    s.IsInterior ↔ |s.e| ≤ sin s.t ∧ 0 < arccos s.h ∧ arccos s.h < π ∧
      |s.φ - s.t| < arccos s.h ∧ arccos s.h < s.φ + s.t ∧
      s.φ + s.t < 2 * π - arccos s.h := by
  refine ⟨fun hs => ⟨hs.2.2.2.2.1, interior_angles hs⟩, ?_⟩
  rintro ⟨he, h₀, hπ, hd, hlo, hhi⟩
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  have hh := cos_arccos (arccos_lt_pi.mp hπ).le (arccos_pos.mp h₀).le
  refine ⟨by linarith only [hd₁, hlo], by linarith only [hd₂, hhi],
    by linarith only [hd₂, hlo], by linarith only [hd₁, hhi], he, ?_, ?_⟩
  · rcases le_total (s.φ + s.t) π with h | h
    · exact (cos_lt_cos_of_nonneg_of_le_pi h₀.le h hlo).trans_eq hh
    · rw [← cos_two_pi_sub (s.φ + s.t)]
      exact (cos_lt_cos_of_nonneg_of_le_pi h₀.le (by linarith only [h])
        (by linarith only [hhi])).trans_eq hh
  · rw [← cos_abs]
    exact hh.symm.trans_lt (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le hd)

def entryAt (θ : ℝ) : PhysState := ⟨π - θ, π, 0, cos θ⟩

def exitAt (θ : ℝ) : PhysState := ⟨θ, 0, 0, cos θ⟩

theorem entryAt_isEntry {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π) : (entryAt θ).IsEntry :=
  ⟨sub_pos.mpr hπ, sub_lt_self _ h₀, rfl, rfl, by simp [entryAt, cos_pi_sub]⟩

theorem exitAt_isExit {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π) : (exitAt θ).IsExit :=
  ⟨h₀, hπ, rfl, rfl, rfl⟩

theorem interior_apex_faces (hs : s.IsInterior) :
    let θ := arccos s.h
    (entryAt θ).IsEntry ∧ IsFaceStep (entryAt θ) s ∧
      IsFaceStep s (exitAt θ) ∧ (exitAt θ).IsExit := by
  obtain ⟨h₀, hπ, hd, hlo, hhi⟩ := interior_angles hs
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  obtain ⟨hl, hu⟩ := hs.2.2.2.2.2
  have hh := cos_arccos ((neg_one_le_cos _).trans hl.le) (hu.le.trans (cos_le_one _))
  have hin := entryAt_isEntry h₀ hπ
  have hout := exitAt_isExit h₀ hπ
  have gin : |s.φ - (π - arccos s.h)| < π - s.t :=
    abs_lt.mpr (by constructor <;> linarith only [hd₁, hhi])
  have gout : |arccos s.h - s.φ| < s.t :=
    abs_lt.mpr (by constructor <;> linarith only [hd₂, hlo])
  refine ⟨hin, ⟨.inl hin, .inr (.inr hs), hh, gin.le⟩,
    ⟨.inr (.inr hs), .inr (.inl hout), hh.symm, ?_⟩, hout⟩
  simpa only [exitAt, sub_zero] using gout.le

inductive HasPayoff (C : ℝ) : ℝ → PhysState → ℝ → Prop
  | stop {w : ℝ} {s : PhysState} (hw : 0 < w) (hx : s.IsExit) :
      HasPayoff C w s (-C * (w * sin s.φ))
  | cons (m : MoveStep) {y : ℝ} (hv : m.IsValid) (hi : m.src.IsInterior)
      (tail : HasPayoff C m.dstWeight m.dst y) :
      HasPayoff C m.srcWeight m.src (m.faceContrib - C * m.trialXContrib + y)

def payoffs (C w : ℝ) (s : PhysState) : Set ℝ := {y | HasPayoff C w s y}

theorem HasPayoff.face (hs : s.IsInterior) (hf : IsFaceStep s s')
    (hy : HasPayoff C 1 s' y) : HasPayoff C 1 s (faceGain s s' + y) := by
  simpa only [MoveStep.srcWeight, MoveStep.src, MoveStep.faceContrib, MoveStep.trialXContrib,
    one_mul, mul_zero, sub_zero] using
    HasPayoff.cons (.face 1 s s') ⟨one_pos, hf⟩ hs hy

theorem HasPayoff.trial (ht : IsTrialStep w w' s s') (hy : HasPayoff C w' s' y) :
    HasPayoff C w s (-C * trialMu w w' s s' * sin s.φ + y) := by
  simpa only [MoveStep.srcWeight, MoveStep.src, MoveStep.faceContrib, MoveStep.trialXContrib,
    zero_sub, neg_mul, mul_assoc] using
    HasPayoff.cons (.trial w w' s s') ht ht.2.2.1 hy

theorem hasPayoff_iff_after (m : MoveStep)
    (hv : m.IsValid) (hs : m.dst = s) (hw : m.dstWeight = w) :
    HasPayoff C w s y ↔ ∃ ms last, IsComposable (m :: ms) ∧
      (∀ n ∈ ms, n.src.IsInterior) ∧ (m :: ms).getLast? = some last ∧
      last.dst.IsExit ∧ y = totalFaceGain ms - C * totalTrialX ms -
        C * (last.dstWeight * sin last.dst.φ) := by
  constructor
  · intro hy
    induction hy generalizing m with
    | stop _ hx =>
      refine ⟨[], m, hv, by simp, rfl, hs.symm ▸ hx, ?_⟩
      simp only [totalFaceGain, totalTrialX, hw, hs, mul_zero, sub_zero, zero_sub, neg_mul]
    | cons n hn hi _ ih =>
      obtain ⟨ms, last, hc, his, hl, hx, he⟩ := ih n hn rfl rfl
      refine ⟨n :: ms, last, ⟨hv, hs, hw, hc⟩, List.forall_mem_cons.mpr ⟨hi, his⟩, ?_, hx, ?_⟩
      · rwa [List.getLast?_cons_cons]
      · rw [he, totalFaceGain, totalTrialX]
        ring
  · rintro ⟨ms, last, hc, his, hl, hx, rfl⟩
    subst s w
    induction ms generalizing m with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst last
      have hp : 0 < m.dstWeight := by
        cases m with
        | face => exact hv.1
        | trial => exact hv.2.1
      simpa only [totalFaceGain, totalTrialX, mul_zero, sub_zero, zero_sub, neg_mul]
        using HasPayoff.stop (C := C) hp hx
    | cons n ms ih =>
      obtain ⟨_, hs, hw, ht⟩ := hc
      obtain ⟨hi, his⟩ := List.forall_mem_cons.mp his
      have hn : n.IsValid := by
        cases ms with
        | nil => exact ht
        | cons => exact ht.1
      rw [List.getLast?_cons_cons] at hl
      rw [hs, hw, totalFaceGain, totalTrialX]
      convert HasPayoff.cons n hn hi (ih n hn ht his hl) using 1
      ring

theorem entry_face_bound (hpass : ∀ W : PhysWord, W.PassesAt C)
    (he : s.IsEntry) (hf : IsFaceStep s s') (hy : HasPayoff C 1 s' y) :
    faceGain s s' + y ≤ C * sin s.φ := by
  obtain ⟨ms, last, hc, _, hl, hx, hval⟩ :=
    (hasPayoff_iff_after (.face 1 s s') ⟨one_pos, hf⟩ rfl rfl).mp hy
  let W : PhysWord := ⟨.face 1 s s' :: ms, hc, ⟨_, rfl, he⟩, last, hl, hx⟩
  have hp := hpass W
  simp only [PhysWord.PassesAt, PhysWord.X_denom, PhysWord.w_in, PhysWord.φ_in,
    PhysWord.w_out, PhysWord.φ_out, W, List.head?_cons, hl, totalFaceGain, totalTrialX,
    MoveStep.faceContrib, MoveStep.trialXContrib, MoveStep.srcWeight, MoveStep.src,
    one_mul, zero_add] at hp
  linarith only [hp, hval]

theorem payoffs_nonempty (C : ℝ) (hs : s.IsInterior) : (payoffs C 1 s).Nonempty := by
  obtain ⟨_, _, hf, hx⟩ := interior_apex_faces hs
  exact ⟨_, HasPayoff.face hs hf (.stop one_pos hx)⟩

theorem payoffs_bddAbove (hpass : ∀ W : PhysWord, W.PassesAt C) (hs : s.IsInterior) :
    BddAbove (payoffs C 1 s) := by
  obtain ⟨he, hf, _⟩ := interior_apex_faces hs
  let a := entryAt (arccos s.h)
  refine ⟨C * sin a.φ - faceGain a s, fun _ hy => ?_⟩
  exact le_sub_iff_add_le'.mpr (entry_face_bound hpass he hf hy)

theorem payoffs_exit (C : ℝ) (hw : 0 < w) (hx : s.IsExit) :
    payoffs C w s = {-C * (w * sin s.φ)} := by
  ext y
  change HasPayoff C w s y ↔ y = -C * (w * sin s.φ)
  constructor
  · intro hy
    cases hy with
    | stop => rfl
    | cons m _ hi _ => exact (hi.2.2.1.ne' hx.2.2.1).elim
  · rintro rfl
    exact .stop hw hx

theorem HasPayoff.scale {k : ℝ} (hy : HasPayoff C w s y) (hk : 0 < k) :
    HasPayoff C (k * w) s (k * y) := by
  induction hy with
  | stop hw hx =>
    rw [mul_left_comm k (-C), ← mul_assoc k]
    exact .stop (mul_pos hk hw) hx
  | cons m hv hi _ ih =>
    cases m with
    | face w s s' =>
      have h := HasPayoff.cons (.face (k * w) s s') ⟨mul_pos hk hv.1, hv.2⟩ hi ih
      simpa only [MoveStep.srcWeight, MoveStep.src, MoveStep.faceContrib,
        MoveStep.trialXContrib, mul_zero, sub_zero, mul_add, mul_assoc] using h
    | trial w w' s s' =>
      obtain ⟨hw, hw', hs, hs', hφ, ht, hx, he, hh⟩ := hv
      have htrial : IsTrialStep (k * w) (k * w') s s' := by
        refine ⟨mul_pos hk hw, mul_pos hk hw', hs, hs', hφ, ht, ?_, ?_, ?_⟩ <;>
          rw [mul_assoc, mul_assoc k w']
        · exact congrArg (k * ·) hx
        · exact congrArg (k * ·) he
        · exact congrArg (k * ·) hh
      have hμ : trialMu (k * w) (k * w') s s' = k * trialMu w w' s s' := by
        simp only [trialMu, mul_sub, mul_assoc]
      have h := HasPayoff.cons (.trial (k * w) (k * w') s s') htrial hi ih
      simpa only [MoveStep.srcWeight, MoveStep.src, MoveStep.faceContrib,
        MoveStep.trialXContrib, hμ, zero_sub, mul_add, mul_neg, mul_assoc,
        mul_left_comm k C] using h

theorem payoffs_scale (C : ℝ) (hw : 0 < w) (s : PhysState) :
    payoffs C w s = (fun y => w * y) '' payoffs C 1 s := by
  ext y
  simp only [payoffs, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨w⁻¹ * y, ?_, mul_inv_cancel_left₀ hw.ne' y⟩
    simpa only [inv_mul_cancel₀ hw.ne'] using hy.scale (inv_pos.mpr hw)
  · rintro ⟨z, hz, rfl⟩
    simpa only [mul_one] using hz.scale hw

end

end DelaunayDirect.WordTransfer
