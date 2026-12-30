import DelaunayDirect.DirectModel
import DelaunayDirect.SaturatedTrials.Scalar

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Set

noncomputable section

def jump : MoveStep → ℝ
  | .face .. => 0
  | .trial w w' s s' => trialMu w w' s s'

def jumps : List MoveStep → ℝ
  | [] => 0
  | m :: ms => jump m + jumps ms

def mass (W : PhysWord) : ℝ := W.w_in + jumps W.moves + W.w_out

def ZeroResidual : MoveStep → Prop
  | .face _ s s' => s'.alpha = s.alpha
  | .trial .. => True

theorem trial_height_bound {w w' : ℝ} {s s' : PhysState} (ht : IsTrialStep w w' s s') :
    w * sin s.t * |s.h - s'.h| ≤ trialMu w w' s s' := by
  obtain ⟨hw, hw', hs, hs', hφ, hle, hx, _, hh⟩ := ht
  have hi : s.t ∈ Ioo 0 π := ⟨hs.2.2.1, hs.2.2.2.1⟩
  have hj : s'.t ∈ Ioo 0 π := ⟨hs'.2.2.1, hs'.2.2.2.1⟩
  have si := sin_pos_of_mem_Ioo hi
  have sj := sin_pos_of_mem_Ioo hj
  let a := (s.h - cos s.φ * cos s.t) / sin s.t
  have ha : |a| ≤ sin s.φ := by
    unfold a
    rw [abs_div, abs_of_pos si, div_le_iff₀ si, abs_le]
    obtain ⟨hl, hu⟩ := hs.2.2.2.2.2
    rw [cos_add] at hl
    rw [cos_sub] at hu
    constructor <;> linarith
  have hsq : cos s.φ ^ 2 + a ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (ha.trans (le_abs_self _))
    linarith [sin_sq_add_cos_sq s.φ]
  have ha₁ : a * sin s.t = s.h - cos s.φ * cos s.t := div_mul_cancel₀ _ si.ne'
  have ha₂ : a * sin s'.t = s'.h - cos s.φ * cos s'.t := by
    rw [← hφ, ← ha₁] at hh
    apply mul_left_cancel₀ hw'.ne'
    rw [← hh, mul_left_comm w', ← hx, mul_left_comm]
  have hb := (height_change_le hsq hle).trans (angle_change_le_cot hi hj hle)
  rw [ha₁, ha₂, add_sub_cancel, add_sub_cancel] at hb
  refine (mul_le_mul_of_nonneg_left hb (mul_pos hw si).le).trans_eq ?_
  unfold trialMu
  rw [mul_sub, hx]
  congr 1
  · rw [← hx]
    field_simp
  · field_simp

private def moment (w : ℝ) (s : PhysState) : ℝ := w * s.h * (π / 2 - s.alpha)

private theorem trial_moment {w w' : ℝ} {s s' : PhysState} (ht : IsTrialStep w w' s s') :
    moment w s - moment w' s' =
    trialMu w w' s s' * ((π / 2 - s.φ) * cos s.φ) - w * s.e * (s.h - s'.h) := by
  obtain ⟨_, _, _, _, hφ, _, _, he, hh⟩ := ht
  unfold moment PhysState.alpha trialMu
  rw [← hφ] at hh ⊢
  linear_combination (π / 2 - s.φ) * hh - s'.h * he

private theorem step_bounds {m : MoveStep} (hm : m.IsValid) :
    0 < m.srcWeight ∧ 0 < m.dstWeight ∧ m.trialXContrib ∈ Icc 0 (jump m) ∧
    (ZeroResidual m → π / 2 * (jump m - m.trialXContrib) ≤
      jump m + moment m.srcWeight m.src - moment m.dstWeight m.dst) := by
  cases m with
  | face w s s' =>
    exact ⟨hm.1, hm.1, ⟨le_rfl, le_rfl⟩, fun hz => by
      change s'.alpha = s.alpha at hz
      simp [jump, MoveStep.trialXContrib, MoveStep.srcWeight, MoveStep.dstWeight,
        MoveStep.src, MoveStep.dst, moment, hz, hm.2.2.2.1]⟩
  | trial w w' s s' =>
    have hb := trial_height_bound hm
    have hs := hm.2.2.1
    have hp := sin_pos_of_pos_of_lt_pi hs.1 hs.2.1
    have hc := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
    have hμ := (mul_nonneg (mul_pos hm.1 hc).le (abs_nonneg _)).trans hb
    refine ⟨hm.1, hm.2.1, ⟨mul_nonneg hμ hp.le, mul_le_of_le_one_right hμ (sin_le_one _)⟩, ?_⟩
    intro _
    have he : w * s.e * (s.h - s'.h) ≤ trialMu w w' s s' := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hm.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.2.2.2.1 hm.1.le)
        (abs_nonneg _)).trans hb
    have hd := mul_le_mul_of_nonneg_left (direction_bound ⟨hs.1.le, hs.2.1.le⟩) hμ
    simp only [jump, MoveStep.trialXContrib, MoveStep.srcWeight, MoveStep.dstWeight,
      MoveStep.src, MoveStep.dst, add_sub_assoc, trial_moment hm]
    linarith only [he, hd]

private theorem list_bounds {ms : List MoveStep} {a b : MoveStep} (hc : IsComposable ms)
    (ha : ms.head? = some a) (hb : ms.getLast? = some b) :
    0 < a.srcWeight ∧ 0 < b.dstWeight ∧ totalTrialX ms ∈ Icc 0 (jumps ms) ∧
    ((∀ m ∈ ms, ZeroResidual m) → π / 2 * (jumps ms - totalTrialX ms) ≤
      jumps ms + moment a.srcWeight a.src - moment b.dstWeight b.dst) := by
  induction ms using IsComposable.induct generalizing a with
  | case1 => simp at ha
  | case2 m =>
    simp at ha hb
    subst a b
    simpa [totalTrialX, jumps] using step_bounds (m := m) hc
  | case3 m n ms ih =>
    simp at ha
    subst a
    rw [List.getLast?_cons_cons] at hb
    obtain ⟨hm, hs, hw, ht⟩ := hc
    obtain ⟨h₁, _, hx, hp⟩ := step_bounds hm
    obtain ⟨_, h₂, hy, hq⟩ := ih ht (a := n) rfl hb
    refine ⟨h₁, h₂, ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩, ?_⟩
    rw [hs, hw] at hp
    intro hz
    rw [jumps, totalTrialX]
    linarith only [hp (hz m (by simp)), hq (fun p h => hz p (List.mem_cons_of_mem _ h))]

theorem word_bounds (W : PhysWord) :
    W.X_denom ∈ Ioc 0 (mass W) ∧
    ((∀ m ∈ W.moves, ZeroResidual m) →
      π / 2 * (mass W - W.X_denom) ≤ jumps W.moves ∧ jumps W.moves < mass W) := by
  obtain ⟨a, ha, hA⟩ := W.hhead
  obtain ⟨b, hb, hB⟩ := W.hlast
  obtain ⟨hw, hw', hx, hp⟩ := list_bounds W.hcomp ha hb
  simp only [PhysWord.X_denom, mass, PhysWord.w_in, PhysWord.w_out,
    PhysWord.φ_in, PhysWord.φ_out, ha, hb]
  constructor
  · exact ⟨add_pos (add_pos_of_pos_of_nonneg
      (mul_pos hw (sin_pos_of_pos_of_lt_pi hA.1 hA.2.1)) hx.1)
      (mul_pos hw' (sin_pos_of_pos_of_lt_pi hB.1 hB.2.1)),
      add_le_add (add_le_add (mul_le_of_le_one_right hw.le (sin_le_one _)) hx.2)
        (mul_le_of_le_one_right hw'.le (sin_le_one _))⟩
  intro hz
  specialize hp hz
  simp only [moment, PhysState.alpha, hA.2.2.2.1, hB.2.2.2.1, add_zero,
    hA.2.2.2.2, hB.2.2.2.2] at hp
  have h₁ := mul_le_mul_of_nonneg_left (direction_bound ⟨hA.1.le, hA.2.1.le⟩) hw.le
  have h₂ := mul_le_mul_of_nonneg_left (direction_bound ⟨hB.1.le, hB.2.1.le⟩) hw'.le
  exact ⟨by linarith only [hp, h₁, h₂], by linarith⟩

theorem denominator_bound (W : PhysWord) (hz : ∀ m ∈ W.moves, ZeroResidual m) :
    π / 2 * (mass W - W.X_denom) ≤ mass W :=
  ((word_bounds W).2 hz).1.trans ((word_bounds W).2 hz).2.le

end

end DelaunayDirect.SaturatedTrials
