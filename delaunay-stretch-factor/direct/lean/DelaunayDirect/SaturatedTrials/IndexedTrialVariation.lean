import DelaunayDirect.SaturatedTrials.TrialVariation
import DelaunayDirect.SaturatedTrials.Variations

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology Function

noncomputable section

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def curve (ξ : ℝ) : Variables m :=
  (update P.coords.1 t.val (t.jHat ξ), update P.coords.2.1 t.val (t.iHat ξ),
    update (update P.p t.left (P.p t.left - t.Δi ξ)) t.right (P.p t.right + t.Δq ξ),
    P.φ 0 + t.Δi ξ)

def ratio (ξ : ℝ) := update P.z t.slot (t.zHat ξ)

theorem curve_zero (hp : P.Strict) : t.curve 0 = P.coords := by
  simp only [curve, t.jHat_zero hp, t.iHat_zero, t.Δi_zero, t.Δq_zero hp, sub_zero,
    add_zero, coords, i, j, left, right, update_eq_self]

theorem ratio_zero (hp : P.Strict) : t.ratio 0 = P.z := by
  rw [ratio, t.zHat_zero hp, z, update_eq_self]

theorem pattern_zero (hp : P.Strict) :
    (t.curve 0).pattern (P 0).w (t.ratio 0) = P := by
  rw [t.curve_zero hp, t.ratio_zero hp, hp.coords_pattern]

theorem tendsto_curve (hp : P.Strict) : Tendsto t.curve (𝓝 0) (𝓝 P.coords) := by
  have h := (t.eventually_variation hp).self_of_nhds
  have hd := t.smooth_Δi.continuous.continuousAt (x := 0)
  rw [← t.curve_zero hp]
  change ContinuousAt t.curve 0
  unfold curve
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
  · exact continuousAt_const.update _ h.smooth_jHat.continuousAt
  · exact continuousAt_const.update _ t.smooth_iHat.continuous.continuousAt
  · exact (continuousAt_const.update _ (continuousAt_const.sub hd)).update _
      (continuousAt_const.add h.smooth_Δq.continuousAt)
  · exact continuousAt_const.add hd

theorem tendsto_ratio (hp : P.Strict) : Tendsto t.ratio (𝓝 0) (𝓝 P.z) := by
  rw [← t.ratio_zero hp]
  exact (continuousAt_const.update t.slot
    (t.eventually_variation hp).self_of_nhds.smooth_zHat.continuousAt).tendsto

theorem curve_A_right (ξ : ℝ) : (t.curve ξ).A t.right = t.jHat ξ := by
  simp only [right, Variables.A_succ, curve, update_self]

theorem curve_B_left (ξ : ℝ) : (t.curve ξ).B t.left = t.iHat ξ := by
  simp only [left, Variables.B_castSucc, curve, update_self]

theorem curve_A_other (hp : P.Feasible) (ξ : ℝ) {f : Fin (m + 1)} (hf : f ≠ t.right) :
    (t.curve ξ).A f = P.A f := by
  cases f using Fin.cases with
  | zero => rw [Variables.A_zero, hp.apex_angles.1]
  | succ u =>
    simp only [Variables.A_succ, curve, update_of_ne (show u ≠ t.val from fun h => hf (h ▸ rfl))]
    rfl

theorem curve_B_other (hp : P.Feasible) (ξ : ℝ) {f : Fin (m + 1)} (hf : f ≠ t.left) :
    (t.curve ξ).B f = P.B f := by
  cases f using Fin.lastCases with
  | last => rw [Variables.B_last, hp.apex_angles.2]
  | cast u =>
    simp only [Variables.B_castSucc, curve, update_of_ne (show u ≠ t.val from fun h => hf (h ▸ rfl))]
    rfl

theorem curve_p_left (ξ : ℝ) : (t.curve ξ).p t.left = P.p t.left - t.Δi ξ := by
  simp only [Variables.p, curve, update_of_ne (show t.left ≠ t.right from Fin.castSucc_lt_succ.ne),
    update_self]

theorem curve_p_right (ξ : ℝ) : (t.curve ξ).p t.right = P.p t.right + t.Δq ξ := by
  simp only [Variables.p, curve, update_self]

theorem curve_p_other (ξ : ℝ) {f : Fin (m + 1)} (hl : f ≠ t.left) (hr : f ≠ t.right) :
    (t.curve ξ).p f = P.p f := by
  simp only [Variables.p, curve, update_of_ne hr, update_of_ne hl]

theorem ratio_slot (ξ : ℝ) : t.ratio ξ t.slot = t.zHat ξ := update_self ..

theorem ratio_other (ξ : ℝ) {d : Fin (m + 2)} (hd : d ≠ t.slot) :
    t.ratio ξ d = P.z d := update_of_ne hd _ _

theorem curve_dir (hp : P.Feasible) (ξ : ℝ) :
    (t.curve ξ).dir = fun d =>
      if d < t.slot then P.φ d + t.Δi ξ
      else if t.slot < d then P.φ d + t.Δq ξ else P.φ d := by
  apply Variables.dir_eq
  · rw [ite_eq_left (Fin.succ_pos t.left)]
    rfl
  intro f
  by_cases hl : f = t.left
  · subst f
    rw [t.curve_p_left, ite_eq_right (lt_irrefl t.slot), ite_eq_right (lt_irrefl t.slot),
      ite_eq_left (show t.left.castSucc < t.slot from Fin.castSucc_lt_succ)]
    linear_combination hp.turn t.left
  by_cases hr : f = t.right
  · subst f
    have h : t.slot < t.right.succ := Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ
    rw [t.curve_p_right, ite_eq_right h.not_gt, ite_eq_left h, ← t.right_slot,
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    linear_combination hp.turn t.right
  rw [t.curve_p_other ξ hl hr]
  rcases lt_or_gt_of_ne hl with hf | hf
  · have h : f.succ < t.slot := Fin.succ_lt_succ_iff.mpr hf
    rw [ite_eq_left h, ite_eq_left (Fin.castSucc_lt_succ.trans h), add_sub_add_right_eq_sub, hp.turn]
  · have h : t.slot < f.castSucc := by
      rw [← t.right_slot, Fin.castSucc_lt_castSucc_iff]
      exact lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hf) (Ne.symm hr)
    have hs := h.trans Fin.castSucc_lt_succ
    rw [ite_eq_right hs.not_gt, ite_eq_left hs, ite_eq_right h.not_gt, ite_eq_left h,
      add_sub_add_right_eq_sub, hp.turn]

theorem dir_before (hp : P.Feasible) (ξ : ℝ) {d : Fin (m + 2)} (hd : d < t.slot) :
    (t.curve ξ).dir d = P.φ d + t.Δi ξ := by
  simp only [t.curve_dir hp, ite_eq_left hd]

theorem dir_slot (hp : P.Feasible) (ξ : ℝ) : (t.curve ξ).dir t.slot = t.φ := by
  simp only [t.curve_dir hp, lt_self_iff_false, ite_false, φ]

theorem dir_after (hp : P.Feasible) (ξ : ℝ) {d : Fin (m + 2)} (hd : t.slot < d) :
    (t.curve ξ).dir d = P.φ d + t.Δq ξ := by
  simp only [t.curve_dir hp, ite_eq_right hd.not_gt, ite_eq_left hd]

theorem curve_weight (hp : P.Strict) (ξ : ℝ) (f : Fin (m + 1)) :
    (t.curve ξ).weight (P 0).w f =
      if f ≤ t.left then (P f).w else t.rHat ξ / t.r * (P f).w := by
  induction f using Fin.induction with
  | zero => rw [Variables.weight_zero, ite_eq_left (Fin.zero_le _)]
  | succ u ih =>
    rw [Variables.weight_succ, ih]
    by_cases hu : u = t.val
    · subst u
      have hw : (P t.right).w = t.r * (P t.left).w :=
        (div_mul_cancel₀ _ (t.leftWeight_pos hp).ne').symm
      have hlt : t.left < t.right := Fin.castSucc_lt_succ
      rw [ite_eq_left le_rfl, ite_eq_right hlt.not_ge, t.curve_B_left, t.curve_A_right,
        hw, ← mul_assoc _ t.r, div_mul_cancel₀ _ (t.r_pos hp).ne', rHat,
        mul_div_assoc, mul_comm]
    have hl : u.castSucc ≠ t.left := (Fin.castSucc_injective _).ne hu
    have hr : u.succ ≠ t.right := (Fin.succ_injective _).ne hu
    rw [t.curve_B_other hp.toFeasible ξ hl, t.curve_A_other hp.toFeasible ξ hr,
      hp.weight_recurrence u]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [ite_eq_left (Fin.castSucc_le_castSucc_iff.mpr h.le),
        ite_eq_left (Fin.succ_le_castSucc_iff.mpr h)]
    · have hb : t.left < u.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
      rw [ite_eq_right hb.not_ge, ite_eq_right (hb.trans Fin.castSucc_lt_succ).not_ge,
        mul_assoc, mul_div_assoc]

theorem weight_before (hp : P.Strict) (ξ : ℝ) {f : Fin (m + 1)} (hf : f ≤ t.left) :
    (t.curve ξ).weight (P 0).w f = (P f).w := by
  rw [t.curve_weight hp, ite_eq_left hf]

theorem weight_after (hp : P.Strict) (ξ : ℝ) {f : Fin (m + 1)} (hf : t.right ≤ f) :
    (t.curve ξ).weight (P 0).w f = t.rHat ξ / t.r * (P f).w := by
  rw [t.curve_weight hp, ite_eq_right (Fin.castSucc_lt_iff_succ_le.mpr hf).not_ge]

theorem residual_zero (hp : P.Strict) {ξ : ℝ} (hξ : t.VariationAt ξ) (f : Fin (m + 1)) :
    faceResidual (t.curve ξ).A (t.curve ξ).B (t.curve ξ).p (t.ratio ξ) f = 0 := by
  have hb := hp.residual_zero f
  unfold faceResidual at hb ⊢
  by_cases hl : f = t.left
  · subst f
    rw [t.curve_p_left, t.curve_B_left, t.curve_A_other hp.toFeasible ξ Fin.castSucc_lt_succ.ne,
      t.ratio_slot, t.ratio_other ξ (show t.left.castSucc ≠ t.slot from Fin.castSucc_lt_succ.ne),
      hξ.label, z, i, slot]
    linear_combination hb
  rw [t.curve_B_other hp.toFeasible ξ hl, t.ratio_other ξ ((Fin.succ_injective _).ne hl)]
  by_cases hr : f = t.right
  · subst f
    rw [t.curve_p_right, t.curve_A_right, t.right_slot, t.ratio_slot, Δq, z, j]
    rw [t.right_slot] at hb
    linear_combination hb
  have hd : f.castSucc ≠ t.slot := by
    rw [← t.right_slot]
    exact (Fin.castSucc_injective _).ne hr
  rw [t.curve_p_other ξ hl hr, t.curve_A_other hp.toFeasible ξ hr, t.ratio_other ξ hd]
  exact hb

theorem cost_zero (hp : P.Strict) {ξ : ℝ} (hξ : t.VariationAt ξ) :
    (t.curve ξ).cost (P 0).w (t.ratio ξ) = 0 := by
  simp [Variables.cost, t.residual_zero hp hξ]

theorem ratio_bounds (hp : P.Strict) {ξ : ℝ} (hξ : t.VariationAt ξ) :
    LabelBounds (t.ratio ξ) := by
  refine ⟨?_, ?_, fun u => ?_⟩
  · rw [t.ratio_other ξ (Fin.succ_ne_zero t.left).symm, P.z_zero]
  · rw [t.ratio_other ξ, P.z_last]
    rw [← t.right_slot]
    exact (Fin.castSucc_ne_last _).symm
  · by_cases hu : u.castSucc.succ = t.slot
    · rw [hu, t.ratio_slot]
      exact hξ.free.le
    · rw [t.ratio_other ξ hu]
      exact hp.z_bound _

theorem left_turn (hp : P.Feasible) (ht : P.Tight t.left) (hl : 0 < P.p t.left) (ξ : ℝ) :
    (t.curve ξ).p t.left = (t.curve ξ).A t.left - (t.curve ξ).B t.left := by
  rw [t.curve_p_left, (abs_of_pos hl).symm.trans ht, t.curve_B_left,
    t.curve_A_other hp ξ Fin.castSucc_lt_succ.ne, iHat, i]
  ring

theorem right_turn (hp : P.Feasible) (hr : P.Tight t.right) {ξ : ℝ} (hξ : t.VariationAt ξ) :
    (t.curve ξ).p t.right = t.τ * ((t.curve ξ).A t.right - (t.curve ξ).B t.right) := by
  rw [t.curve_p_right, hr.turn, hξ.tight hr, t.curve_A_right,
    t.curve_B_other hp ξ Fin.castSucc_lt_succ.ne', jHat, j, τ]
  ring

theorem eventually_guards (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    ∀ᶠ ξ in 𝓝 0, (t.curve ξ).Guards := by
  have hc := t.tendsto_curve hp
  have hd := hc.eventually hp.eventually_decrease
  unfold Variables.Guards
  refine eventually_all.mpr fun f => ?_
  by_cases hfl : f = t.left
  · subst f
    filter_upwards [hd] with ξ h
    rw [t.left_turn hp.toFeasible ht hl, abs_of_pos (sub_pos.mpr (h _))]
  by_cases hfr : f = t.right
  · subst f
    by_cases hr : P.Tight t.right
    · filter_upwards [hd, t.eventually_variation hp] with ξ h hξ
      rw [t.right_turn hp.toFeasible hr hξ, abs_mul, t.abs_τ, one_mul,
        abs_of_pos (sub_pos.mpr (h _))]
    · have hs : ∀ᶠ q in 𝓝 P.coords, |q.p t.right| < q.A t.right - q.B t.right := by
        apply (Variables.continuous_p t.right).abs.continuousAt.eventually_lt
          ((Variables.continuous_A t.right).sub (Variables.continuous_B t.right)).continuousAt
        change |P.coords.p t.right| < P.coords.A t.right - P.coords.B t.right
        rw [hp.coords_A, hp.coords_B, coords_p]
        exact lt_of_le_of_ne (hp.faces _).guard hr
      exact (hc.eventually hs).mono fun _ h => h.le
  exact Eventually.of_forall fun ξ => by
    rw [t.curve_p_other ξ hfl hfr, t.curve_A_other hp.toFeasible ξ hfr,
      t.curve_B_other hp.toFeasible ξ hfl]
    exact (hp.faces f).guard

theorem eventually_physical (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    ∀ᶠ ξ in 𝓝 0,
      let R := (t.curve ξ).pattern (P 0).w (t.ratio ξ)
      ∃ U : PhysWord, R.moves = U.moves ∧ faceCount U.moves = m + 1 ∧
        (∀ f, (R f).dst.alpha = (R f).src.alpha) ∧ U.X_denom = (t.curve ξ).X (P 0).w ∧
        ∀ v, objective v U = (t.curve ξ).smoothPart (P 0).w v := by
  filter_upwards [(t.tendsto_curve hp).eventually hp.eventually_physical,
    t.eventually_guards hp ht hl, t.eventually_variation hp] with ξ hw hg hξ
  intro R
  obtain ⟨U, hm, hx, hn⟩ := hw hg _ (t.ratio_bounds hp hξ)
  have ha (f) : (R f).dst.alpha = (R f).src.alpha := by
    rw [← sub_eq_zero, ← R.residual_eq (t.ratio ξ) f rfl rfl]
    dsimp only [R]
    rw [Variables.pattern_p]
    exact t.residual_zero hp hξ f
  refine ⟨U, hm, hn, ha, hx, fun v => ?_⟩
  have hz : R.penalty = 0 := by simp [Pattern.penalty, ha]
  rw [(Pattern.objective_eq (P := R) hm v).2, hz, sub_zero,
    ← Pattern.denom_eq (P := R) hm, hx]
  rfl

def normalizedObjective (v ξ : ℝ) := (t.curve ξ).smoothPart (P 0).w v / t.leftWeight

end Pattern.FreeTrial

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}
  (h : Attainment V k v P W) (t : P.FreeTrial)
include h

theorem trial_local_max (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    IsLocalMax (fun ξ => (t.curve ξ).smoothPart (P 0).w v) 0 := by
  filter_upwards [(t.tendsto_curve h.strict).eventually h.eventually_comparison,
    t.eventually_guards h.strict ht hl, t.eventually_variation h.strict] with ξ hc hg hξ
  have he := hc hg _ (t.ratio_bounds h.strict hξ)
  rw [t.cost_zero h.strict hξ, sub_zero] at he
  rw [t.curve_zero h.strict, h.smoothPart_zero]
  exact he

theorem normalizedObjective_zero : t.normalizedObjective v 0 = 0 := by
  rw [Pattern.FreeTrial.normalizedObjective, t.curve_zero h.strict, h.smoothPart_zero, zero_div]

theorem normalized_local_max (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    IsLocalMax (t.normalizedObjective v) 0 := by
  filter_upwards [h.trial_local_max t ht hl] with ξ hξ
  exact div_le_div_of_nonneg_right hξ (t.leftWeight_pos h.strict).le

end Attainment

end

end DelaunayDirect.SaturatedTrials
