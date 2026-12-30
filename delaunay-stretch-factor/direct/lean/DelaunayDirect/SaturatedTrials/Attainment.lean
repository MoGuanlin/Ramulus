import DelaunayDirect.Interfaces
import DelaunayDirect.SaturatedTrials.Normalization

namespace DelaunayDirect.SaturatedTrials

open DirectModel Interfaces Real Set Filter Topology

theorem ratio_le_iff (W : PhysWord) {v : ℝ} : ratio W ≤ v ↔ W.PassesAt v :=
  div_le_iff₀ (word_bounds W).1.1

private theorem exit_has_face {l : List MoveStep} (hc : IsComposable l)
    (hx : ∃ m, l.getLast? = some m ∧ m.dst.IsExit) : 0 < faceCount l := by
  induction l using IsComposable.induct with
  | case1 => exact False.elim hc
  | case2 m =>
    simp at hx
    cases m with
    | face => simp [faceCount, MoveStep.isFace]
    | trial => exact False.elim (hc.2.2.2.1.2.2.1.ne' hx.2.2.1)
  | case3 m n l ih =>
    simp only [List.getLast?_cons_cons] at hx
    exact Nat.add_pos_right _ (ih hc.2.2.2 hx)

theorem two_le_faceCount {V : ℝ} (hV : 159 / 100 ≤ V) {W : PhysWord}
    (hf : ¬W.PassesAt V) : 2 ≤ faceCount W.moves := by
  obtain ⟨m, hm, he⟩ := W.hhead
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hm
  have hc := W.hcomp
  have hx := W.hlast
  rw [hl] at hc hx ⊢
  cases m with
  | trial w w' s s' =>
    have ht : IsTrialStep w w' s s' := by cases l <;> [exact hc; exact hc.1]
    exact False.elim (ht.2.2.1.2.2.2.1.ne he.2.2.1)
  | face w s s' =>
    cases l with
    | cons n l =>
      simp only [List.getLast?_cons_cons] at hx
      exact Nat.add_le_add_left (exit_has_face hc.2.2.2 hx) 1
    | nil =>
      simp at hx
      change s.IsEntry at he
      change s'.IsExit at hx
      have hφ : s'.φ = π - s.φ := by
        apply strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.1.le⟩
          ⟨sub_nonneg.mpr he.2.1.le, sub_le_self _ he.1.le⟩
        rw [cos_pi_sub, ← hx.2.2.2.2, ← he.2.2.2.2, hc.2.2.2.1]
      apply False.elim ∘ hf
      simp [PhysWord.PassesAt, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out,
        PhysWord.φ_in, PhysWord.φ_out, hl, totalFaceGain, totalTrialX, MoveStep.srcWeight,
        MoveStep.dstWeight, MoveStep.src, MoveStep.dst, MoveStep.faceContrib,
        MoveStep.trialXContrib, faceGain, PhysState.alpha, he.2.2.1, hx.2.2.1,
        he.2.2.2.1, hx.2.2.2.1, hφ, sin_pi_sub]
      linarith only [mul_le_mul_of_nonneg_left (apex_bound hV ⟨he.1.le, he.2.1.le⟩) hc.1.le]

structure FirstFailure (V : ℝ) (k : ℕ) (v : ℝ) : Prop where
  minimal : IsLeast {n | ∃ W : PhysWord, faceCount W.moves = n ∧ ¬W.PassesAt V} k
  two_le : 2 ≤ k
  supremum : IsLUB {r | ∃ W : PhysWord, faceCount W.moves ≤ k ∧ ratio W = r} v
  levels : V < v ∧ v ≤ U0_cap ∧ U0_cap < 8 / 5

theorem first_failure (cap : ∀ W : PhysWord, W.PassesAt U0_cap)
    {V : ℝ} (lo : 159 / 100 ≤ V) (W : PhysWord) (hf : ¬W.PassesAt V) :
    ∃ k v, FirstFailure V k v := by
  classical
  have ex : ∃ n, ∃ U : PhysWord, faceCount U.moves = n ∧ ¬U.PassesAt V :=
    ⟨_, W, rfl, hf⟩
  let k := Nat.find ex
  obtain ⟨U, hk, hu⟩ := Nat.find_spec ex
  let R := {r | ∃ W : PhysWord, faceCount W.moves ≤ k ∧ ratio W = r}
  have hmem : ratio U ∈ R := ⟨U, hk.le, rfl⟩
  have hcap : U0_cap ∈ upperBounds R := by
    rintro _ ⟨T, _, rfl⟩
    exact (ratio_le_iff T).mpr (cap T)
  have hs := isLUB_csSup (show R.Nonempty from ⟨_, hmem⟩) ⟨_, hcap⟩
  have hlt := lt_of_not_ge (mt (ratio_le_iff U).mp hu)
  exact ⟨k, sSup R, ⟨Nat.find_spec ex, fun _ hn => Nat.find_min' ex hn⟩,
    (two_le_faceCount lo hu).trans hk.le, hs, hlt.trans_le (hs.1 hmem), hs.2 hcap,
    by norm_num [U0_cap]⟩

theorem denom_floor_pos : 0 < 1 - 2 / π :=
  sub_pos.mpr ((div_lt_one pi_pos).mpr (by linarith [pi_gt_three]))

theorem IsCandidate.denom_lower {W : PhysWord} (h : IsCandidate W) (hm : mass W = 1) :
    1 - 2 / π ≤ W.X_denom := by
  have hb := denominator_bound W h.zero
  rw [hm] at hb
  rw [one_sub_div pi_pos.ne', div_le_iff₀ pi_pos]
  linarith

theorem FirstFailure.maximizing_sequence {V v : ℝ} {k : ℕ} (h : FirstFailure V k v)
    (C : MinimalFailureContract) (lo : 159 / 100 ≤ V) :
    ∃ A : ℕ → PhysWord, (∀ n, IsCandidate (A n) ∧ faceCount (A n).moves = k ∧
      mass (A n) = 1 ∧ 1 - 2 / π ≤ (A n).X_denom ∧ V < ratio (A n)) ∧
      Tendsto (fun n => ratio (A n)) atTop (𝓝 v) := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictMono_tendsto' h.levels.1
  have approx (n : ℕ) : ∃ W : PhysWord, IsCandidate W ∧ faceCount W.moves = k ∧
      mass W = 1 ∧ u n < ratio W := by
    obtain ⟨_, ⟨W, hw, rfl⟩, hf, _⟩ := h.supremum.exists_between (hu n).2
    have hi := (hu n).2.le.trans (h.levels.2.1.trans h.levels.2.2.le)
    obtain ⟨T, ht, ha, hf', hz⟩ := C.zero_residual_min_failure (lo.trans (hu n).1.le) hi W
      (mt (ratio_le_iff W).mpr hf.not_ge)
    obtain ⟨U, hU, hm, hk, hr⟩ := IsCandidate.normalize (W := T) ⟨ha, hz⟩
    have hu' : u n < ratio U := hr.symm ▸ lt_of_not_ge (mt (ratio_le_iff T).mp hf')
    have hfail := mt (ratio_le_iff U).mpr ((hu n).1.trans hu').not_ge
    exact ⟨U, hU, le_antisymm (hk.le.trans (ht.trans hw)) (h.minimal.2 ⟨U, rfl, hfail⟩), hm, hu'⟩
  choose A ha hk hm hr using approx
  refine ⟨A, fun n => ⟨ha n, hk n, hm n, (ha n).denom_lower (hm n), (hu n).1.trans (hr n)⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => (hr n).le) (fun n => h.supremum.1 ⟨A n, (hk n).le, rfl⟩)

end DelaunayDirect.SaturatedTrials
