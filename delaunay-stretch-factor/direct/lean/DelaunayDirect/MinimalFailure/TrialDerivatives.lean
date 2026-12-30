import DelaunayDirect.MinimalFailure.JumpRank
import DelaunayDirect.MinimalFailure.OneSidedTest
import DelaunayDirect.MinimalFailure.TrialDirections

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations DirectionVariation Filter
open JumpPropagation (Trial Exceptional decrease)
open AngleVariation (moveAt trialTerm trial_sum_from)
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {j : Trial p}

namespace TrialVariation

theorem sum_indices (u : Row p) (v : Fin (p.length + 1) → ℝ) :
    ((indices p).map fun i =>
      jump (moveAt u i) * cos (u i.castSucc).2.1 * v i.castSucc).sum =
      ∑ i : Fin p.length, trialTerm cos (moveAt u i) * v i.castSucc := by
  have hn : (indices p).Nodup := (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ hn]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro i _ hi
    have hf : p[i] = true := by simpa [indices] using hi
    simp [moveAt, hf, step, jump]
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : p[i] <;> simp [moveAt, hi, step, trialTerm, MoveStep.src, decode]

theorem velocity_suffix (u : Row p) (k : Fin p.length) (v : ℝ) :
    (∑ i : Fin p.length, trialTerm cos (moveAt u i) *
      (if k.val < i.castSucc.val then v else 0)) =
      v * trialSum cos ((moves p u).drop (k.val + 1)) := by
  rw [← trial_sum_from, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_castSucc, Nat.lt_iff_add_one_le]
  split <;> simp [mul_comm]

theorem weighted_velocities (u : Row p) (n : Neighbors j) :
    weighted cos id (velocities u n) 0 =
      -(u j.1.castSucc).1⁻¹ * Heights.suffix ((moves p u).drop (n.left.val + 1)) (finish u) +
        (u j.1.succ).1⁻¹ * Heights.suffix ((moves p u).drop (n.right.val + 1)) (finish u) := by
  simp only [weighted, velocities, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
    zero_mul, add_zero, id_eq, mul_zero, zero_add]
  rw [sum_indices u (velocity u n)]
  simp only [velocity, Fin.val_last, n.left.isLt, n.right.isLt, ite_true, mul_add,
    Finset.sum_add_distrib, velocity_suffix, Heights.suffix]
  ring

theorem slack_near {a l : ℝ} (ha : |a| < l) (w : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝 0, |a + τ / w| ≤ l := by
  have hc : Continuous (fun τ : ℝ => |a + τ / w|) := by fun_prop
  have hz : |a + 0 / w| < l := by simpa using ha
  exact ((hc.tendsto 0).eventually_lt_const hz).mono fun _ ht => ht.le

theorem admissible_near (n : Neighbors j) (hj : |(base p u).ratio j.1.castSucc| < 1)
    (hl : |(base p u).inc n.left| < decrease u n.left)
    (hr : |(base p u).inc n.right| < decrease u n.right) :
    ∀ᶠ τ in 𝓝 0, Admissible u n τ := by
  filter_upwards [slack_near hj (width u j), slack_near hl (-(u j.1.castSucc).1),
    slack_near hr (u j.1.succ).1] with τ hb h₁ h₂
  exact ⟨hb, by simpa only [div_neg, sub_eq_add_neg] using h₁, h₂⟩

end TrialVariation
open TrialVariation

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (n : Neighbors j)
include h

theorem face_suffix {i : Fin p.length} (hi : p[i] = true) :
    let s := Heights.suffix ((moves p u).drop (i.val + 1)) (finish u)
    s = b (decode (u i.castSucc)) ∧ s = b (decode (u i.succ)) := by
  have hw := h.toScaledWord
  rw [split_face u i hi] at hw
  obtain ⟨hm, hd⟩ := step_at h.path i
  rw [hi, step] at hm hd
  refine ⟨hw.face_balance.symm, hw.face_balance.symm.trans ?_⟩
  rw [← hd]
  exact congrArg ((u i.castSucc).1 * ·) (h.path.move hm).2.2.2.1

theorem trial_moment :
    weighted cos id (velocities u n) 0 =
      (decode (u j.1.succ)).2.h - (decode (u j.1.castSucc)).2.h := by
  rw [weighted_velocities, (h.face_suffix n.left_face).2, (h.face_suffix n.right_face).1,
    n.left_end, n.right_start]
  simp only [b, decode, neg_mul, inv_mul_cancel_left₀ (h.cut_weight_pos _).ne']
  ring

theorem trial_second (δ : ℝ) :
    HasDerivAt (deriv (value V δ u n)) (V * centeredSum (velocities u n)) 0 := by
  have hx := (h.direction_derivatives (velocities_base u n)).2.1
  unfold value
  rw [deriv_const_sub', deriv_const_mul_field']
  exact ((hx.const_mul V).fun_neg).congr_deriv (by ring)

variable (hV : 159 / 100 ≤ V)
include hV

theorem trial_derivatives (δ : ℝ) :
    HasDerivAt (value V δ u n)
      (V * ((decode (u j.1.castSucc)).2.h - (decode (u j.1.succ)).2.h)) 0 ∧
      0 < deriv (deriv (value V δ u n)) 0 := by
  obtain ⟨hd, hxx, neg⟩ := h.direction_derivatives (velocities_base u n)
  rw [h.trial_moment n] at hd
  have hx := neg (h.trial_nonconstant n)
  rw [hxx.deriv, neg_lt_zero] at hx
  rw [(h.trial_second n δ).deriv]
  refine ⟨?_, mul_pos (by linarith only [hV]) hx⟩
  unfold value
  exact ((hd.const_mul V).const_sub _).congr_deriv (by ring)

theorem trial_ray_neg {σ : ℝ} (hσ : σ ≠ 0)
    (ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), Admissible u n (σ * t)) :
    σ * ((decode (u j.1.castSucc)).2.h - (decode (u j.1.succ)).2.h) < 0 := by
  let δ := normalizedExcess V (start u) (moves p u) (finish u)
  obtain ⟨hd, hp⟩ := h.trial_derivatives n hV δ
  have lim : Tendsto (fun t => σ * t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hasDerivAt_const_mul (x := 0) σ).continuousAt.tendsto
  have hm := h.trial_max n hV (mul_zero σ) (lim.mono_left nhdsWithin_le_nhds) ok
  have hd' := hd.comp_of_eq 0 (hasDerivAt_const_mul σ) (mul_zero σ).symm
  have hp' : 0 < deriv (deriv fun t => value V δ u n (σ * t)) 0 := by
    rw [second_mul_zero]
    exact mul_pos (sq_pos_of_ne_zero hσ) hp
  have hs := right_deriv_neg hd' hp' hm
  rw [mul_assoc, mul_comm _ σ] at hs
  exact neg_of_mul_neg_right hs (show 0 ≤ V by linarith only [hV])

theorem trial_saturated_of_slack
    (hl : |(base p u).inc n.left| < decrease u n.left)
    (hr : |(base p u).inc n.right| < decrease u n.right) :
    |(base p u).ratio j.1.castSucc| = 1 := by
  refine (h.ratio_at _).1.eq_or_lt.resolve_right fun hj => ?_
  have hm := h.trial_max n hV (s := id) rfl tendsto_id (admissible_near n hj hl hr)
  obtain ⟨hd, hp⟩ := h.trial_derivatives n hV
    (normalizedExcess V (start u) (moves p u) (finish u))
  exact not_max_of_second_pos hd.continuousAt hp hm

theorem exceptional_tight (e : Exceptional u) :
    let m := h.trial_neighbors e.1
    |(base p u).inc m.left| = decrease u m.left ∨
      |(base p u).inc m.right| = decrease u m.right := by
  intro m
  rcases (h.base_allowed.guard m.left m.left_face).eq_or_lt with h₁ | h₁
  · exact .inl h₁
  rcases (h.base_allowed.guard m.right m.right_face).eq_or_lt with h₂ | h₂
  · exact .inr h₂
  exact (e.2.ne (h.trial_saturated_of_slack m hV h₁ h₂)).elim

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
