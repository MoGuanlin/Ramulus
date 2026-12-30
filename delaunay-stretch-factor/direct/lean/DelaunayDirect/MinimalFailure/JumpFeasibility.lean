import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.DirectionDerivatives
import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.SuffixPrices
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceMoments
import DelaunayDirect.MinimalFailure.FaceDifferential
import DelaunayDirect.MinimalFailure.TightGuard
import DelaunayDirect.MinimalFailure.FaceInterpolation
import DelaunayDirect.MinimalFailure.TightResidual
import DelaunayDirect.MinimalFailure.JumpPropagation
import DelaunayDirect.MinimalFailure.JumpPolar
import DelaunayDirect.MinimalFailure.JumpReconstruction
import DelaunayDirect.MinimalFailure.JumpGroups
import DelaunayDirect.MinimalFailure.JumpLabels

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates JumpPropagation Filter
open scoped Topology
noncomputable section

namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem trial_incident (a : Fin (p.length + 1)) (ha : a ≠ 0) (hb : a ≠ Fin.last p.length) :
    ∃ j : Trial p, a = j.1.castSucc ∨ a = j.1.succ := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
  have lt : i.val + 1 < p.length := (Fin.le_last i.succ).lt_of_ne hb
  cases hi : p[i] with
  | false => exact ⟨⟨i, hi⟩, .inr rfl⟩
  | true =>
    have ht : p[i.val + 1] = false := by
      apply Bool.eq_false_of_not_eq_true
      intro e
      exact List.isChain_iff_getElem.mp h.alternating_pattern i.val lt (hi.trans e.symm)
    exact ⟨⟨⟨i.val + 1, lt⟩, ht⟩, .inl rfl⟩

theorem relabel {ξ : Xi p} (hr : Reconstructed u ξ (recover u ξ)) :
    Reconstructed u ξ (labeled u ξ) := by
  have hs : start (labeled u ξ) = start (recover u ξ) := by
    have e : (u 0).2.2.2.1 = 0 := h.isEntry.2.2.2.1
    simp only [start, labeled, recover, polar, decode, (h.label_apices ξ).1, zero_div, e]
  have hf : finish (labeled u ξ) = finish (recover u ξ) := by
    have e : (u (Fin.last p.length)).2.2.2.1 = 0 := h.isExit.2.2.2.1
    simp only [finish, labeled, recover, polar, decode, (h.label_apices ξ).2, zero_div, e]
  have b := hr.bounds
  refine ⟨hr.affine, hr.positive, ⟨b.weight, b.orient, b.middle, b.decrease, b.order⟩,
    hr.orient, hs.trans hr.entry, hf.trans hr.exit, hr.scaled, hr.face, fun j => ?_⟩
  have t := hr.trial j
  exact ⟨t.orient, t.width, t.jump, t.height, t.cot_lt, t.order⟩

variable (hV : 159 / 100 ≤ V)
include hV

theorem unsaturated_near :
    ∀ᶠ ξ in 𝓝 (base u), ∀ j : Trial p, |(Variations.base p u).ratio j.1.castSucc| ≠ 1 →
      |scaledLabel u ξ j.1.castSucc| < (propagate u j.1.castSucc ξ).1 := by
  refine eventually_all.mpr fun j => eventually_imp_distrib_left.mpr fun ne => ?_
  have hx := h.jump_positive.middle _ (h.trial_cuts j).1 j.1.castSucc_ne_last
  apply ((continuous_scaledLabel u j.1.castSucc).abs.tendsto (base u)).eventually_lt
    ((continuous_propagate u j.1.castSucc).fst.tendsto (base u))
  rw [h.label_base hV, ← h.prescribed_base, prescribed_apply, abs_mul, abs_of_pos hx]
  exact mul_lt_of_lt_one_left hx ((h.ratio_at _).1.lt_of_ne ne)

theorem label_bounds_near :
    ∀ᶠ ξ in 𝓝 (base u), ∀ a, a ≠ 0 → a ≠ Fin.last p.length →
      |scaledLabel u ξ a| ≤ (propagate u a ξ).1 := by
  filter_upwards [h.jump_positive.near, h.unsaturated_near hV] with ξ hp hu a ha hb
  obtain ⟨j, hj⟩ := h.trial_incident a ha hb
  have bound : |scaledLabel u ξ j.1.castSucc| ≤ (propagate u j.1.castSucc ξ).1 := by
    by_cases e : |(Variations.base p u).ratio j.1.castSucc| = 1
    · have hx := hp.middle _ (h.trial_cuts j).1 j.1.castSucc_ne_last
      rw [(h.label_saturated ξ ⟨j, e⟩).2.1, abs_mul, e, one_mul, abs_of_pos hx]
    exact (hu j e).le
  rcases hj with rfl | rfl
  · exact bound
  · rw [label_trial u ξ j, trial u ξ j]
    exact bound

theorem labeled_near :
    ∀ᶠ ξ in 𝓝 (base u), constraints u ξ = (0, 0, 1) →
      let r := labeled u ξ
      Reconstructed u ξ r ∧ Variations.Feasible p r ∧
        NormalizedWord p (start r) (moves p r) (finish r) := by
  filter_upwards [h.reconstruction_near, h.label_bounds_near hV] with ξ hc he eq r
  have raw := hc eq
  have hr : Reconstructed u ξ r := h.relabel raw
  have ha : (start r).2.IsEntry := by rw [hr.entry]; exact h.isEntry
  have hz : (finish r).2.IsExit := by rw [hr.exit]; exact h.isExit
  have hd (i) : D (decode (r i)) = scaledLabel u ξ i := labeled_D (raw.bounds.weight i)
  have mid (i) (hi : i ≠ 0) (hj : i ≠ Fin.last p.length) : (decode (r i)).2.IsInterior := by
    obtain ⟨ht, ht', lo, up⟩ := hr.bounds.middle i hi hj
    have hw : 0 < (decode (r i)).1 := hr.bounds.weight i
    have hx : x (decode (r i)) = (propagate u i ξ).1 := congrArg Prod.fst (hr.scaled i)
    have bound := he i hi hj
    rw [← hd i, ← hx, D, x, abs_mul, abs_of_pos hw] at bound
    exact ⟨(hr.bounds.orient i).1, (hr.bounds.orient i).2, ht, ht',
      (mul_le_mul_iff_right₀ hw).mp bound, lo, up⟩
  have phys (i) : (decode (r i)).2.IsPhysical := by
    by_cases hi : i = 0
    · subst i; exact .inl ha
    by_cases hj : i = Fin.last p.length
    · subst i; exact .inr (.inl hz)
    exact .inr (.inr (mid i hi hj))
  have feasible : Variations.Feasible p r := by
    suffices Runs (start r) (moves p r) (finish r) ∧ ∀ m ∈ moves p r, m.IsValid from
      ⟨hr.bounds, ha, hz, mid, this.1, this.2⟩
    apply Variations.assemble
    intro i
    cases hi : p[i] with
    | true =>
      obtain ⟨hw, hh, _, guard⟩ := hr.face i hi
      exact ⟨⟨hr.bounds.weight _, phys _, phys _, hh, guard⟩, Prod.ext hw rfl⟩
    | false =>
      have ht := hr.trial ⟨i, hi⟩
      obtain ⟨left, right, _⟩ := h.trial_cuts ⟨i, hi⟩
      have same : D (decode (r i.castSucc)) = D (decode (r i.succ)) := by
        rw [hd, hd, label_trial u ξ ⟨i, hi⟩]
      exact ⟨⟨hr.bounds.weight _, hr.bounds.weight _, mid _ left i.castSucc_ne_last,
        mid _ i.succ_ne_zero right, ht.orient, ht.order.le, ht.width, same, ht.height⟩, rfl⟩
  exact ⟨hr, feasible, feasible.word, moves_pattern .., hr.unit⟩

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
