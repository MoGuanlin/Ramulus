module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinCrossings
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Topology

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem exists_exit_ne_pins (i : Fin (n + 1)) :
    ∃ k : (D.cell i).Vertex, (k = (D.cell i).exit ∨ k = (D.cell i).upperEnd) ∧
      k ≠ (D.cell i).entry ∧ k ≠ D.secondPin i := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨_, .inl rfl, (D.cell 0).entry_ne_exit.symm, ?_⟩
    rw [D.secondPin_zero]
    exact ne_of_apply_ne (D.cell 0).vertex ((D.cell 0).side_endpoints_ne _)
  | succ r =>
    have hs : D.secondPin r.succ = (D.cell r.succ).lowerStart := by
      simp only [D.secondPin_succ, AuxiliaryCell.lowerStart, ← Fin.succ_castSucc,
        D.d_internal, Option.elim_some]
    rw [hs]
    rcases (D.cell r.succ).advance with hl | hu
    · exact ⟨_, .inl rfl, (D.cell r.succ).entry_ne_exit.symm,
        ((BoundaryRun.steps_pos_iff _ _).mp hl).symm⟩
    · refine ⟨_, .inr rfl, (BoundaryRun.steps_pos_iff _ _).mp hu, ?_⟩
      apply ne_of_apply_ne (D.vertexMap r.succ)
      rw [D.vertexMap_upperEnd, D.vertexMap_lowerStart]
      exact D.boundary.upper_ne_joinLower _ r

variable [NeZero n] {u : Fin (n + 1) → ℂ}

def separatorDisplacementSq (u : Fin (n + 1) → ℂ) : ℝ :=
  ∑ r, (‖D.normalizedUpper u r - (D.separator r).U‖ ^ 2 +
    ‖D.normalizedLower u r - (D.separator r).L‖ ^ 2)

theorem separatorDisplacementSq_nonneg (u : Fin (n + 1) → ℂ) :
    0 ≤ D.separatorDisplacementSq u :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem separatorDisplacementSq_eq_zero_iff_fixed :
    D.separatorDisplacementSq u = 0 ↔ ∀ r, D.normalizedUpper u r = (D.separator r).U ∧
      D.normalizedLower u r = (D.separator r).L := by
  rw [separatorDisplacementSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_true_left, add_eq_zero_iff_of_nonneg
    (sq_nonneg (_ : ℝ)) (sq_nonneg (_ : ℝ)), sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

@[simp] theorem separatorDisplacementSq_zero : D.separatorDisplacementSq 0 = 0 := by
  simp [D.separatorDisplacementSq_eq_zero_iff_fixed, normalizedUpper, normalizedLower]

theorem normalizedUpper_first_eq_iff (hu : ∀ i, u i ≠ -1) :
    D.normalizedUpper u 0 = (D.separator 0).U ↔ D.movedVertex u D.boundary.target = 1 := by
  have hU : (D.separator 0).U ≠ 0 := ne_of_apply_ne Complex.im (D.separator 0).upper.ne'
  rw [normalizedUpper, normalizedVertex, (D.movedVertex_fixed hu).2, div_eq_mul_inv,
    mul_eq_left₀ hU, inv_eq_one]

theorem movedVertex_cuts_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (a : Fin (n + 2)) :
    D.movedVertex u (D.boundary.upperCut a) = D.develop (D.boundary.upperCut a) ∧
    D.movedVertex u (D.boundary.lowerCut a) = D.develop (D.boundary.lowerCut a) := by
  have hf := D.separatorDisplacementSq_eq_zero_iff_fixed.mp h
  have ht := (D.normalizedUpper_first_eq_iff hu).mp (hf 0).1
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp [(D.movedVertex_fixed hu).1]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
  · rw [D.develop_upperCut, D.develop_lowerCut, D.atCut_internal, D.atCut_internal]
    simpa only [normalizedUpper, normalizedLower, normalizedVertex, ht, div_one,
      BoundaryLists.joinUpper, BoundaryLists.joinLower] using hf r
  · simp [Fin.succ_last, ht]

theorem pinTargets_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (i : Fin (n + 1)) :
    D.pinTargets u i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i)) := by
  rw [← D.pinTargets_zero]
  cases i using Fin.cases with
  | zero => rfl
  | succ r =>
    rw [D.pinTargets_succ_eq_join hu, D.pinTargets_succ_eq_join (u := 0) (by simp),
      D.movedVertex_zero]
    obtain ⟨hU, hL⟩ := D.movedVertex_cuts_of_displacement_eq_zero hu h r.castSucc.succ
    exact Prod.ext hU hL

theorem exists_fixed_third_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (i : Fin (n + 1)) :
    ∃ k : (D.cell i).Vertex, k ≠ (D.cell i).entry ∧ k ≠ D.secondPin i ∧
      D.movedCellVertex u i k = (D.cell i).vertex k := by
  obtain ⟨k, hk, ha, hb⟩ := D.exists_exit_ne_pins i
  refine ⟨k, ha, hb, ?_⟩
  rw [← D.movedVertex_vertexMap hu, ← D.develop_vertexMap]
  obtain ⟨hU, hL⟩ := D.movedVertex_cuts_of_displacement_eq_zero hu h i.succ
  rcases hk with rfl | rfl
  · rwa [D.vertexMap_exit]
  · rwa [D.vertexMap_upperEnd]

theorem separatorDisplacementSq_eq_zero_iff (hu : ∀ i, u i ≠ -1)
    (hd : ∀ i, ∀ z ∈ Metric.sphere (D.cell i).center (D.cell i).radius,
      TwoPin.denom ((D.cell i).vertex (D.cell i).entry)
        ((D.cell i).vertex (D.secondPin i)) (u i) z ≠ 0) :
    D.separatorDisplacementSq u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun e => by rw [e, D.separatorDisplacementSq_zero]⟩
  funext i
  obtain ⟨k, ha, hb, hk⟩ := D.exists_fixed_third_of_displacement_eq_zero hu h i
  rw [D.movedCellVertex_of_targets (D.pinTargets_of_displacement_eq_zero hu h i)] at hk
  have hz := hd i _ (Metric.mem_sphere.mpr ((D.cell i).dist_vertex_center k))
  exact (TwoPin.move_eq_self_iff_of_ne hz ((D.cell i).vertex_injective.ne ha)
    ((D.cell i).vertex_injective.ne hb)).mp hk

theorem eventually_separatorDisplacementSq_eq_zero_iff :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.separatorDisplacementSq u = 0 ↔ u = 0 := by
  filter_upwards [D.eventually_pinDomain] with u hu
  exact D.separatorDisplacementSq_eq_zero_iff hu.1 hu.2.2

theorem eventually_separatorDisplacementSq_pos :
    ∀ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ), 0 < D.separatorDisplacementSq u := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [D.eventually_separatorDisplacementSq_eq_zero_iff] with u h hu
  exact (D.separatorDisplacementSq_nonneg u).lt_of_ne (Ne.symm (h.not.mpr hu))

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
