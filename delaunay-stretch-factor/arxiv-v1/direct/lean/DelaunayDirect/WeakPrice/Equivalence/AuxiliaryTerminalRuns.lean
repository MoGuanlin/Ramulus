module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRuns

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ} {s t i j : Fin (n + 1)}

namespace BoundaryRun

theorem steps_pos_iff (a b : Fin (n + 1)) : 0 < steps a b ↔ a ≠ b := by
  rw [Nat.pos_iff_ne_zero, ne_eq, steps_eq_zero_iff]

theorem steps_eq_steps_iff (a b c : Fin (n + 1)) : steps a b = steps a c ↔ b = c := by
  rw [steps, steps, ← Fin.ext_iff, sub_left_inj]

theorem first_step_counts (hs : s ≠ j) (hs' : s ≠ j + 1) :
    0 < steps s j ∧ 0 < steps (j + 1) s ∧ steps s j + steps (j + 1) s = n :=
  ⟨(steps_pos_iff _ _).mpr hs, (steps_pos_iff _ _).mpr hs'.symm,
    (Nat.add_comm _ _).trans (steps_complement j s)⟩

theorem last_step_counts (ht : t ≠ i) (ht' : t ≠ i + 1) :
    0 < steps (i + 1) t ∧ 0 < steps t i ∧ steps (i + 1) t + steps t i = n :=
  ⟨(steps_pos_iff _ _).mpr ht'.symm, (steps_pos_iff _ _).mpr ht, steps_complement i t⟩

theorem first_vertices (s j k : Fin (n + 1)) :
    (k ∈ range (forward s j) ∨ k ∈ range (backward s (j + 1))) ∧
    (k ∈ range (forward s j) ∧ k ∈ range (backward s (j + 1)) ↔ k = s) := by
  simp only [mem_range_forward, mem_range_backward]
  by_cases hk : k = s
  · subst k
    simp [steps]
  have := steps_complement j s
  have := steps_add_of_ne hk
  omega

theorem last_vertices (i t k : Fin (n + 1)) :
    (k ∈ range (forward (i + 1) t) ∨ k ∈ range (backward i t)) ∧
    (k ∈ range (forward (i + 1) t) ∧ k ∈ range (backward i t) ↔ k = t) := by
  simp only [mem_range_forward, mem_range_backward]
  rw [← steps_eq_steps_iff (i + 1) k t]
  have := steps_complement i k
  have := steps_complement i t
  omega

theorem singleton_vertices (hst : s ≠ t) (k : Fin (n + 1)) :
    (k ∈ range (forward s t) ∨ k ∈ range (backward s t)) ∧
    (k ∈ range (forward s t) ∧ k ∈ range (backward s t) ↔ k = s ∨ k = t) := by
  simp only [mem_range_forward, mem_range_backward]
  by_cases hk : k = s
  · subst k
    simp [steps]
  rw [or_iff_right hk, ← steps_eq_steps_iff s k t]
  have := steps_add_of_ne hk
  have := steps_add_of_ne hst
  omega

theorem first_meet_iff (u : Fin (steps s j + 1)) (v : Fin (steps (j + 1) s + 1)) :
    forward s j u = backward s (j + 1) v ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have e := (first_vertices s j _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩
    exact ⟨forward_injective _ _ ((h.trans e).trans (forward_zero _ _).symm),
      backward_injective _ _ (e.trans (backward_zero _ _).symm)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem last_meet_iff (u : Fin (steps (i + 1) t + 1)) (v : Fin (steps t i + 1)) :
    forward (i + 1) t u = backward i t v ↔ u = Fin.last _ ∧ v = Fin.last _ := by
  constructor
  · intro h
    have e := (last_vertices i t _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩
    exact ⟨forward_injective _ _ ((h.trans e).trans (forward_last _ _).symm),
      backward_injective _ _ (e.trans (backward_last _ _).symm)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem singleton_meet_iff (hst : s ≠ t) (u : Fin (steps s t + 1)) (v : Fin (steps t s + 1)) :
    forward s t u = backward s t v ↔
      (u = 0 ∧ v = 0) ∨ (u = Fin.last _ ∧ v = Fin.last _) := by
  constructor
  · intro h
    rcases (singleton_vertices hst _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩ with e | e
    · exact Or.inl ⟨forward_injective _ _ ((h.trans e).trans (forward_zero _ _).symm),
        backward_injective _ _ (e.trans (backward_zero _ _).symm)⟩
    · exact Or.inr ⟨forward_injective _ _ ((h.trans e).trans (forward_last _ _).symm),
        backward_injective _ _ (e.trans (backward_last _ _).symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem sides_injective_of_meet {a b c d : Fin (n + 1)}
    (hm : ∀ k, k ∈ range (forward a b) ∧ k ∈ range (backward c d) → k = b ∨ k = c) :
    Function.Injective (Sum.elim (forwardSide a b) (backwardSide c d)) := by
  have hl : Function.Injective (forwardSide a b) :=
    (forward_injective a b).comp (Fin.castSucc_injective _)
  have hu : Function.Injective (backwardSide c d) :=
    (backward_injective c d).comp (Fin.succ_injective _)
  apply hl.sumElim hu
  intro x y h
  have hx := (mem_range_forwardSide a b _).mp ⟨x, h⟩
  have hy := (mem_range_backwardSide c d _).mp ⟨y, rfl⟩
  exact (hm _ ⟨hx.1, hy.1⟩).elim hx.2 hy.2

private theorem mem_sides_iff {a b c d : Fin (n + 1)} (hbc : b ≠ c)
    {tip : Fin (n + 1) → Prop}
    (hv : ∀ k, (k ∈ range (forward a b) ∨ k ∈ range (backward c d)) ∧
      (k ∈ range (forward a b) ∧ k ∈ range (backward c d) ↔ tip k))
    (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide a b) (backwardSide c d)) ↔ (k ≠ b ∧ k ≠ c) ∨ tip k := by
  rw [Set.Sum.elim_range, mem_union, mem_range_forwardSide, mem_range_backwardSide, ← (hv k).2]
  have hb : b ∈ range (forward a b) := ⟨_, forward_last a b⟩
  have hc : c ∈ range (backward c d) := ⟨0, backward_zero c d⟩
  have := (hv k).1
  grind only

theorem first_side_partition (hs : s ≠ j) (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide s j) (backwardSide s (j + 1))) ↔ k ≠ j := by
  rw [mem_sides_iff hs.symm (first_vertices s j)]
  grind only

theorem last_side_partition (ht : t ≠ i) (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide (i + 1) t) (backwardSide i t)) ↔ k ≠ i := by
  rw [mem_sides_iff ht (last_vertices i t)]
  grind only

theorem singleton_sides_bijective (hst : s ≠ t) :
    Function.Bijective (Sum.elim (forwardSide s t) (backwardSide s t)) := by
  refine ⟨sides_injective_of_meet (fun k hk => ((singleton_vertices hst k).2.mp hk).symm), ?_⟩
  rw [← range_eq_univ]
  apply eq_univ_of_forall
  intro k
  rw [mem_sides_iff hst.symm (singleton_vertices hst)]
  grind only

end BoundaryRun

open TerminalRefinement BoundaryRun

variable {c : ℂ} {ρ : ℝ} {θ : Fin (n + 1) → ℝ}

namespace Separator.IsSide

variable {d : Separator}

theorem terminal_off_side (hi : d.IsSide c ρ θ i) (hs : (circleMap c ρ (θ s)).im = 0) :
    s ≠ i ∧ s ≠ i + 1 := by
  have hl : circleMap c ρ (θ s) ≠ d.L :=
    fun h => d.lower.ne ((congrArg Complex.im h.symm).trans hs)
  have hu : circleMap c ρ (θ s) ≠ d.U :=
    fun h => d.upper.ne (hs.symm.trans (congrArg Complex.im h))
  rcases Sym2.eq_iff.mp hi with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨fun e => hl (e.symm ▸ h), fun e => hu (e.symm ▸ h')⟩
  · exact ⟨fun e => hu (e.symm ▸ h), fun e => hl (e.symm ▸ h')⟩

theorem first_run_counts (hj : d.IsSide c ρ θ j) (hs : circleMap c ρ (θ s) = 0) :
    0 < steps s j ∧ 0 < steps (j + 1) s ∧ steps s j + steps (j + 1) s = n := by
  obtain ⟨h, h'⟩ := hj.terminal_off_side (s := s) (by rw [hs, Complex.zero_im])
  exact first_step_counts h h'

theorem last_run_counts (hi : d.IsSide c ρ θ i) (ht : circleMap c ρ (θ t) = 1) :
    0 < steps (i + 1) t ∧ 0 < steps t i ∧ steps (i + 1) t + steps t i = n := by
  obtain ⟨h, h'⟩ := hi.terminal_off_side (s := t) (by rw [ht, Complex.one_im])
  exact last_step_counts h h'

theorem first_run_endpoints (hj : d.IsSide c ρ θ j) (hθ : Ordered θ) (hρ : 0 < ρ)
    (hs : circleMap c ρ (θ s) = 0) :
    let v k := circleMap c ρ (θ k)
    (v (forward s j 0) = 0 ∧ v (forward s j (Fin.last _)) = d.L) ∧
    (v (backward s (j + 1) 0) = 0 ∧ v (backward s (j + 1) (Fin.last _)) = d.U) := by
  have hx : ((0 : ℝ) : ℂ) ∈ polygonHull c ρ θ := by
    rw [Complex.ofReal_zero, ← hs]
    exact vertex_mem_polygonHull c ρ θ s
  obtain ⟨hl, hu⟩ := hj.exit_order hθ hρ hx d.interior.1
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hs, hl⟩, hs, hu⟩

theorem last_run_endpoints (hi : d.IsSide c ρ θ i) (hθ : Ordered θ) (hρ : 0 < ρ)
    (ht : circleMap c ρ (θ t) = 1) :
    let v k := circleMap c ρ (θ k)
    (v (forward (i + 1) t 0) = d.L ∧ v (forward (i + 1) t (Fin.last _)) = 1) ∧
    (v (backward i t 0) = d.U ∧ v (backward i t (Fin.last _)) = 1) := by
  have hx : ((1 : ℝ) : ℂ) ∈ polygonHull c ρ θ := by
    rw [Complex.ofReal_one, ← ht]
    exact vertex_mem_polygonHull c ρ θ t
  obtain ⟨hu, hl⟩ := hi.entry_order hθ hρ hx d.interior.2
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hl, ht⟩, hu, ht⟩

end Separator.IsSide

theorem singleton_terminals_ne (hs : circleMap c ρ (θ s) = 0) (ht : circleMap c ρ (θ t) = 1) :
    s ≠ t := by
  rintro rfl
  exact zero_ne_one (hs.symm.trans ht)

theorem singleton_run_endpoints (hs : circleMap c ρ (θ s) = 0) (ht : circleMap c ρ (θ t) = 1) :
    let v k := circleMap c ρ (θ k)
    (v (forward s t 0) = 0 ∧ v (forward s t (Fin.last _)) = 1) ∧
    (v (backward s t 0) = 0 ∧ v (backward s t (Fin.last _)) = 1) := by
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hs, ht⟩, hs, ht⟩

end DelaunayDirect.SaturatedPrice
