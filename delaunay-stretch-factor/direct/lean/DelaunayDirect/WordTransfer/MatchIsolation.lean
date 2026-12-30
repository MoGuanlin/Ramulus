import DelaunayDirect.WordTransfer.MatchJacobian

namespace DelaunayDirect.WordTransfer.Match

open DirectModel Set

variable {a₀ c x y : ℝ} {V U : ℝ → ℝ → ℝ}

theorem isMatchTriple_iff_column (hE : (c, x, y) ∈ boxE)
    (hV : IsRegularODE a₀ c domR (V c)) :
    IsMatchTriple a₀ c x y (V c) ↔ column V (c, x, y) = 0 := by
  rw [isMatchTriple_iff]
  simp only [hE, hV, true_and, column, Prod.mk_eq_zero]

theorem column_zero_of_match
    (hu : ∀ c ∈ boxI, ∀ W, IsRegularODE a₀ c domR W → ∀ r ∈ domR, W r = V c r)
    {W : ℝ → ℝ} (h : IsMatchTriple a₀ c x y W) : column V (c, x, y) = 0 := by
  obtain ⟨hE, hW, he⟩ := isMatchTriple_iff.mp h
  have hagree : EqOn W (V c) domR := fun r hr => hu c hE.1 W hW r hr
  obtain ⟨hx, hy⟩ := boxE_domR_nhds hE
  have hx' := hagree.eventuallyEq_of_mem hx
  have hy' := hagree.eventuallyEq_of_mem hy
  simp only [column, Prod.mk_eq_zero, M_of, G_of] at he ⊢
  rwa [hx'.eq_of_nhds, hy'.eq_of_nhds, hx'.deriv_eq, hy'.deriv_eq] at he

theorem isolate_match
    (hreg : ∀ c ∈ boxI, IsRegularODE a₀ c domR (V c))
    (hu : ∀ c ∈ boxI, ∀ W, IsRegularODE a₀ c domR W → ∀ r ∈ domR, W r = V c r)
    (hV : HasSensitivity V U)
    (hV' : HasSensitivity (fun c => deriv (V c)) (fun c => deriv (U c)))
    (hJ : ∀ z ∈ boxE, JacobianBound (jacobian V U z))
    (hm : DisplacementBound (column V m)) :
    ∃ C x₀ y₀, (C, x₀, y₀) ∈ interior boxE ∧ IsMatchTriple a₀ C x₀ y₀ (V C) ∧
      (∀ c x y W, IsMatchTriple a₀ c x y W → c = C ∧ x = x₀ ∧ y = y₀) ∧
      dist (C, x₀, y₀) m < ρ / 8 ∧ C_lo15 < C ∧ C < C_hi15 := by
  obtain ⟨⟨C, x₀, y₀⟩, hp, he, huniq, hb⟩ :=
    zero_in_boxE (hasFDerivWithinAt_column hV hV') hJ hm
  have hE := interior_subset hp
  refine ⟨C, x₀, y₀, hp, (isMatchTriple_iff_column hE (hreg C hE.1)).mpr he, ?_, hb⟩
  intro c x y W h
  simpa only [Prod.mk.injEq] using huniq (c, x, y) h.1 (column_zero_of_match hu h)

end DelaunayDirect.WordTransfer.Match
