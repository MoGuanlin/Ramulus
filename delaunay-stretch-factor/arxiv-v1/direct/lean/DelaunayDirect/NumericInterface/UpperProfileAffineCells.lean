module

public import DelaunayDirect.NumericInterface.UpperProfileAffineEnclosure

@[expose] public section

namespace DelaunayDirect

open Set

namespace ProfileBernstein

def tailDepth (i : ℕ) : ℕ :=
  [169, 309, 607, 1198, 2360, 4812, 9803, 16229].countP (i < ·)

def LeafTests : ℕ → (Fin 8 → ℝ) → Prop
  | 0, c => ∀ j, 0 < c j
  | n + 1, c => (∀ j, 0 < splitLeft c j) ∧ LeafTests n (splitRight c)

variable {n : ℕ} {a b : Fin 8 → ℝ}

theorem LeafTests.cover (h : LeafTests n a) :
    Cover (fun N => ∀ j, 0 < N a j) n LinearMap.id := by
  suffices ∀ M : Module.End ℝ (Fin 8 → ℝ), LeafTests n (M a) →
      Cover (fun N => ∀ j, 0 < N a j) n M from this LinearMap.id h
  clear h
  induction n with
  | zero => exact fun _ ht => ht
  | succ n ih =>
    intro M ht
    rw [LeafTests] at ht
    rw [Cover]
    refine .inr ⟨?_, ih (splitRight ∘ₗ M) ht.2⟩
    cases n with
    | zero => exact ht.1
    | succ =>
      rw [Cover]
      exact .inl ht.1

end ProfileBernstein

open ProfileBernstein ProfileMatch

namespace ODERootData

variable (R : ODERootData)

theorem profileAffineTail_cover :
    (⋃ i : Fin 32672, R.profileAffineCell (96 + i.val)) =
      Icc R.profileAffineCut R.profileAffineWidth := by
  simpa only [show 96 + 32672 = (32768 : ℕ) by rfl, R.profileAffineNode_cut,
    R.profileAffineNode_last] using R.profileAffineCells_cover 96 32672

end ODERootData

structure UpperProfileAffineCellsCert (R : ODERootData) : Prop where
  delta : ∀ i : Fin 32672, ∀ δ ∈ R.profileAffineCell (96 + i.val), 0 < R.profileAffineDelta δ
  rows : ∀ i : Fin 32672,
    let l := R.profileAffineNode (96 + i.val)
    let start := R.profileAffineDelta l - k (R.profileAffineB l) * R.g (R.profileAffineZ l)
    ∃ a m : Fin 8 → ℝ,
      (∀ j, a j ≤ R.profileAffineCorrection j + start + R.profileAffineT j * R.profileAffineDelta l) ∧
      (∀ x ∈ R.profileAffineCell (96 + i.val),
        let dp := R.profileAffineDeltaSlope x
        let deriv := dp + kSlope (R.profileAffineB x) * R.g (R.profileAffineZ x) -
          k (R.profileAffineB x) * ODERootData.profileAffineBeta * R.gSlope (R.profileAffineZ x)
        ∀ j, m j ≤ deriv + R.profileAffineT j * dp) ∧
      LeafTests (tailDepth (96 + i.val)) (lowerRow R.profileAffineStep a m)

namespace UpperProfileAffineCellsCert

variable {R : ODERootData} (A : UpperProfileAffineCellsCert R) {δ t b q : ℝ}
include A

theorem profileAffineF_pos_cell (i : Fin 32672) (hδ : δ ∈ R.profileAffineCell (96 + i.val))
    (ht : t ∈ Icc 0 R.profileD) : 0 < R.profileAffineF δ t := by
  obtain ⟨a, m, ha, hm, hc⟩ := A.rows i
  refine R.profileAffineF_pos_of_cell (i := 96 + i.val) (by omega) ?_ ?_ hc.cover hδ ht
  · intro j
    rw [R.profileAffineRow_eq, ← add_assoc]
    exact ha j
  · intro x hx j
    rw [R.profileAffineRowSlope_eq]
    exact hm x hx j

theorem profileAffineTail (hδ : δ ∈ Icc R.profileAffineCut R.profileAffineWidth) :
    0 < R.profileAffineDelta δ ∧ ∀ t ∈ Icc 0 R.profileD, 0 < R.profileAffineF δ t := by
  rw [← R.profileAffineTail_cover] at hδ
  obtain ⟨i, hi⟩ := mem_iUnion.mp hδ
  exact ⟨A.delta i δ hi, fun _ ht => A.profileAffineF_pos_cell i hi ht⟩

variable (C : UpperProfileAffineContactCert R)
include C

theorem profileAffine_pos (hδ : δ ∈ Ioc 0 R.profileAffineWidth) :
    0 < R.profileAffineDelta δ ∧ ∀ t ∈ Icc 0 R.profileD, 0 < R.profileAffineF δ t := by
  rcases le_total R.profileAffineCut δ with h | h
  · exact A.profileAffineTail ⟨h, hδ.2⟩
  have hc : δ ∈ Icc 0 R.profileAffineCut := ⟨hδ.1.le, h⟩
  refine ⟨(C.profileAffineDelta_strict ⟨hδ.1, h⟩).1, fun t ht => ?_⟩
  rw [(C.profileAffineF_contact_nonneg hc ht).lt_iff_ne', ne_eq,
    C.profileAffineF_contact_eq_zero_iff hc ht]
  exact fun he => hδ.1.ne' he.1

theorem profileAffine (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    0 ≤ R.profileAffineDelta δ ∧ ∀ t ∈ Icc 0 R.profileD, 0 ≤ R.profileAffineF δ t := by
  rcases hδ.1.eq_or_lt with rfl | hp
  · exact ⟨R.profileAffineDelta_zero.ge, fun _ ht => R.profileAffineF_zero_nonneg ht.1⟩
  obtain ⟨hΔ, hF⟩ := A.profileAffine_pos C ⟨hp, hδ.2⟩
  exact ⟨hΔ.le, fun t ht => (hF t ht).le⟩

theorem profileCornerLHS_affine (hb : b ∈ Icc 1.4 R.profileEnd) (ht : 0 ≤ t)
    (hpoly : t ≤ R.profileD → q = R.profilePoly t)
    (hline : R.profileD ≤ t → q ≤ R.profileLine t) :
    1 + q ≤ R.profileCornerLHS b (-t) (R.profileAffineZ (R.profileEnd - b)) := by
  obtain ⟨hΔ, hF⟩ := A.profileAffine C (R.profileAffineOffset_mem hb)
  exact R.profileCornerLHS_of_affine hb ht hpoly hline hΔ hF

end UpperProfileAffineCellsCert

end DelaunayDirect
