import DelaunayChains.IntegerCoordinates.IntegerTransfer

namespace DelaunayChains.IntegerCoordinates

def stretchMaxima (P : Finset Pt → Prop) : Set ℝ :=
  {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (p q : S),
    P S ∧ p ≠ q ∧ d_D D p q / dist p q = r ∧
    ∀ a b : S, a ≠ b → d_D D a b / dist a b ≤ r}

theorem sSup_stretchMaxima (P : Finset Pt → Prop) :
    sSup (stretchMaxima P) = sSup {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S)
      (p q : S), P S ∧ p ≠ q ∧ d_D D p q / dist p q = r} := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro r ⟨S, D, p, q, hp, hne, hr, _⟩
    exact ⟨r, ⟨S, D, p, q, hp, hne, hr⟩, le_rfl⟩
  · rintro _ ⟨S, D, p, q, hp, hne, rfl⟩
    obtain ⟨⟨u, v⟩, huv, hmax⟩ := Set.exists_max_image {z : S × S | z.1 ≠ z.2}
      (fun z => d_D D z.1 z.2 / dist z.1 z.2) (Set.toFinite _) ⟨(p, q), hne⟩
    exact ⟨_, ⟨S, D, u, v, hp, huv, rfl, fun a b => hmax (a, b)⟩, hmax (p, q) hne⟩

theorem stretchMaxima_suprema :
    sSup (stretchMaxima (fun _ => True)) = C_D ∧
    sSup (stretchMaxima GeneralPosition) = C_D_gp ∧
    sSup (stretchMaxima (fun S => GeneralPosition S ∧ IntegerSites S)) = C_D_int_gp := by
  simp only [sSup_stretchMaxima, C_D, C_D_gp, C_D_int_gp, stretchRatios, stretchRatiosGP,
    stretchRatiosIntGP, true_and, and_assoc]

theorem upper_of_intGP {U : ℝ} (hu : U ∈ upperBounds stretchRatiosIntGP) :
    DelaunayUpperBound U := by
  apply delaunayUpperBound_iff.mpr
  rintro _ ⟨S, D, p, q, hne, rfl⟩
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_intGP D hne
  exact le_of_tendsto' hlim fun i => hu (hf i)

theorem ratio_le_C_D_int_gp (hb : BddAbove stretchRatiosIntGP)
    {S : Finset Pt} (D : DelaunayTriangulation S) {p q : S} (hne : p ≠ q) :
    d_D D p q / dist p q ≤ C_D_int_gp :=
  delaunayUpperBound_iff.mp (upper_of_intGP (U := C_D_int_gp) (fun _ hr => le_csSup hb hr))
    ⟨S, D, p, q, hne, rfl⟩

theorem stretch_suprema : C_D = C_D_gp ∧ C_D_gp = C_D_int_gp := by
  by_cases hb : BddAbove stretchRatiosIntGP
  · have hu : C_D_int_gp ∈ upperBounds stretchRatios := by
      rintro _ ⟨S, D, p, q, hne, rfl⟩
      exact ratio_le_C_D_int_gp hb D hne
    have hall : BddAbove stretchRatios := ⟨_, hu⟩
    have h₁ : C_D ≤ C_D_int_gp := csSup_le ⟨1, one_mem_stretchRatios⟩ hu
    have h₂ := C_D_int_gp_le_C_D_gp hall
    have h₃ := C_D_gp_le_C_D hall
    exact ⟨(h₁.trans h₂).antisymm h₃, (h₃.trans h₁).antisymm h₂⟩
  · have hg : ¬BddAbove stretchRatiosGP := fun h => hb (h.mono stretchRatiosIntGP_subset_gp)
    have ha : ¬BddAbove stretchRatios := fun h => hg (h.mono stretchRatiosGP_subset)
    rw [C_D, C_D_gp, C_D_int_gp, csSup_of_not_bddAbove ha, csSup_of_not_bddAbove hg,
      csSup_of_not_bddAbove hb]
    exact ⟨rfl, rfl⟩

end DelaunayChains.IntegerCoordinates
