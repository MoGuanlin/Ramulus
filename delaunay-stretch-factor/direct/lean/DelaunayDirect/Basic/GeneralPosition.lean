import DelaunayDirect.Basic

namespace DelaunayDirect

def GeneralPosition (S : Finset Pt) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → a ≠ c → b ≠ c → ¬Collinear ℝ ({a, b, c} : Set Pt)) ∧
  (∀ O : Disk, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬(a ∈ O.circle ∧ b ∈ O.circle ∧ c ∈ O.circle ∧ d ∈ O.circle))

def IntegerSites (S : Finset Pt) : Prop :=
  ∀ p ∈ S, (∃ m : ℤ, x p = m) ∧ (∃ n : ℤ, y p = n)

def RationalSites (S : Finset Pt) : Prop :=
  ∀ p ∈ S, (∃ qx : ℚ, x p = qx) ∧ (∃ qy : ℚ, y p = qy)

theorem IntegerSites.rationalSites {S : Finset Pt} (h : IntegerSites S) : RationalSites S := by
  intro p hp
  rcases h p hp with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  exact ⟨⟨(m : ℚ), by simpa using hm⟩, ⟨(n : ℚ), by simpa using hn⟩⟩

def stretchRatiosGP : Set ℝ :=
  {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    GeneralPosition S ∧ u ≠ v ∧ d_D D u v / dist u v = r}

def stretchRatiosIntGP : Set ℝ :=
  {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    GeneralPosition S ∧ IntegerSites S ∧ u ≠ v ∧ d_D D u v / dist u v = r}

theorem stretchRatiosIntGP_subset_gp : stretchRatiosIntGP ⊆ stretchRatiosGP := by
  rintro r ⟨S, D, u, v, hgp, _, hne, rfl⟩
  exact ⟨S, D, u, v, hgp, hne, rfl⟩

theorem stretchRatiosGP_subset : stretchRatiosGP ⊆ stretchRatios := by
  rintro r ⟨S, D, u, v, _, hne, rfl⟩
  exact ⟨S, D, u, v, hne, rfl⟩

noncomputable def C_D_gp : ℝ := sSup stretchRatiosGP

noncomputable def C_D_int_gp : ℝ := sSup stretchRatiosIntGP

def DelaunayGPWitnesses (U : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    GeneralPosition S ∧ u ≠ v ∧ U - ε < d_D D u v / dist u v

def DelaunayIntGPWitnesses (U : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    GeneralPosition S ∧ IntegerSites S ∧ u ≠ v ∧ U - ε < d_D D u v / dist u v

theorem DelaunayIntGPWitnesses.gp {U : ℝ} (h : DelaunayIntGPWitnesses U) :
    DelaunayGPWitnesses U := by
  intro ε hε
  obtain ⟨S, D, u, v, hgp, _, hne, hlt⟩ := h ε hε
  exact ⟨S, D, u, v, hgp, hne, hlt⟩

theorem DelaunayGPWitnesses.all {U : ℝ} (h : DelaunayGPWitnesses U) :
    DelaunayWitnesses U := by
  intro ε hε
  obtain ⟨S, D, u, v, _, hne, hlt⟩ := h ε hε
  exact ⟨S, D, u, v, hne, hlt⟩

theorem GeneralPosition.of_triangle (T : Triangle) : GeneralPosition T.vertices := by
  classical
  refine ⟨?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc
    have hsub : ({a, b, c} : Finset Pt) ⊆ T.vertices := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset Pt).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have heq : ({a, b, c} : Finset Pt) = T.vertices :=
      Finset.eq_of_subset_of_card_le hsub (by rw [T.card_vertices, hcard3])
    have hcoe : ({a, b, c} : Set Pt) = (T.vertices : Set Pt) := by
      simpa using congrArg (fun s : Finset Pt => (s : Set Pt)) heq
    rw [hcoe]
    exact T.noncollinear
  · intro _ a ha b hb c hc d hd hab hac had hbc hbd hcd _
    have hsub : ({a, b, c, d} : Finset Pt) ⊆ T.vertices := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({a, b, c, d} : Finset Pt).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    have hle := Finset.card_le_card hsub
    have h3 := T.card_vertices
    omega

theorem one_mem_stretchRatiosIntGP : 1 ∈ stretchRatiosIntGP := by
  classical
  let a : Pt := !₂[1, 0]
  let b : Pt := !₂[0, 1]
  let c : Pt := !₂[-1, 0]
  have hab : a ≠ b := fun h => one_ne_zero (congrArg x h)
  have hac : a ≠ c := by
    intro h
    have he : (1 : ℝ) = -1 := congrArg x h
    exact (neg_one_lt_zero.trans zero_lt_one).ne' he
  have hbc : b ≠ c := fun h => one_ne_zero (congrArg y h)
  let O : Disk := ⟨0, 1, zero_lt_one⟩
  have onCircle : (↑({a, b, c} : Finset Pt) : Set Pt) ⊆ O.circle := by
    intro p hp
    apply (O.power_eq_zero_iff p).mp
    rw [Disk.power, dist_sq_coordinates]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [O, a, b, c, x, y]
  let T : Triangle := ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩,
    O, onCircle⟩
  have hint : IntegerSites T.vertices := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨1, by simp [a, x]⟩, ⟨0, by simp [a, y]⟩⟩
    · exact ⟨⟨0, by simp [b, x]⟩, ⟨1, by simp [b, y]⟩⟩
    · exact ⟨⟨-1, by simp [c, x]⟩, ⟨0, by simp [c, y]⟩⟩
  let u : T.vertices := ⟨a, by simp [T]⟩
  let v : T.vertices := ⟨b, by simp [T]⟩
  have hne : u ≠ v := fun h => hab (congrArg Subtype.val h)
  let D := DelaunayTriangulation.single T
  have hadj : D.graph.Adj u v := ⟨hne, T, Finset.mem_singleton_self _, u.property, v.property⟩
  refine ⟨_, D, u, v, GeneralPosition.of_triangle T, hint, hne, ?_⟩
  rw [d_D_of_adj D u v hadj, div_self (dist_pos.mpr hne).ne']

theorem C_D_int_gp_le_C_D_gp (hbdd : BddAbove stretchRatios) : C_D_int_gp ≤ C_D_gp :=
  csSup_le_csSup (hbdd.mono stretchRatiosGP_subset) ⟨1, one_mem_stretchRatiosIntGP⟩
    stretchRatiosIntGP_subset_gp

theorem C_D_gp_le_C_D (hbdd : BddAbove stretchRatios) : C_D_gp ≤ C_D :=
  csSup_le_csSup hbdd ⟨1, stretchRatiosIntGP_subset_gp one_mem_stretchRatiosIntGP⟩
    stretchRatiosGP_subset

theorem C_D_eq_C_D_gp_eq_int_of_bounds {U : ℝ}
    (upper : DelaunayUpperBound U) (lower : DelaunayIntGPWitnesses U) :
    C_D = U ∧ C_D_gp = U ∧ C_D_int_gp = U := by
  have hCD : C_D = U := C_D_eq_of_bounds upper lower.gp.all
  have hupperGP : U ∈ upperBounds stretchRatiosGP :=
    fun _ hr => delaunayUpperBound_iff.mp upper (stretchRatiosGP_subset hr)
  have hupperInt : U ∈ upperBounds stretchRatiosIntGP :=
    fun _ hr => hupperGP (stretchRatiosIntGP_subset_gp hr)
  have aboveInt (w : ℝ) (hw : w < U) : ∃ r ∈ stretchRatiosIntGP, w < r := by
    obtain ⟨S, D, u, v, hgp, hint, hne, h⟩ := lower (U - w) (sub_pos.mpr hw)
    exact ⟨_, ⟨S, D, u, v, hgp, hint, hne, rfl⟩, by simpa using h⟩
  have aboveGP (w : ℝ) (hw : w < U) : ∃ r ∈ stretchRatiosGP, w < r := by
    obtain ⟨r, hr, hlt⟩ := aboveInt w hw
    exact ⟨r, stretchRatiosIntGP_subset_gp hr, hlt⟩
  have hCDgp : C_D_gp = U :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨1, stretchRatiosIntGP_subset_gp one_mem_stretchRatiosIntGP⟩ hupperGP aboveGP
  have hCDint : C_D_int_gp = U :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨1, one_mem_stretchRatiosIntGP⟩ hupperInt aboveInt
  exact ⟨hCD, hCDgp, hCDint⟩

end DelaunayDirect
