import DelaunayChains.Basic.GeneralPosition
import DelaunayChains.ExactValue.RoundedPaths

namespace DelaunayChains.ExactValue

open Filter
open scoped Classical

noncomputable section

def stageSquare (m : ℕ) : Finset Pt :=
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  (I ×ˢ I).image fun z => !₂[(z.1 : ℝ), (z.2 : ℝ)]

def stageCandidates (m : ℕ) : Finset (Finset Pt) :=
  (stageSquare m).powerset.filter fun X => 3 ≤ X.card ∧ X.card ≤ 2 * (2 * m + 1)

variable {X : Finset Pt}

theorem column_card_le_two (hgp : GeneralPosition X) (r : ℝ) :
    (X.filter fun p => x p = r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter] at ha hb hc
  apply hgp.1 a ha.1 b hb.1 c hc.1 hab hac hbc
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨!₂[r, 0], !₂[0, 1], ?_⟩
  intro p hp
  have hpx : x p = r := by
    rcases hp with rfl | rfl | rfl
    exacts [ha.2, hb.2, hc.2]
  refine ⟨y p, PiLp.ext ?_⟩
  intro i
  fin_cases i <;> simp [x, y] at hpx ⊢
  exact hpx

theorem stage_card_bound {m : ℕ} (hgp : GeneralPosition X) (h : X ⊆ stageSquare m) :
    X.card ≤ 2 * (2 * m + 1) := by
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let cols := I.image (Int.cast : ℤ → ℝ)
  have hx : Set.MapsTo x (X : Set Pt) (cols : Set ℝ) := by
    intro p hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp (h hp)
    exact Finset.mem_image.mpr ⟨i, (Finset.mem_product.mp hij).1, rfl⟩
  calc
    X.card = ∑ r ∈ cols, (X.filter fun p => x p = r).card :=
      Finset.card_eq_sum_card_fiberwise hx
    _ ≤ ∑ _ ∈ cols, 2 := Finset.sum_le_sum fun r _ => column_card_le_two hgp r
    _ = cols.card * 2 := by simp
    _ ≤ I.card * 2 := Nat.mul_le_mul_right _ Finset.card_image_le
    _ = 2 * (2 * m + 1) := by unfold I; rw [Int.card_Icc]; omega

theorem eventually_candidate (D : DelaunayTriangulation X)
    (hgp : GeneralPosition X) (hint : IntegerSites X) :
    ∀ᶠ m : ℕ in atTop, X ∈ stageCandidates m := by
  have hbox : ∀ᶠ m : ℕ in atTop, ∀ p ∈ X, p ∈ stageSquare m := by
    rw [eventually_all_finset]
    intro p hp
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hint p hp
    filter_upwards [eventually_ge_atTop i.natAbs, eventually_ge_atTop j.natAbs] with m hmi hmj
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · apply PiLp.ext
      intro k
      fin_cases k
      · exact hi.symm
      · exact hj.symm
  obtain ⟨T, hT⟩ := D.nonempty
  have hsize : 3 ≤ X.card := T.card_vertices.ge.trans (Finset.card_le_card (D.vertices_subset T hT))
  filter_upwards [hbox] with m hm
  have hsub : X ⊆ stageSquare m := fun _ hp => hm _ hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsize, stage_card_bound hgp hsub⟩

def StagePass (a : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ X ∈ stageCandidates m, ∃ (D : DelaunayTriangulation X) (u v : X),
    GeneralPosition X ∧ IntegerSites X ∧ u ≠ v ∧ ∃ d, RoundedCertificate D u v a m d

theorem eventually_stagePass {U a : ℝ} (lower : DelaunayIntGPWitnesses U)
    (ha : 0 < a) (hlt : a < U) : ∀ᶠ m in atTop, StagePass a m := by
  obtain ⟨X, D, u, v, hgp, hint, hne, hratio⟩ := lower (U - a) (sub_pos.mpr hlt)
  rw [sub_sub_cancel] at hratio
  filter_upwards [eventually_ge_atTop 1, eventually_candidate D hgp hint,
    eventually_rounded_certificate hne ha hratio] with m hm hX hcert
  exact ⟨hm, X, hX, D, u, v, hgp, hint, hne, hcert⟩

theorem exists_first_passing_stage {U a : ℝ} (lower : DelaunayIntGPWitnesses U)
    (ha : 0 < a) (hlt : a < U) : ∃ m, IsLeast {k | StagePass a k} m := by
  have h := (eventually_stagePass lower ha hlt).exists
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

end
end DelaunayChains.ExactValue
