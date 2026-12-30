import DelaunayChains.IntegerCoordinates.ModularDeterminants
import DelaunayChains.IntegerCoordinates.QuadraticLifting

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Matrix

theorem det_affineRows_smul (r : ℝ) (p : Fin 3 → Pt) :
    (affineRows (x ∘ (r • p)) (y ∘ (r • p))).det =
      r ^ 2 * (affineRows (x ∘ p) (y ∘ p)).det := by
  have he : affineRows (x ∘ (r • p)) (y ∘ (r • p)) =
      Matrix.of fun i j => ![1, r, r] j * affineRows (x ∘ p) (y ∘ p) i j := by
    ext i j
    fin_cases j <;> simp [affineRows, x, y]
  rw [he, det_mul_row, Fin.prod_univ_three]
  simp [sq]

theorem det_circleRows_smul (r : ℝ) (p : Fin 4 → Pt) :
    (circleRows (x ∘ (r • p)) (y ∘ (r • p))).det =
      r ^ 4 * (circleRows (x ∘ p) (y ∘ p)).det := by
  have he : circleRows (x ∘ (r • p)) (y ∘ (r • p)) =
      Matrix.of fun i j => ![1, r, r, r ^ 2] j * circleRows (x ∘ p) (y ∘ p) i j := by
    ext i j
    fin_cases j <;> simp [circleRows, x, y, mul_pow, mul_add]
  rw [he, det_mul_row, Fin.prod_univ_four]
  congr 1
  change 1 * r * r * r ^ 2 = r ^ 4
  ring

theorem det_affineRows_of_collinear (p : Fin 3 → Pt)
    (hc : Collinear ℝ ({p 0, p 1, p 2} : Set Pt)) :
    (affineRows (x ∘ p) (y ∘ p)).det = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp hc
  obtain ⟨s, hs⟩ := hv (p 1) (by simp)
  obtain ⟨t, ht⟩ := hv (p 2) (by simp)
  rw [det_fin_three]
  simp [affineRows, hs, ht, x, y]
  ring

theorem det_circleRows_of_mem_circle (p : Fin 4 → Pt) (O : Disk)
    (h : ∀ i, p i ∈ O.circle) : (circleRows (x ∘ p) (y ∘ p)).det = 0 := by
  let w := ![x O.center ^ 2 + y O.center ^ 2 - O.radius ^ 2,
    -2 * x O.center, -2 * y O.center, (1 : ℝ)]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w, fun hw => one_ne_zero (congrFun hw 3), ?_⟩
  funext i
  have hp := (O.power_eq_zero_iff (p i)).mpr (h i)
  rw [Disk.power, dist_sq_coordinates] at hp
  rw [circleRows_mulVec]
  simp [w]
  convert hp using 1
  ring

theorem generalPosition_of_det {Y : Finset Pt} {ι : Type*} (f : ι → Pt)
    (hf : ∀ p ∈ Y, ∃ j, f j = p)
    (h₃ : ∀ {l : Fin 3 → ι}, Function.Injective l →
      (affineRows (x ∘ (f ∘ l)) (y ∘ (f ∘ l))).det ≠ 0)
    (h₄ : ∀ {l : Fin 4 → ι}, Function.Injective l →
      (circleRows (x ∘ (f ∘ l)) (y ∘ (f ∘ l))).det ≠ 0) :
    GeneralPosition Y := by
  have labels {n : ℕ} (p : Fin n → Pt) (hp : ∀ i, p i ∈ Y) (hi : Function.Injective p) :
      ∃ l : Fin n → ι, Function.Injective l ∧ f ∘ l = p := by
    choose l hl using fun i => hf _ (hp i)
    have he : f ∘ l = p := funext hl
    exact ⟨l, (show Function.Injective (f ∘ l) by rwa [he]).of_comp, he⟩
  constructor
  · intro a ha b hb c hc hab hac hbc hcol
    obtain ⟨l, hl, he⟩ := labels ![a, b, c] (by intro i; fin_cases i <;> assumption) (by
      simp only [Matrix.vecCons, Fin.cons_injective_iff]
      simp [hab, hac, hbc, Function.Injective, eq_iff_true_of_subsingleton])
    apply h₃ hl
    rw [he]
    exact det_affineRows_of_collinear _ hcol
  · rintro O a ha b hb c hc d hd hab hac had hbc hbd hcd ⟨ha', hb', hc', hd'⟩
    obtain ⟨l, hl, he⟩ := labels ![a, b, c, d] (by intro i; fin_cases i <;> assumption) (by
      simp only [Matrix.vecCons, Fin.cons_injective_iff]
      simp [hab, hac, had, hbc, hbd, hcd, Function.Injective, eq_iff_true_of_subsingleton])
    apply h₄ hl
    rw [he]
    apply det_circleRows_of_mem_circle _ O
    intro i
    fin_cases i <;> assumption

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) (k : ℕ)

def numeratorCopy (l : copyLabels D) : Pt :=
  !₂[(copyU D α k l : ℝ), (copyV D α k l : ℝ)]

theorem numeratorCopy_injective : Function.Injective (numeratorCopy D α k) := by
  intro l r h
  exact copyU_injective D α k (Int.cast_injective (α := ℝ) (congrArg x h))

theorem det_affineRows_numeratorCopy {l : Fin 3 → copyLabels D} (hl : Function.Injective l) :
    (affineRows (x ∘ (numeratorCopy D α k ∘ l)) (y ∘ (numeratorCopy D α k ∘ l))).det ≠ 0 := by
  have hn := (Int.cast_ne_zero (α := ℝ)).mpr (det_copy_affineRows_ne_zero D α k hl)
  rw [cast_det_affineRows] at hn
  exact hn

theorem det_circleRows_numeratorCopy {l : Fin 4 → copyLabels D} (hl : Function.Injective l) :
    (circleRows (x ∘ (numeratorCopy D α k ∘ l)) (y ∘ (numeratorCopy D α k ∘ l))).det ≠ 0 := by
  have hn := (Int.cast_ne_zero (α := ℝ)).mpr (det_copy_circleRows_ne_zero D α k hl)
  rw [cast_det_circleRows] at hn
  exact hn

def numeratorSites : Finset Pt :=
  (roundedSites D α k).image (fun p => (copyDenom D k : ℝ) • p)

theorem mem_numeratorSites {p : Pt} :
    p ∈ numeratorSites D α k ↔ ∃ l, numeratorCopy D α k l = p := by
  rw [numeratorSites, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨l, rfl⟩ := (mem_roundedSites D α k).mp hq
    exact ⟨l, (copyDenom_smul_roundedCopy D α k l).symm⟩
  rintro ⟨l, rfl⟩
  exact ⟨_, (mem_roundedSites D α k).mpr ⟨l, rfl⟩, copyDenom_smul_roundedCopy D α k l⟩

theorem integerSites_numeratorSites : IntegerSites (numeratorSites D α k) := by
  intro p hp
  obtain ⟨l, rfl⟩ := (mem_numeratorSites D α k).mp hp
  exact ⟨⟨copyU D α k l, rfl⟩, ⟨copyV D α k l, rfl⟩⟩

theorem generalPosition_numeratorSites : GeneralPosition (numeratorSites D α k) :=
  generalPosition_of_det (numeratorCopy D α k) (fun _ => (mem_numeratorSites D α k).mp)
    (det_affineRows_numeratorCopy D α k) (det_circleRows_numeratorCopy D α k)

private theorem smul_roundedCopy_comp {n : ℕ} (l : Fin n → copyLabels D) :
    (copyDenom D k : ℝ) • (roundedCopy D α k ∘ l) = numeratorCopy D α k ∘ l :=
  funext fun i => copyDenom_smul_roundedCopy D α k (l i)

theorem det_affineRows_roundedCopy {l : Fin 3 → copyLabels D} (hl : Function.Injective l) :
    (affineRows (x ∘ (roundedCopy D α k ∘ l)) (y ∘ (roundedCopy D α k ∘ l))).det ≠ 0 := by
  have he := det_affineRows_smul (copyDenom D k) (roundedCopy D α k ∘ l)
  rw [smul_roundedCopy_comp] at he
  intro h
  exact det_affineRows_numeratorCopy D α k hl (by rw [he, h, mul_zero])

theorem det_circleRows_roundedCopy {l : Fin 4 → copyLabels D} (hl : Function.Injective l) :
    (circleRows (x ∘ (roundedCopy D α k ∘ l)) (y ∘ (roundedCopy D α k ∘ l))).det ≠ 0 := by
  have he := det_circleRows_smul (copyDenom D k) (roundedCopy D α k ∘ l)
  rw [smul_roundedCopy_comp] at he
  intro h
  exact det_circleRows_numeratorCopy D α k hl (by rw [he, h, mul_zero])

theorem generalPosition_roundedSites : GeneralPosition (roundedSites D α k) :=
  generalPosition_of_det (roundedCopy D α k) (fun _ => (mem_roundedSites D α k).mp)
    (det_affineRows_roundedCopy D α k) (det_circleRows_roundedCopy D α k)

theorem three_le_card_roundedSites : 3 ≤ (roundedSites D α k).card := by
  obtain ⟨T, ht⟩ := D.nonempty
  exact (T.card_vertices.symm.le.trans (Finset.card_le_card (D.vertices_subset T ht))).trans
    (card_roundedSites_bounds D α k).1

def roundedDelaunay : DelaunayTriangulation (roundedSites D α k) :=
  gpDelaunay (generalPosition_roundedSites D α k) (three_le_card_roundedSites D α k)

theorem roundedDelaunay_unique (E : DelaunayTriangulation (roundedSites D α k)) :
    E = roundedDelaunay D α k :=
  delaunay_unique (generalPosition_roundedSites D α k) E _

end DelaunayChains.IntegerCoordinates
