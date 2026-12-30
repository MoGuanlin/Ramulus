module

public import DelaunayDirect.GPMotion.OppositePairs
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

theorem forcedGraph_adj_of_nearest {ι : Type*} [Finite ι] {p : ι → Pt}
    (hp : Function.Injective p) {a b : ι} (hab : a ≠ b)
    (hmin : ∀ i, i ≠ a → dist (p a) (p b) ≤ dist (p a) (p i)) :
    (forcedGraph p).Adj a b := by
  refine (exactTie_of_min_cut_pair hp (Set.mem_singleton a) hab.symm ?_).adj hp
  rintro _ rfl i hi
  exact hmin i hi

namespace BudgetSquare

open scoped Classical

def u : Pt := !₂[1, 0]
def v : Pt := !₂[0, 1]
def sites : Finset Pt := {u, -u, v, -v}

def east : sites := ⟨u, by simp [sites]⟩
def west : sites := ⟨-u, by simp [sites]⟩
def north : sites := ⟨v, by simp [sites]⟩
def south : sites := ⟨-v, by simp [sites]⟩

theorem card_sites : sites.card = 4 := by
  refine Finset.card_eq_four.mpr ⟨u, -u, v, -v, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    norm_num [PiLp.ext_iff, Fin.forall_fin_two, u, v]

theorem noncollinear : ¬Collinear ℝ (sites : Set Pt) := by
  have hc : EuclideanGeometry.Cospherical (sites : Set Pt) := by
    refine ⟨0, 1, fun z hz => ?_⟩
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_coordinates]
    simp only [sites, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [u, v, x, y]
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < sites.card by rw [card_sites]; decide)
  have h := hc.affineIndependent_of_mem_of_ne ha hb hc' hab hac hbc
  exact fun hcol => affineIndependent_iff_not_collinear_set.mp h
    (hcol.subset (by simp [Set.insert_subset_iff, ha, hb, hc']))

theorem diagonal_lengths : dist east west = 2 ∧ dist north south = 2 := by
  constructor <;>
    rw [← sq_eq_sq₀ dist_nonneg zero_le_two, Subtype.dist_eq, dist_sq_coordinates] <;>
    norm_num [east, west, north, south, u, v, x, y]

theorem east_ne_west : east ≠ west :=
  dist_pos.mp (diagonal_lengths.1.symm ▸ zero_lt_two)

theorem disjoint_pairs : Disjoint ({east, west} : Set sites) {north, south} := by
  norm_num [Set.disjoint_insert_left, Subtype.ext_iff, PiLp.ext_iff, Fin.forall_fin_two,
    east, west, north, south, u, v]

theorem not_forced : ¬(forcedGraph (Subtype.val : sites → Pt)).Adj east west :=
  not_forced_of_equal_diagonals disjoint_pairs
    ((midpoint_self_neg ℝ u).trans (midpoint_self_neg ℝ v).symm)
    (diagonal_lengths.1.trans diagonal_lengths.2.symm)

theorem side_lengths (i : sites) (he : i ≠ east) (hw : i ≠ west) :
    dist east i = √2 ∧ dist west i = √2 := by
  have hi : i = east ∨ i = west ∨ i = north ∨ i = south := by
    simp only [Subtype.ext_iff, east, west, north, south]
    simpa only [sites, Finset.mem_insert, Finset.mem_singleton] using i.property
  rcases (hi.resolve_left he).resolve_left hw with rfl | rfl <;> constructor <;>
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two,
      Subtype.dist_eq, dist_sq_coordinates] <;>
    norm_num [east, west, north, south, u, v, x, y]

theorem forced_sides (i : sites) (he : i ≠ east) (hw : i ≠ west) :
    (forcedGraph (Subtype.val : sites → Pt)).Adj east i ∧
    (forcedGraph (Subtype.val : sites → Pt)).Adj west i := by
  have hlt : √2 < (2 : ℝ) := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  obtain ⟨hei, hwi⟩ := side_lengths i he hw
  constructor
  · refine forcedGraph_adj_of_nearest Subtype.val_injective he.symm fun j hj => ?_
    change dist east i ≤ dist east j
    rw [hei]
    by_cases h : j = west
    · rw [h, diagonal_lengths.1]
      exact hlt.le
    exact (side_lengths j hj h).1.ge
  · refine forcedGraph_adj_of_nearest Subtype.val_injective hw.symm fun j hj => ?_
    change dist west i ≤ dist west j
    rw [hwi]
    by_cases h : j = east
    · rw [h, dist_comm, diagonal_lengths.1]
      exact hlt.le
    exact (side_lengths j h hj).2.ge

theorem forced_distance : forcedDist Subtype.val east west = √2 + √2 := by
  obtain ⟨p, hp⟩ := exists_shortest_forced_path Subtype.val_injective east west
  obtain ⟨i, hei, q, heq⟩ := p.val.exists_eq_cons_of_ne east_ne_west
  have hw : i ≠ west := fun h => not_forced (h ▸ hei)
  obtain ⟨hi, hi'⟩ := side_lengths i hei.ne.symm hw
  have hsum : dist east i + dist i west = √2 + √2 := by rw [dist_comm i west, hi, hi']
  refine Eq.trans (le_antisymm ?_ ?_) hsum
  · have hwi := (forced_sides i hei.ne.symm hw).2
    have h := forcedDist_triangle Subtype.val_injective east i west
    rw [forcedDist_of_adj Subtype.val_injective hei,
      forcedDist_of_adj Subtype.val_injective hwi.symm] at h
    exact h
  · rw [← hp, heq, walkCost_cons]
    exact add_le_add le_rfl
      ((dist_le_forcedDist Subtype.val_injective i west).trans (forcedDist_le_walkCost q))

theorem exists_refinement :
    ∃ D : DelaunayTriangulation sites, ¬D.graph.Adj east west ∧
      D.graph.Adj east north ∧ D.graph.Adj north west ∧ d_D D east west = √2 + √2 := by
  obtain ⟨D, _, hD⟩ := exists_source_refinement noncollinear east
  have hn : north ∉ ({east, west} : Set sites) := disjoint_pairs.notMem_of_mem_right (Or.inl rfl)
  obtain ⟨hen, hwn⟩ := forced_sides north (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  refine ⟨D, fun h => ?_, forcedGraph_le D hen, forcedGraph_le D hwn.symm,
    (hD west).trans forced_distance⟩
  exact (d_D_lt_forcedDist_of_optionalGraph_adj D
    (optionalGraph_adj_iff.mpr ⟨h, not_forced⟩)).ne (hD west)

end BudgetSquare
end DelaunayDirect.GPMotion
