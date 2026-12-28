module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCellLimits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Defs

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set Filter Real
open scoped Topology

namespace TerminalRefinement

theorem gap_mem_of_chord_ge {ρ g R ℓ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Icc 0 R)
    (hg : g ∈ Icc 0 (2 * π)) (hl : ℓ ≤ chord ρ g) :
    g ∈ Icc (ℓ / R) (2 * π - ℓ / R) := by
  have h (x : ℝ) (hx : 0 ≤ x) (he : chord ρ x = chord ρ g) : ℓ / R ≤ x :=
    (div_le_iff₀' hR).mpr <| calc
      ℓ ≤ chord ρ x := hl.trans_eq he.symm
      _ ≤ ρ * x := chord_le_arc hρ.1 hx
      _ ≤ R * x := mul_le_mul_of_nonneg_right hρ.2 hx
  refine ⟨h g hg.1 rfl, le_sub_comm.mp (h _ (sub_nonneg.mpr hg.2) ?_)⟩
  rw [chord, sub_div, mul_div_cancel_left₀ _ two_ne_zero, sin_pi_sub, chord]

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem exists_separator_gap_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k (j : Fin n),
      gap ((D.test k).cell j.castSucc).θ ((D.test k).cell j.castSucc).exit ∈
        Icc δ (2 * π - δ) ∧
      gap ((D.test k).cell j.succ).θ ((D.test k).cell j.succ).entry ∈
        Icc δ (2 * π - δ) := by
  obtain ⟨R, hR, hb⟩ := D.exists_circle_bounds
  refine ⟨2 * separatorClearance M B r₀ / R, div_pos (mul_pos two_pos D.clearance_pos) hR,
    fun k j => ?_⟩
  have hl := (D.threshold.separator_length_mem D.prices D.reserve (D.mem k) j).1
  have hr (i) : ((D.test k).cell i).radius ∈ Icc 0 R :=
    ⟨((D.test k).cell i).radius_pos.le, ((hb k).1 i).2.1.2⟩
  have hg (i) (x) := Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem x)
  obtain ⟨he, ha⟩ := (D.test k).separator_chords j
  exact ⟨gap_mem_of_chord_ge hR (hr _) (hg _ _) (hl.trans_eq he.symm),
    gap_mem_of_chord_ge hR (hr _) (hg _ _) (hl.trans_eq ha.symm)⟩

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem dist_eq_chord (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.vertex i (x + 1)) = chord (C.radius i) (C.gap i x) := by
  have hs := (continuous_sin.tendsto _).comp ((C.tendsto_gap i x).div_const 2)
  refine tendsto_nhds_unique_of_forall ((C.tendsto_vertex i x).dist (C.tendsto_vertex i (x + 1)))
    (((C.tendsto_radius i).const_mul 2).mul hs) fun k => ?_
  rw [D.cellIndex_add_one]
  exact ((D.test k).cell i).ordered.dist_eq_chord _ ((D.test k).cell i).radius_pos _

theorem tendsto_exit_gap (j : Fin n) :
    Tendsto (fun k => TerminalRefinement.gap ((D.test k).cell j.castSucc).θ
      ((D.test k).cell j.castSucc).exit) atTop (𝓝 (C.gap j.castSucc (C.exit j.castSucc))) := by
  refine (C.tendsto_gap _ _).congr fun k => ?_
  rw [C.index_exit]

theorem tendsto_entry_gap (j : Fin n) :
    Tendsto (fun k => TerminalRefinement.gap ((D.test k).cell j.succ).θ
      ((D.test k).cell j.succ).entry) atTop (𝓝 (C.gap j.succ (C.entry j.succ))) := by
  refine (C.tendsto_gap _ _).congr fun k => ?_
  rw [C.index_entry]

theorem separator_gaps_mem (j : Fin n) :
    C.gap j.castSucc (C.exit j.castSucc) ∈ Ioo 0 (2 * π) ∧
      C.gap j.succ (C.entry j.succ) ∈ Ioo 0 (2 * π) := by
  obtain ⟨δ, hδ, h⟩ := D.exists_separator_gap_bound
  have hs : Icc δ (2 * π - δ) ⊆ Ioo 0 (2 * π) := Icc_subset_Ioo hδ (sub_lt_self _ hδ)
  exact ⟨hs (isClosed_Icc.mem_of_tendsto (C.tendsto_exit_gap j) (.of_forall fun k => (h k j).1)),
    hs (isClosed_Icc.mem_of_tendsto (C.tendsto_entry_gap j) (.of_forall fun k => (h k j).2))⟩

theorem exists_gap_mem_Ioo (i : Fin (n + 1)) :
    ∃ x, C.gap i x ∈ Ioo 0 (2 * π) := by
  obtain ⟨j, rfl | rfl⟩ := AuxiliaryDevelopment.exists_incident_separator D.pos i
  · exact ⟨_, (C.separator_gaps_mem j).1⟩
  · exact ⟨_, (C.separator_gaps_mem j).2⟩

theorem gap_lt_two_pi (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.gap i x < 2 * π := by
  obtain ⟨y, hy⟩ := C.exists_gap_mem_Ioo i
  by_cases h : y = x
  · exact h ▸ hy.2
  rw [← C.sum_gap i]
  exact Finset.single_lt_sum h (Finset.mem_univ _) (Finset.mem_univ _) hy.1
    fun z _ _ => (C.gap_mem i z).1

theorem dist_eq_zero_iff (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.vertex i (x + 1)) = 0 ↔ C.gap i x = 0 := by
  rw [C.dist_eq_chord]
  constructor
  · intro h
    exact ((C.gap_mem i x).1.eq_or_lt.resolve_right fun hx =>
      (chord_pos (C.radius_pos i) ⟨hx, C.gap_lt_two_pi i x⟩).ne' h).symm
  · intro h
    simp [h, chord]

theorem vertex_eq_succ_iff (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.vertex i x = C.vertex i (x + 1) ↔ C.gap i x = 0 :=
  dist_eq_zero.symm.trans (C.dist_eq_zero_iff i x)

def sideMap (i : Fin (n + 1)) (x : D.boundary.CellVertex i) : Sym2 D.boundary.Vertex :=
  s(C.vertexMap i x, C.vertexMap i (x + 1))

theorem index_sideMap (k : ℕ) (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    Sym2.map (D.boundaryIndex k) (C.sideMap i x) =
      (D.test k).sideMap i (D.cellIndex k i x) := by
  rw [sideMap, Sym2.map_mk, C.index_vertexMap, C.index_vertexMap, D.cellIndex_add_one]
  rfl

end CellLimits

end SaturatedPrice

end DelaunayDirect
