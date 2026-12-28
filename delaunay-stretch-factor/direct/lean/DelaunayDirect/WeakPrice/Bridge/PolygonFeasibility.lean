module

public import DelaunayDirect.WeakPrice.Bridge.PolygonSamples
public import DelaunayDirect.WeakPrice.Repair.FeasiblePrices

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice

open Set UnitPolygon.Recovery

namespace Repair

variable {l : Level}

theorem programRows_rowData_iff (l : Level) (V : ℝ) (p : Triple) (r τ q : ℝ) (Y : Jet) :
    programRows l.b V p r τ q Y.rowData ↔
      -l.ρ ≤ G τ r Y ∧
      l₁ q * x p.1 * v p.2.1 r Y + l₂ q * C τ p.1 p.2.1 r Y ≤ x p.1 * V + l.ρ := by
  rw [programRows, l.polygon_ρ, neg_le, sub_le_iff_le_add']
  rfl

theorem cellTests_iff_programRows (l : Level) (V : ℝ) (p : Triple) (r : ℝ) (Y : Jet) :
    CellTests l V p.1 p.2.1 r Y ↔
      (|Y.d₁| ≤ l.B ∧ Y.d₁ ≤ 0 ∧ |Y.d₂| ≤ l.B ∧ |Y.d₃| ≤ l.B) ∧
      ∀ ⦃τ q⦄, |τ| = 1 → q ∈ testParameters l.b → programRows l.b V p r τ q Y.rowData := by
  constructor
  · rintro ⟨hw, hn, hk, hu, h⟩
    refine ⟨⟨hw, hn, hk, hu⟩, ?_⟩
    intro τ q hτ hq
    have ht := h τ (eq_or_eq_neg_of_abs_eq hτ).symm
    exact (programRows_rowData_iff l V p r τ q Y).mpr
      ⟨ht.1, ht.2 q ((mem_testParameters_iff l q).mp hq)⟩
  · rintro ⟨⟨hw, hn, hk, hu⟩, h⟩
    refine ⟨hw, hn, hk, hu, fun τ hτ => ?_⟩
    have row (q : ℝ) (hq : Direction l q) :=
      (programRows_rowData_iff l V p r τ q Y).mp
        (h hτ.abs_eq_one ((mem_testParameters_iff l q).mpr hq))
    exact ⟨(row 0 ⟨by norm_num, 0, by simp⟩).1, fun q hq => (row q hq).2⟩

theorem cellTests_iff_polygon (P : NodalArray l.b) (i : Cell l) (V r : ℝ) :
    (∀ a b e g, CellTests l V (center i).1 (center i).2.1 r
      (sample (l.nodalEquiv P) i a b e g)) ↔
    (∀ d : SampleChoice, SampleIndex.slopeTests (i, d) (l.nodalEquiv P)) ∧
    ∀ c : CellSelection, c.LiesIn l.b (cellVertices l.b (center i)) →
      ∀ ⦃τ q⦄, |τ| = 1 → q ∈ testParameters l.b →
        programRows l.b V (center i) r τ q (c.data l.b (nodalExtension P)) := by
  let test (D : RowData) := ∀ ⦃τ q⦄, |τ| = 1 → q ∈ testParameters l.b →
    programRows l.b V (center i) r τ q D
  rw [forall_selection_data_iff P i test]
  simp only [cellTests_iff_programRows l V (center i), forall_and, Prod.forall,
    SampleIndex.slopeTests, SampleIndex.data, test]

end Repair

namespace UnitPolygon.Recovery.FeasibleArray

open Repair

variable {l : Level} {V : ℝ} {P : NodalArray l.b} {r : GridRounding l.b}

theorem repairReverse (hP : FeasibleArray l.b V P r) (i : Fin (l.nw + 1))
    (j : Fin (l.nk + 1)) (k : Fin (l.nu + 1)) :
    l.nodalEquiv P (i, j.rev, k.rev) = l.nodalEquiv P (i, j, k) := by
  rw [← nodalExtension_nodePoint, ← nodalExtension_nodePoint]
  simp only [nodePoint, l.gridCoord_rev_k, l.gridCoord_rev_u]
  exact hP.reverse (nodePoint_mem_gridNodes (l := l) (i, j, k))

theorem repairOdd (hP : FeasibleArray l.b V P r) (j : Fin (l.nk + 1)) (k : Fin (l.nu + 1)) :
    l.nodalEquiv P (Fin.last l.nw, j.rev, k) = -l.nodalEquiv P (Fin.last l.nw, j, k) := by
  have hp := nodePoint_mem_gridNodes (l := l) (Fin.last l.nw, j, k)
  rw [← nodalExtension_nodePoint, ← nodalExtension_nodePoint]
  simp only [nodePoint, l.gridCoord_last_w, l.gridCoord_rev_k] at hp ⊢
  exact hP.reflect_one hp

theorem repairSlopeTests (hP : FeasibleArray l.b V P r) (s : SampleIndex l) :
    s.slopeTests (l.nodalEquiv P) := by
  have h := s.selection_liesIn_gridNodes
  have hw := hP.edge h.wEdge.1 h.wEdge.2 (.inl rfl)
  have hk := (hP.edge h.kEdge.1 h.kEdge.2 (.inr (.inl rfl))).1
  have hu := (hP.edge h.uEdge.1 h.uEdge.2 (.inr (.inr rfl))).1
  rw [s.selection_wSlope P, l.polygon_B] at hw
  rw [s.selection_kSlope P, l.polygon_B] at hk
  rw [s.selection_uSlope P, l.polygon_B] at hu
  exact ⟨hw.1, hw.2 rfl, hk, hu⟩

theorem repairCellTests (hP : FeasibleArray l.b V P r) (i : Cell l) :
    ∀ a b e g, CellTests l V (center i).1 (center i).2.1 ((l.roundingEquiv r).rhat i)
      (sample (l.nodalEquiv P) i a b e g) := by
  rw [l.roundingEquiv_rhat, cellTests_iff_polygon]
  exact ⟨fun d => hP.repairSlopeTests (i, d), fun _ hc => hP.rows (l.centerEquiv i) hc⟩

theorem repairFeasible (hP : FeasibleArray l.b V P r) :
    Feasible (l.roundingEquiv r) (l.nodalEquiv P) V :=
  ⟨hP.price, fun j => hP.bound (l.nodeEquiv j), hP.repairReverse, hP.repairOdd,
    hP.repairCellTests⟩

end UnitPolygon.Recovery.FeasibleArray

theorem Repair.Level.L_b_le_of_feasibleArray (l : Repair.Level) (r : GridRounding l.b) :
    ∀ ⦃V P⦄, FeasibleArray l.b V P r → Repair.L_b (l.roundingEquiv r) ≤ V :=
  fun _ _ hP => hP.repairFeasible.L_b_le

end DelaunayDirect.WeakPrice
