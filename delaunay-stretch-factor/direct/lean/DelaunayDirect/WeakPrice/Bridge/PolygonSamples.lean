module

public import DelaunayDirect.WeakPrice.Bridge.PolygonGrid
public import DelaunayDirect.WeakPrice.Repair.SparseForms

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set UnitPolygon.Recovery

variable {l : Level}

def Level.nodalEquiv (l : Level) : NodalArray l.b ≃ Nodal l :=
  l.nodeEquiv.symm.arrowCongr (Equiv.refl ℝ)

@[simp] theorem nodalExtension_nodePoint (P : NodalArray l.b) (j : Node l) :
    nodalExtension P (nodePoint j) = l.nodalEquiv P j :=
  nodalExtension_apply P (nodePoint_mem_gridNodes j)

private theorem gridCoord_step {n : ℕ} (l : Level) (x : ℝ) (j : Fin n) :
    l.gridCoord x (corner j false) + UnitPolygon.h₀ l.b = l.gridCoord x (corner j true) := by
  rw [l.polygon_h₀]
  exact (sub_eq_iff_eq_add'.mp (l.gridCoord_succ_sub x j)).symm

namespace SampleIndex

def selection (s : SampleIndex l) : CellSelection where
  vertex := nodePoint s.vertex
  wBase := nodePoint (s.wNode false)
  kBase := nodePoint (s.kNode false)
  uBase := nodePoint (s.uNode false)

theorem selection_vertex (s : SampleIndex l) :
    s.selection.vertex = nodePoint s.vertex := rfl

theorem selection_wBase (s : SampleIndex l) :
    s.selection.wBase = nodePoint (s.wNode false) := rfl

theorem selection_kBase (s : SampleIndex l) :
    s.selection.kBase = nodePoint (s.kNode false) := rfl

theorem selection_uBase (s : SampleIndex l) :
    s.selection.uBase = nodePoint (s.uNode false) := rfl

theorem selection_wTip (s : SampleIndex l) :
    s.selection.wBase + UnitPolygon.h₀ l.b • ((1, 0, 0) : Triple) =
      nodePoint (s.wNode true) := by
  simp only [selection_wBase, wNode, nodePoint, cellVertex, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, mul_one, mul_zero, add_zero, gridCoord_step]

theorem selection_kTip (s : SampleIndex l) :
    s.selection.kBase + UnitPolygon.h₀ l.b • ((0, 1, 0) : Triple) =
      nodePoint (s.kNode true) := by
  simp only [selection_kBase, kNode, nodePoint, cellVertex, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, mul_one, mul_zero, add_zero, gridCoord_step]

theorem selection_uTip (s : SampleIndex l) :
    s.selection.uBase + UnitPolygon.h₀ l.b • ((0, 0, 1) : Triple) =
      nodePoint (s.uNode true) := by
  simp only [selection_uBase, uNode, nodePoint, cellVertex, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, mul_one, mul_zero, add_zero, gridCoord_step]

theorem selection_liesIn (s : SampleIndex l) :
    s.selection.LiesIn l.b (cellVertices l.b (center s.1)) := by
  obtain ⟨i, a, b, e, g⟩ := s
  have h := nodePoint_cellVertex_mem_cellVertices i
  refine ⟨h a, ⟨h (false, b), ?_⟩, ⟨h (e.1, false, e.2), ?_⟩, ⟨h (g.1, g.2, false), ?_⟩⟩
  · rw [selection_wTip]
    exact h (true, b)
  · rw [selection_kTip]
    exact h (e.1, true, e.2)
  · rw [selection_uTip]
    exact h (g.1, g.2, true)

theorem selection_liesIn_gridNodes (s : SampleIndex l) :
    s.selection.LiesIn l.b (gridNodes l.b) :=
  s.selection_liesIn.mono (center_mem_gridCenters s.1)

end SampleIndex

def Jet.rowData (J : Jet) : RowData := (J.val, J.d₁, J.d₂, J.d₃)

namespace SampleIndex

variable (s : SampleIndex l) (P : NodalArray l.b)

theorem selection_value :
    nodalExtension P s.selection.vertex = (s.data (l.nodalEquiv P)).val := by
  rw [s.selection_vertex, nodalExtension_nodePoint]
  rfl

theorem selection_wSlope :
    forwardSlope l.b (nodalExtension P) s.selection.wBase (1, 0, 0) =
      (s.data (l.nodalEquiv P)).d₁ := by
  rw [forwardSlope, s.selection_wTip, s.selection_wBase, nodalExtension_nodePoint,
    nodalExtension_nodePoint, l.polygon_h₀]
  rfl

theorem selection_kSlope :
    forwardSlope l.b (nodalExtension P) s.selection.kBase (0, 1, 0) =
      (s.data (l.nodalEquiv P)).d₂ := by
  rw [forwardSlope, s.selection_kTip, s.selection_kBase, nodalExtension_nodePoint,
    nodalExtension_nodePoint, l.polygon_h₀]
  rfl

theorem selection_uSlope :
    forwardSlope l.b (nodalExtension P) s.selection.uBase (0, 0, 1) =
      (s.data (l.nodalEquiv P)).d₃ := by
  rw [forwardSlope, s.selection_uTip, s.selection_uBase, nodalExtension_nodePoint,
    nodalExtension_nodePoint, l.polygon_h₀]
  rfl

theorem selection_data :
    s.selection.data l.b (nodalExtension P) = (s.data (l.nodalEquiv P)).rowData := by
  rw [CellSelection.data, s.selection_value, s.selection_wSlope, s.selection_kSlope,
    s.selection_uSlope]
  rfl

end SampleIndex

private theorem lower_corner_of_step {n : ℕ} {x δ : ℝ} {j : Fin n} {b : Bool}
    (hδ : 0 < δ) (h : l.gridCoord x (corner j b) + δ ∈ l.gridInterval x j) :
    b = false := by
  cases b with
  | false => rfl
  | true => exact ((lt_add_of_pos_right _ hδ).not_ge h.2).elim

theorem range_selection (i : Cell l) :
    range (fun d : SampleChoice => SampleIndex.selection (i, d)) =
      {c : CellSelection | c.LiesIn l.b (cellVertices l.b (center i))} := by
  refine Subset.antisymm (range_subset_iff.mpr fun d =>
    SampleIndex.selection_liesIn (i, d)) ?_
  intro c hc
  change c.LiesIn l.b (cellVertices l.b (center i)) at hc
  rw [← range_nodePoint_cellVertex] at hc
  obtain ⟨a, ha⟩ := hc.vertex
  obtain ⟨⟨w, b⟩, hw⟩ := hc.wEdge.1
  obtain ⟨⟨e, k, f⟩, hk⟩ := hc.kEdge.1
  obtain ⟨⟨g, h, u⟩, hu⟩ := hc.uEdge.1
  have hbox := hc.mono (range_subset_iff.mpr (nodePoint_cellVertex_mem i))
  have hw' := hbox.wEdge.2
  have hk' := hbox.kEdge.2
  have hu' := hbox.uEdge.2
  rw [← hw] at hw'
  rw [← hk] at hk'
  rw [← hu] at hu'
  have hδ : 0 < UnitPolygon.h₀ l.b • (1 : ℝ) := by
    rw [smul_eq_mul, mul_one]
    exact h₀_pos _
  have hW : w = false := lower_corner_of_step hδ hw'.1
  have hK : k = false := lower_corner_of_step hδ hk'.2.1
  have hU : u = false := lower_corner_of_step hδ hu'.2.2
  subst w k u
  refine ⟨(a, b, (e, f), (g, h)), ?_⟩
  change _ = CellSelection.mk c.vertex c.wBase c.kBase c.uBase
  rw [← ha, ← hw, ← hk, ← hu]
  rfl

theorem forall_selection_data_iff (P : NodalArray l.b) (i : Cell l) (test : RowData → Prop) :
    (∀ c : CellSelection, c.LiesIn l.b (cellVertices l.b (center i)) →
      test (c.data l.b (nodalExtension P))) ↔
    ∀ a b e g, test (sample (l.nodalEquiv P) i a b e g).rowData := by
  change (∀ c ∈ {c : CellSelection | c.LiesIn l.b (cellVertices l.b (center i))},
    test (c.data l.b (nodalExtension P))) ↔ _
  rw [← range_selection, forall_mem_range]
  simp only [SampleIndex.selection_data, SampleIndex.data, Prod.forall]

end DelaunayDirect.WeakPrice.Repair
