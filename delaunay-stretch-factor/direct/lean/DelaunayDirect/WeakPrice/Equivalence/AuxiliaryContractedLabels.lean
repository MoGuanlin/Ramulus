module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedDevelopment
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryZeroPaths
import Mathlib.Basic.ExistsUnique

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

theorem AuxiliaryDevelopment.existsUnique_vertexMap_values {α : Type*}
    (E : AuxiliaryDevelopment n) (v : ∀ i, (E.cell i).Vertex → α)
    (h : ∀ b : Fin n,
      v b.castSucc (E.cell b.castSucc).exit = v b.succ ((E.cell b.succ).entry + 1) ∧
      v b.castSucc ((E.cell b.castSucc).exit + 1) = v b.succ (E.cell b.succ).entry) :
    ∃! g : E.boundary.Vertex → α, ∀ i x, g (E.vertexMap i x) = v i x := by
  have joins (i j : Fin (n + 1)) (hij : i.succ = j.castSucc) :
      v i (E.cell i).exit = v j (E.cell j).lowerStart ∧
      v i (E.cell i).upperEnd = v j (E.cell j).entry := by
    have hlt := Fin.succ_le_castSucc_iff.mp hij.le
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (hlt.trans_le j.le_last).ne
    have hb : b.succ = j := Fin.castSucc_injective _ hij
    subst j
    simpa only [AuxiliaryCell.lowerStart, AuxiliaryCell.upperEnd, ← Fin.succ_castSucc,
      E.d_internal, Option.elim_some] using h b
  have hr := (E.boundary.compatible_runs_iff_existsUnique
    (fun i x => v i ((E.cell i).lower x)) (fun i y => v i ((E.cell i).upper y))).mp (by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij
        simpa only [AuxiliaryCell.lower_last, AuxiliaryCell.lower_zero] using (joins i j hij).1
      · intro i j hij
        simpa only [AuxiliaryCell.upper_last, AuxiliaryCell.upper_zero] using (joins i j hij).2
      · exact congrArg (v 0) (((E.cell 0).meet_iff _ _).mpr (.inl ⟨E.d_zero, rfl, rfl⟩))
      · exact congrArg (v _) (((E.cell (Fin.last n)).meet_iff _ _).mpr
          (.inr ⟨E.d_last, rfl, rfl⟩)))
  refine (existsUnique_congr ?_).mp hr
  intro g
  constructor
  · rintro ⟨hl, hu⟩ i x
    rcases (E.cell i).vertices x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [E.vertexMap_lower, hl]
    · rw [E.vertexMap_upper, hu]
  · intro hg
    constructor
    · intro i x
      rw [← E.vertexMap_lower, hg]
    · intro i y
      rw [← E.vertexMap_upper, hg]

namespace CellLimits

open TerminalRefinement

variable {M B : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  {f : D.boundary.Vertex → ℝ}

def contractedCellLabel (f : D.boundary.Vertex → ℝ) (k : Fin (n + 1))
    (i : C.ContractedVertex k) : ℝ :=
  f (C.vertexMap k (C.retainedStart k i))

theorem contractedCellLabel_contractIndex (hf : D.boundary.SideAdmissible C.develop f)
    (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedCellLabel f k (C.contractIndex k x) = f (C.vertexMap k x) :=
  C.label_retainedStart_contractIndex hf k x

theorem contractedCellLabel_sideBounds (hf : D.boundary.SideAdmissible C.develop f)
    (k : Fin (n + 1)) :
    SideBounds (C.radius k) (C.contractedAngles k) (C.contractedCellLabel f k) := by
  intro i
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < C.gap k x ∧ C.contractIndex k x = i :=
    ⟨C.retainedStart k i, (C.mem_positiveGaps k _).mp (C.retainedStart_mem k i),
      C.contractIndex_retainedStart k i⟩
  rw [← C.contractIndex_add_one_of_pos k hx, C.contractedCellLabel_contractIndex hf,
    C.contractedCellLabel_contractIndex hf, C.gap_contractedAngles,
    C.contractedGap_contractIndex k hx]
  exact ((C.sideAdmissible_iff f).mp hf k x).trans_eq (C.dist_eq_chord k x)

theorem contractedCellLabel_join (hf : D.boundary.SideAdmissible C.develop f)
    (b : Fin D.blockCount) :
    let i := D.survivingCell b.castSucc
    let j := D.survivingCell b.succ
    C.contractedCellLabel f i (C.contractedExit i) =
        C.contractedCellLabel f j (C.contractedEntry j + 1) ∧
      C.contractedCellLabel f i (C.contractedExit i + 1) =
        C.contractedCellLabel f j (C.contractedEntry j) := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  have hy := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedExit, contractedEntry]
  rw [← C.contractIndex_add_one_of_pos _ hx, ← C.contractIndex_add_one_of_pos _ hy]
  simp only [C.contractedCellLabel_contractIndex hf]
  rw [D.survivingCell_castSucc, D.survivingCell_succ,
    (C.vertexMap_exit_endpoints _).1, (C.vertexMap_exit_endpoints _).2,
    (C.vertexMap_entry_endpoints _).1, (C.vertexMap_entry_endpoints _).2]
  obtain ⟨hl, hu⟩ := C.d_H_block_endpoints b
  exact ⟨hf.eq_of_d_H_eq_zero hl, hf.eq_of_d_H_eq_zero hu⟩

theorem existsUnique_contractedLabel (hf : D.boundary.SideAdmissible C.develop f) :
    ∃! g : C.contractedDevelopment.boundary.Vertex → ℝ,
      ∀ a x, g (C.contractedVertexMap a x) = f (C.vertexMap (D.survivingCell a) x) := by
  have h := C.contractedDevelopment.existsUnique_vertexMap_values
    (fun a => C.contractedCellLabel f (D.survivingCell a)) (C.contractedCellLabel_join hf)
  refine (existsUnique_congr ?_).mp h
  intro g
  constructor
  · intro hg a x
    exact (hg a (C.contractIndex _ x)).trans (C.contractedCellLabel_contractIndex hf _ x)
  · intro hg a i
    exact (congrArg g (C.contractedVertexMap_retainedStart a i).symm).trans (hg a _)

def contractedLabel (hf : D.boundary.SideAdmissible C.develop f) :
    C.contractedDevelopment.boundary.Vertex → ℝ :=
  (C.existsUnique_contractedLabel hf).exists.choose

variable (hf : D.boundary.SideAdmissible C.develop f)

@[simp] theorem contractedLabel_contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedLabel hf (C.contractedVertexMap a x) = f (C.vertexMap (D.survivingCell a) x) :=
  (C.existsUnique_contractedLabel hf).exists.choose_spec a x

theorem contractedLabel_cell (a : Fin (D.blockCount + 1)) :
    C.contractedLabel hf ∘ C.contractedDevelopment.vertexMap a =
      C.contractedCellLabel f (D.survivingCell a) := by
  funext i
  exact (congrArg (C.contractedLabel hf) (C.contractedVertexMap_retainedStart a i).symm).trans
    (C.contractedLabel_contractedVertexMap hf a _)

theorem contractedLabel_sideAdmissible :
    C.contractedDevelopment.boundary.SideAdmissible C.contractedDevelopment.develop
      (C.contractedLabel hf) := by
  apply (C.contractedDevelopment.sideAdmissible_iff _).mpr
  intro a
  rw [C.contractedLabel_cell hf]
  exact C.contractedCellLabel_sideBounds hf (D.survivingCell a)

theorem d_H_le_contractedDevelopment (a b : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a))
    (y : D.boundary.CellVertex (D.survivingCell b)) :
    D.boundary.d_H C.develop (C.vertexMap (D.survivingCell a) x)
        (C.vertexMap (D.survivingCell b) y) ≤
      C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
        (C.contractedVertexMap a x) (C.contractedVertexMap b y) := by
  refine (D.boundary.d_H_le_iff_labels _ _ _ _).mpr fun g hg => ?_
  simpa only [C.contractedLabel_contractedVertexMap] using
    (C.contractedLabel_sideAdmissible hg).le_d_H (C.contractedVertexMap a x)
      (C.contractedVertexMap b y)

end CellLimits

end DelaunayDirect.SaturatedPrice
