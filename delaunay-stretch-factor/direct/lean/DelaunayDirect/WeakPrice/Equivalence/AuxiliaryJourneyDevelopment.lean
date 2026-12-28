module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyCell
public import Mathlib.Order.Fin.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

open Real Set TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)

local notation "m" => (j.val - i.val)
local notation "S" => p i.castSucc
local notation "T" => p j.succ

def offset (t : ℕ) : Fin (m + t) ↪o Fin (n + t) :=
  (Fin.natAddOrderEmb i.val).comp (Fin.castLEOrderEmb (by have := P.le; omega))

@[simp] theorem offset_val (t : ℕ) (k : Fin (m + t)) :
    (P.offset t k).val = i.val + k.val := rfl

theorem mem_range_offset (t : ℕ) (k : Fin (n + t)) :
    k ∈ range (P.offset t) ↔ i.val ≤ k.val ∧ k.val < j.val + t := by
  have := P.le
  constructor
  · rintro ⟨a, rfl⟩
    rw [P.offset_val]
    omega
  · rintro ⟨hl, hr⟩
    exact ⟨⟨k.val - i.val, by omega⟩, Fin.ext (Nat.add_sub_of_le hl)⟩

abbrev cellIndex : Fin (m + 1) ↪o Fin (n + 1) := P.offset 1

abbrev cutIndex : Fin (m + 2) ↪o Fin (n + 2) := P.offset 2

abbrev separatorIndex : Fin m ↪o Fin n := P.offset 0

theorem range_cellIndex : range P.cellIndex = Icc i j := by
  ext k
  exact (P.mem_range_offset 1 k).trans (and_congr Iff.rfl Nat.lt_succ_iff)

theorem mem_range_separatorIndex (r : Fin n) :
    r ∈ range P.separatorIndex ↔ i ≤ r.castSucc ∧ r.succ ≤ j :=
  P.mem_range_offset 0 r

theorem cellIndex_mem (k : Fin (m + 1)) : P.cellIndex k ∈ Icc i j := by
  rw [← P.range_cellIndex]
  exact mem_range_self k

theorem separatorIndex_mem (r : Fin m) :
    i ≤ (P.separatorIndex r).castSucc ∧ (P.separatorIndex r).succ ≤ j :=
  (P.mem_range_separatorIndex _).mp (mem_range_self r)

@[simp] theorem cellIndex_zero : P.cellIndex 0 = i := rfl

@[simp] theorem cellIndex_last : P.cellIndex (Fin.last m) = j :=
  Fin.ext (Nat.add_sub_of_le P.le)

@[simp] theorem cutIndex_zero : P.cutIndex 0 = i.castSucc := rfl

@[simp] theorem cutIndex_last : P.cutIndex (Fin.last (m + 1)) = j.succ :=
  congrArg Fin.succ P.cellIndex_last

@[simp] theorem cutIndex_castSucc (k : Fin (m + 1)) :
    P.cutIndex k.castSucc = (P.cellIndex k).castSucc := rfl

@[simp] theorem cutIndex_succ (k : Fin (m + 1)) :
    P.cutIndex k.succ = (P.cellIndex k).succ := rfl

@[simp] theorem cellIndex_castSucc (r : Fin m) :
    P.cellIndex r.castSucc = (P.separatorIndex r).castSucc := rfl

@[simp] theorem cellIndex_succ (r : Fin m) :
    P.cellIndex r.succ = (P.separatorIndex r).succ := rfl

theorem cut_cutIndex_none_iff (a : Fin (m + 2)) :
    P.cut (P.cutIndex a) = none ↔ a = 0 ∨ a = Fin.last _ := by
  rw [P.cut_none_iff, mem_Ioo, ← P.cutIndex_zero, ← P.cutIndex_last,
    P.cutIndex.lt_iff_lt, P.cutIndex.lt_iff_lt, Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last]
  simp only [not_and_or, not_not]

def development : AuxiliaryDevelopment m where
  d a := P.cut (P.cutIndex a)
  none_iff := P.cut_cutIndex_none_iff
  cell k := P.cell (P.cellIndex_mem k)

theorem development_sideBounds_iff (k : Fin (m + 1)) (f : (D.cell (P.cellIndex k)).Vertex → ℝ) :
    SideBounds (P.development.cell k).radius (P.development.cell k).θ (fun a => f a / dist S T) ↔
      SideBounds (D.cell (P.cellIndex k)).radius (D.cell (P.cellIndex k)).θ f :=
  P.cell_sideBounds_iff (P.cellIndex_mem k) f

theorem original_source :
    D.vertexMap (P.cellIndex 0) (P.development.cell 0).entry = x := P.vertexMap_entry

theorem original_target :
    D.vertexMap (P.cellIndex (Fin.last m)) (P.development.cell (Fin.last m)).exit = y := by
  change D.vertexMap (P.cellIndex (Fin.last m)) (P.exit (P.cellIndex (Fin.last m))) = y
  rw [P.cellIndex_last, P.vertexMap_exit]

theorem exit_internal (r : Fin m) :
    (P.development.cell r.castSucc).exit = (D.cell (P.separatorIndex r).castSucc).exit :=
  P.exit_of_lt ((P.separatorIndex r).castSucc_lt_succ.trans_le (P.separatorIndex_mem r).2)

theorem entry_internal (r : Fin m) :
    (P.development.cell r.succ).entry = (D.cell (P.separatorIndex r).succ).entry :=
  P.entry_of_lt ((P.separatorIndex_mem r).1.trans_lt (P.separatorIndex r).castSucc_lt_succ)

theorem development_exitAngle (r : Fin m) :
    P.development.exitAngle r = D.exitAngle (P.separatorIndex r) :=
  P.cell_exitAngle (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem development_entryAngle (r : Fin m) :
    P.development.entryAngle r = D.entryAngle (P.separatorIndex r) :=
  P.cell_entryAngle (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem strictlyLegal_iff :
    P.development.StrictlyLegal ↔
      ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j → D.exitAngle r + D.entryAngle r < π := by
  simp only [StrictlyLegal, P.development_exitAngle, P.development_entryAngle]
  constructor
  · intro h r hi hj
    obtain ⟨q, rfl⟩ := (P.mem_range_separatorIndex r).mpr ⟨hi, hj⟩
    exact h q
  · exact fun h r => h _ (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem strictlyLegal (h : D.StrictlyLegal) : P.development.StrictlyLegal :=
  P.strictlyLegal_iff.mpr fun r _ _ => h r

def test (h : D.StrictlyLegal) : AuxiliaryTest m := ⟨P.development, P.strictlyLegal h⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion
