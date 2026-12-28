module

public import DelaunayDirect.WeakPrice.Repair.ProgramCounts
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set

variable {l : Level}

def intervalRow (lo y hi : ℝ) (upper : Bool) : ℝ :=
  if upper then y - hi else lo - y

theorem intervalRow_nonpos_iff {lo y hi : ℝ} :
    (∀ b, intervalRow lo y hi b ≤ 0) ↔ y ∈ Icc lo hi := by
  simp [Bool.forall_bool, intervalRow]

theorem intervalRow_abs_iff {y B : ℝ} :
    (∀ b, intervalRow (-B) y B b ≤ 0) ↔ |y| ≤ B := by
  rw [intervalRow_nonpos_iff, mem_Icc, abs_le]

theorem intervalRow_eq_iff {x y : ℝ} :
    (∀ b, intervalRow x y x b ≤ 0) ↔ y = x := by
  rw [intervalRow_nonpos_iff, Icc_self, mem_singleton_iff]

inductive SlopeRow
  | wBound (upper : Bool)
  | kBound (upper : Bool)
  | uBound (upper : Bool)
  | wNonpos
  deriving DecidableEq, Fintype

def SlopeRow.eval (row : SlopeRow) (B : ℝ) (Y : Jet) : ℝ :=
  match row with
  | .wBound b => intervalRow (-B) Y.d₁ B b
  | .kBound b => intervalRow (-B) Y.d₂ B b
  | .uBound b => intervalRow (-B) Y.d₃ B b
  | .wNonpos => Y.d₁

theorem SampleIndex.slopeTests_iff_rows (s : SampleIndex l) (F : Nodal l) :
    s.slopeTests F ↔ ∀ row : SlopeRow, row.eval l.B (s.data F) ≤ 0 := by
  constructor
  · rintro ⟨hw, hn, hk, hu⟩ row
    cases row with
    | wBound b => exact intervalRow_abs_iff.mpr hw b
    | kBound b => exact intervalRow_abs_iff.mpr hk b
    | uBound b => exact intervalRow_abs_iff.mpr hu b
    | wNonpos => exact hn
  · intro h
    exact ⟨intervalRow_abs_iff.mp (fun b => h (.wBound b)), h .wNonpos,
      intervalRow_abs_iff.mp (fun b => h (.kBound b)),
      intervalRow_abs_iff.mp (fun b => h (.uBound b))⟩

abbrev RightAngleNode (l : Level) := Fin (l.nk + 1) × Fin (l.nu + 1)

local instance : DecidableEq SampleChoice := inferInstance

inductive ProgramRow (l : Level)
  | price (upper : Bool)
  | bound (i : Node l) (upper : Bool)
  | reverse (i : Node l) (upper : Bool)
  | odd (i : RightAngleNode l) (upper : Bool)
  | slope (s : SampleIndex l) (row : SlopeRow)
  | label (s : SignedSampleIndex l)
  | direction (d : DirectionTestIndex l)
  deriving DecidableEq, Fintype

def ProgramRow.eval (row : ProgramRow l) (R : Rounding l) (F : Nodal l) (V : ℝ) : ℝ :=
  match row with
  | .price b => intervalRow (3/2) V (8/5) b
  | .bound i b => intervalRow (-4) (F i) 4 b
  | .reverse i b => intervalRow (F i) (F (i.1, i.2.1.rev, i.2.2.rev)) (F i) b
  | .odd i b =>
    let y := -F (Fin.last l.nw, i)
    intervalRow y (F (Fin.last l.nw, i.1.rev, i.2)) y b
  | .slope s a => a.eval l.B (s.data F)
  | .label s => -l.ρ - G (testSignEquiv s.2) (R.rhat s.1.1) (s.1.data F)
  | .direction d =>
    let ((s, b), j) := d
    let (w, k, _) := center s.1
    let r := R.rhat s.1
    let q := (l.directionEquiv j).val
    let Y := s.data F
    l₁ q * x w * v k r Y + l₂ q * C (testSignEquiv b) w k r Y - (x w * V + l.ρ)

theorem ProgramRow.label_nonpos_iff (R : Rounding l) (F : Nodal l) (V : ℝ)
    (s : SignedSampleIndex l) :
    (ProgramRow.label s).eval R F V ≤ 0 ↔ s.labelTest R F :=
  sub_nonpos

theorem ProgramRow.direction_nonpos_iff (R : Rounding l) (F : Nodal l) (V : ℝ)
    (d : DirectionTestIndex l) :
    (ProgramRow.direction d).eval R F V ≤ 0 ↔ d.coneTest R F V :=
  sub_nonpos

theorem Feasible.row_nonpos {R : Rounding l} {F : Nodal l} {V : ℝ} (h : Feasible R F V)
    (row : ProgramRow l) : row.eval R F V ≤ 0 := by
  obtain ⟨hs, hg, hd⟩ := (cellTests_iff_indexed R F V).mp h.tests
  cases row with
  | price b => exact intervalRow_nonpos_iff.mpr h.price b
  | bound i b => exact intervalRow_abs_iff.mpr (h.bound i) b
  | reverse i b => exact intervalRow_eq_iff.mpr (h.reverse i.1 i.2.1 i.2.2) b
  | odd i b => exact intervalRow_eq_iff.mpr (h.odd i.1 i.2) b
  | slope s a => exact (s.slopeTests_iff_rows F).mp (hs s) a
  | label s => exact (ProgramRow.label_nonpos_iff R F V s).mpr (hg s)
  | direction d => exact (ProgramRow.direction_nonpos_iff R F V d).mpr (hd d)

theorem feasible_iff_rows (R : Rounding l) (F : Nodal l) (V : ℝ) :
    Feasible R F V ↔ ∀ row : ProgramRow l, row.eval R F V ≤ 0 := by
  refine ⟨Feasible.row_nonpos, fun h => ?_⟩
  refine ⟨intervalRow_nonpos_iff.mp (fun b => h (.price b)),
    fun i => intervalRow_abs_iff.mp (fun b => h (.bound i b)),
    fun i j k => intervalRow_eq_iff.mp (fun b => h (.reverse (i, j, k) b)),
    fun j k => intervalRow_eq_iff.mp (fun b => h (.odd (j, k) b)),
    (cellTests_iff_indexed R F V).mpr ?_⟩
  exact ⟨fun s => (s.slopeTests_iff_rows F).mpr (fun a => h (.slope s a)),
    fun s => (ProgramRow.label_nonpos_iff R F V s).mp (h (.label s)),
    fun d => (ProgramRow.direction_nonpos_iff R F V d).mp (h (.direction d))⟩

end DelaunayDirect.WeakPrice.Repair
