module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTerminalRuns
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTransit

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set TerminalRefinement

structure AuxiliaryCell (a b : Option Separator) where
  n : ℕ
  size : 3 ≤ n + 1
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  θ : Fin (n + 1) → ℝ
  ordered : Ordered θ
  entry : Fin (n + 1)
  exit : Fin (n + 1)
  entryAt : a.elim (circleMap center radius (θ entry) = 0)
    (fun d => d.IsSide center radius θ entry)
  exitAt : b.elim (circleMap center radius (θ exit) = 1)
    (fun d => d.IsSide center radius θ exit)
  lt : a.elim 0 Separator.u < b.elim 1 Separator.u

namespace AuxiliaryCell

open BoundaryRun

variable {a b : Option Separator} {d : Separator} (C : AuxiliaryCell a b)

abbrev Vertex := Fin (C.n + 1)

instance instNeZero : NeZero C.n := by
  have := C.size
  exact NeZero.of_pos (by omega)

def vertex (k : C.Vertex) : ℂ := circleMap C.center C.radius (C.θ k)

def hull : Set ℂ := polygonHull C.center C.radius C.θ

theorem vertex_injective : Function.Injective C.vertex :=
  C.ordered.vertices_injective C.center C.radius_pos

theorem vertex_mem (k : C.Vertex) : C.vertex k ∈ C.hull :=
  vertex_mem_polygonHull _ _ _ k

theorem entrySide (D : AuxiliaryCell (some d) b) :
    d.IsSide D.center D.radius D.θ D.entry := D.entryAt

theorem exitSide (D : AuxiliaryCell a (some d)) :
    d.IsSide D.center D.radius D.θ D.exit := D.exitAt

theorem source_eq (D : AuxiliaryCell none b) : D.vertex D.entry = 0 := D.entryAt

theorem target_eq (D : AuxiliaryCell a none) : D.vertex D.exit = 1 := D.exitAt

theorem entry_mem : Complex.ofReal (a.elim 0 Separator.u) ∈ C.hull := by
  cases a with
  | none =>
    simpa only [Option.elim_none, Complex.ofReal_zero, C.source_eq] using C.vertex_mem C.entry
  | some d => exact C.entrySide.mem_polygonHull

theorem exit_mem : Complex.ofReal (b.elim 1 Separator.u) ∈ C.hull := by
  cases b with
  | none =>
    simpa only [Option.elim_none, Complex.ofReal_one, C.target_eq] using C.vertex_mem C.exit
  | some d => exact C.exitSide.mem_polygonHull

theorem segment_subset :
    segment ℝ (Complex.ofReal (a.elim 0 Separator.u)) (Complex.ofReal (b.elim 1 Separator.u)) ⊆
      C.hull :=
  (convex_polygonHull _ _ _).segment_subset C.entry_mem C.exit_mem

theorem source_off_exit (D : AuxiliaryCell none (some d)) :
    D.entry ≠ D.exit ∧ D.entry ≠ D.exit + 1 :=
  D.exitSide.terminal_off_side (s := D.entry) (by rw [D.entryAt, Complex.zero_im])

theorem target_off_entry (D : AuxiliaryCell (some d) none) :
    D.exit ≠ D.entry ∧ D.exit ≠ D.entry + 1 :=
  D.entrySide.terminal_off_side (s := D.exit) (by rw [D.exitAt, Complex.one_im])

theorem entry_ne_exit : C.entry ≠ C.exit := by
  cases a <;> cases b
  · exact singleton_terminals_ne C.source_eq C.target_eq
  · exact C.source_off_exit.1
  · exact C.target_off_entry.1.symm
  · exact (C.entrySide.entry_exit_order C.ordered C.radius_pos C.exitSide C.lt).1

abbrev lowerStart := a.elim C.entry (fun _ => C.entry + 1)

abbrev upperEnd := b.elim C.exit (fun _ => C.exit + 1)

abbrev lowerSteps := steps C.lowerStart C.exit
abbrev upperSteps := steps C.upperEnd C.entry

abbrev lower := forward C.lowerStart C.exit
abbrev upper := backward C.entry C.upperEnd

def lowerPoint (x : Fin (C.lowerSteps + 1)) : ℂ := C.vertex (C.lower x)
def upperPoint (y : Fin (C.upperSteps + 1)) : ℂ := C.vertex (C.upper y)

theorem lower_injective : Function.Injective C.lower := forward_injective _ _

theorem upper_injective : Function.Injective C.upper := backward_injective _ _

@[simp] theorem lower_zero : C.lower 0 = C.lowerStart := forward_zero _ _

@[simp] theorem lower_last : C.lower (Fin.last _) = C.exit := forward_last _ _

@[simp] theorem upper_zero : C.upper 0 = C.entry := backward_zero _ _

@[simp] theorem upper_last : C.upper (Fin.last _) = C.upperEnd := backward_last _ _

theorem lower_step (x : Fin C.lowerSteps) : C.lower x.succ = C.lower x.castSucc + 1 :=
  forward_step _ _ x

theorem upper_step (y : Fin C.upperSteps) : C.upper y.succ + 1 = C.upper y.castSucc :=
  backward_step _ _ y

theorem run_endpoints :
    (C.lowerPoint 0 = a.elim 0 Separator.L ∧ C.lowerPoint (Fin.last _) = b.elim 1 Separator.L) ∧
    (C.upperPoint 0 = a.elim 0 Separator.U ∧ C.upperPoint (Fin.last _) = b.elim 1 Separator.U) := by
  cases a <;> cases b
  · exact singleton_run_endpoints C.source_eq C.target_eq
  · exact C.exitSide.first_run_endpoints C.ordered C.radius_pos C.source_eq
  · exact C.entrySide.last_run_endpoints C.ordered C.radius_pos C.target_eq
  · exact C.entrySide.run_endpoints C.ordered C.radius_pos C.exitSide C.lt

@[simp] theorem lowerPoint_zero : C.lowerPoint 0 = a.elim 0 Separator.L :=
  C.run_endpoints.1.1

@[simp] theorem lowerPoint_last : C.lowerPoint (Fin.last _) = b.elim 1 Separator.L :=
  C.run_endpoints.1.2

@[simp] theorem upperPoint_zero : C.upperPoint 0 = a.elim 0 Separator.U :=
  C.run_endpoints.2.1

@[simp] theorem upperPoint_last : C.upperPoint (Fin.last _) = b.elim 1 Separator.U :=
  C.run_endpoints.2.2

theorem lowerSteps_eq_zero_iff : C.lowerSteps = 0 ↔ a.elim 0 Separator.L = b.elim 1 Separator.L := by
  rw [← C.lowerPoint_zero, ← C.lowerPoint_last, lowerPoint, lowerPoint,
    C.vertex_injective.eq_iff, C.lower_zero, C.lower_last]
  exact steps_eq_zero_iff _ _

theorem upperSteps_eq_zero_iff : C.upperSteps = 0 ↔ a.elim 0 Separator.U = b.elim 1 Separator.U := by
  rw [← C.upperPoint_zero, ← C.upperPoint_last, upperPoint, upperPoint,
    C.vertex_injective.eq_iff, C.upper_zero, C.upper_last]
  exact (steps_eq_zero_iff _ _).trans eq_comm

def separatorCount (a b : Option Separator) : ℕ := a.isSome.toNat + b.isSome.toNat

theorem steps_total : C.lowerSteps + C.upperSteps + separatorCount a b = C.n + 1 := by
  cases a <;> cases b
  · exact steps_add_of_ne C.entry_ne_exit
  · exact congrArg Nat.succ (C.exitSide.first_run_counts C.source_eq).2.2
  · exact congrArg Nat.succ (C.entrySide.last_run_counts C.target_eq).2.2
  · exact InternalRuns.steps_total C.entry_ne_exit

theorem advance : 0 < C.lowerSteps ∨ 0 < C.upperSteps := by
  have hs : separatorCount a b ≤ 2 := by cases a <;> cases b <;> simp [separatorCount]
  have := C.steps_total
  have := C.size
  omega

theorem terminal_steps_pos (h : a = none ∨ b = none) :
    0 < C.lowerSteps ∧ 0 < C.upperSteps := by
  cases a <;> cases b
  · exact ⟨(steps_pos_iff _ _).mpr C.entry_ne_exit, (steps_pos_iff _ _).mpr C.entry_ne_exit.symm⟩
  · obtain ⟨hl, hu, _⟩ := C.exitSide.first_run_counts C.source_eq
    exact ⟨hl, hu⟩
  · obtain ⟨hl, hu, _⟩ := C.entrySide.last_run_counts C.target_eq
    exact ⟨hl, hu⟩
  · simp at h

theorem vertices (k : C.Vertex) : k ∈ range C.lower ∨ k ∈ range C.upper := by
  cases a <;> cases b
  · exact (singleton_vertices C.entry_ne_exit k).1
  · exact (first_vertices C.entry C.exit k).1
  · exact (last_vertices C.entry C.exit k).1
  · exact or_iff_not_imp_left.mpr (InternalRuns.vertex_partition C.entry_ne_exit k).mpr

theorem meet_iff (x : Fin (C.lowerSteps + 1)) (y : Fin (C.upperSteps + 1)) :
    C.lower x = C.upper y ↔
      (a = none ∧ x = 0 ∧ y = 0) ∨ (b = none ∧ x = Fin.last _ ∧ y = Fin.last _) := by
  cases a <;> cases b <;>
    simp only [reduceCtorEq, true_and, false_and, false_or, or_false, iff_false]
  · exact singleton_meet_iff C.entry_ne_exit x y
  · exact first_meet_iff (s := C.entry) (j := C.exit) x y
  · exact last_meet_iff (i := C.entry) (t := C.exit) x y
  · exact fun h => (InternalRuns.vertex_partition C.entry_ne_exit _).mp ⟨y, rfl⟩ ⟨x, h⟩

abbrev Step := Fin C.lowerSteps ⊕ Fin C.upperSteps

def sideStart : C.Step → C.Vertex :=
  Sum.elim (forwardSide C.lowerStart C.exit) (backwardSide C.entry C.upperEnd)

@[simp] theorem sideStart_lower (x : Fin C.lowerSteps) :
    C.sideStart (.inl x) = C.lower x.castSucc := rfl

@[simp] theorem sideStart_upper (y : Fin C.upperSteps) :
    C.sideStart (.inr y) = C.upper y.succ := rfl

theorem sideStart_injective : Function.Injective C.sideStart := by
  apply sides_injective_of_meet
  rintro _ ⟨⟨x, rfl⟩, ⟨y, h⟩⟩
  rcases (C.meet_iff x y).mp h.symm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact Or.inr (h.symm.trans C.upper_zero)
  · exact Or.inl C.lower_last

theorem mem_range_sideStart (k : C.Vertex) :
    k ∈ range C.sideStart ↔ (a = none ∨ k ≠ C.entry) ∧ (b = none ∨ k ≠ C.exit) := by
  cases a <;> cases b <;>
    simp only [reduceCtorEq, true_or, false_or, true_and, and_true, iff_true]
  · exact (singleton_sides_bijective C.entry_ne_exit).2 k
  · exact first_side_partition C.entry_ne_exit k
  · exact last_side_partition C.entry_ne_exit.symm k
  · exact InternalRuns.side_partition C.entry_ne_exit k

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice
