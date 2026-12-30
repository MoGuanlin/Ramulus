module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedDevelopment
import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

namespace RunGluing

variable {k n : ℕ} {α : Type*}

def rows (r : Fin k → ℕ) (f : Fin ((∑ i, r i) + 1) → α) (i : Fin k) : List α :=
  List.ofFn fun x => f (index r i x)

theorem rows_injective (r : Fin k → ℕ) (hk : 0 < k) :
    Function.Injective (rows (α := α) r) := by
  intro f g he
  funext z
  obtain ⟨i, x, rfl⟩ := exists_index r hk z
  exact congrFun (List.ofFn_injective (congrFun he i)) x

variable {r : Fin (n + 2) → ℕ} {s : Fin (n + 1) → ℕ} (j : Fin (n + 1))
  (hs : s = Fin.contractNth j.castSucc (· + ·) r)
include hs

theorem total_of_contractNth : (∑ i, s i) = ∑ i, r i := by
  rw [← partialSum_last, ← partialSum_last, hs, Fin.partialSum_contractNth,
    Function.comp_apply, Fin.succ_castSucc j, Fin.succAbove_ne_last_last j.succ.castSucc_ne_last]

theorem cast_cut_of_contractNth (a : Fin (n + 2)) :
    (cut s a).cast (congrArg Nat.succ (total_of_contractNth j hs)) =
      cut r (j.castSucc.succ.succAbove a) := by
  apply Fin.ext
  change Fin.partialSum s a = Fin.partialSum r _
  rw [hs]
  exact congrFun (Fin.partialSum_contractNth r j.castSucc) a

theorem rows_of_contractNth (f : Fin ((∑ i, r i) + 1) → α) :
    rows s (f ∘ Fin.cast (congrArg Nat.succ (total_of_contractNth j hs))) =
      Fin.contractNth j.castSucc (fun p q : List α => p.dropLast ++ q) (rows r f) := by
  funext i
  have hstart := congrArg Fin.val (cast_cut_of_contractNth j hs i.castSucc)
  rw [Fin.val_cast, AuxiliaryDevelopment.skipCut_castSucc] at hstart
  rcases eq_or_ne i j with rfl | hi
  · have he : s i = r i.castSucc + r i.succ := by
      rw [hs, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    rw [Fin.succAbove_succ_self] at hstart
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    apply ofFn_join he
    · intro x
      exact congrArg f (Fin.ext (congrArg (· + x.val) hstart))
    · intro y
      apply congrArg f
      simp only [Fin.ext_iff, Fin.val_cast, index, val_rightIndex, hstart,
        ← Fin.succ_castSucc i, val_cut_succ, add_assoc]
  · have hne : j.castSucc.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    have he : s i = r (j.succ.succAbove i) := by
      rw [hs, Fin.contractNth_apply_of_ne _ _ _ _ hne, AuxiliaryDevelopment.sameCell_of_ne j hi]
    rw [Fin.contractNth_apply_of_ne _ _ _ _ hne, AuxiliaryDevelopment.sameCell_of_ne j hi,
      rows, rows, List.ofFn_congr (congrArg Nat.succ he)]
    exact congrArg List.ofFn (funext fun x => congrArg f (Fin.ext (congrArg (· + x.val) hstart)))

end RunGluing

namespace AuxiliaryDevelopment

open Real RunGluing

variable {n : ℕ}

instance instNeZeroBoundarySize (D : AuxiliaryDevelopment n) :
    NeZero (D.boundary.L + D.boundary.U) := D.boundary.instNeZeroSize

theorem rows_develop_lower (D : AuxiliaryDevelopment n) :
    rows D.boundary.lowerSteps (D.develop ∘ D.boundary.lower) =
      fun i => List.ofFn (D.cell i).lowerPoint :=
  funext fun i => congrArg List.ofFn (funext (D.develop_lower i))

theorem rows_develop_upper (D : AuxiliaryDevelopment n) :
    rows D.boundary.upperSteps (D.develop ∘ D.boundary.upper) =
      fun i => List.ofFn (D.cell i).upperPoint :=
  funext fun i => congrArg List.ofFn (funext (D.develop_upper i))

variable (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

theorem tiedDevelopment_L :
    (D.tiedDevelopment j h).boundary.L = D.boundary.L :=
  total_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)

theorem tiedDevelopment_U :
    (D.tiedDevelopment j h).boundary.U = D.boundary.U :=
  total_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)

theorem tiedDevelopment_size :
    (D.tiedDevelopment j h).boundary.L + (D.tiedDevelopment j h).boundary.U =
      D.boundary.L + D.boundary.U :=
  congrArg₂ (· + ·) (D.tiedDevelopment_L j h) (D.tiedDevelopment_U j h)

def tiedBoundary : (D.tiedDevelopment j h).boundary.Vertex ≃o D.boundary.Vertex :=
  Fin.castOrderIso (D.tiedDevelopment_size j h)

@[simp] theorem tiedBoundary_val (z : (D.tiedDevelopment j h).boundary.Vertex) :
    (D.tiedBoundary j h z).val = z.val := rfl

private theorem castOrderIso_add_one {a b : ℕ} [NeZero a] [NeZero b] (e : a = b) (x : Fin a) :
    Fin.castOrderIso e (x + 1) = Fin.castOrderIso e x + 1 := by
  subst b
  rfl

@[simp] theorem tiedBoundary_add_one (z : (D.tiedDevelopment j h).boundary.Vertex) :
    D.tiedBoundary j h (z + 1) = D.tiedBoundary j h z + 1 :=
  castOrderIso_add_one (D.tiedDevelopment_size j h) z

theorem tiedBoundary_lower (x : Fin ((D.tiedDevelopment j h).boundary.L + 1)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.lower x) =
      D.boundary.lower (x.cast (congrArg Nat.succ (D.tiedDevelopment_L j h))) :=
  Fin.ext rfl

theorem tiedBoundary_upper (y : Fin ((D.tiedDevelopment j h).boundary.U + 1)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.upper y) =
      D.boundary.upper (y.cast (congrArg Nat.succ (D.tiedDevelopment_U j h))) := by
  apply Fin.ext
  rw [D.tiedBoundary_val, BoundaryLists.val_upper, BoundaryLists.val_upper]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_cast, D.tiedDevelopment_size]

theorem tiedBoundary_lowerCut (a : Fin (n + 2)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.lowerCut a) =
      D.boundary.lowerCut (j.castSucc.succ.succAbove a) := by
  rw [BoundaryLists.lowerCut, BoundaryLists.lowerCut, D.tiedBoundary_lower,
    cast_cut_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)]

theorem tiedBoundary_upperCut (a : Fin (n + 2)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.upperCut a) =
      D.boundary.upperCut (j.castSucc.succ.succAbove a) := by
  rw [BoundaryLists.upperCut, BoundaryLists.upperCut, D.tiedBoundary_upper,
    cast_cut_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)]

@[simp] theorem tiedBoundary_joinLower (k : Fin n) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.joinLower k) =
      D.boundary.joinLower (j.succAbove k) := by
  rw [BoundaryLists.joinLower, BoundaryLists.joinLower, D.tiedBoundary_lowerCut, skipCut_internal]

@[simp] theorem tiedBoundary_joinUpper (k : Fin n) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.joinUpper k) =
      D.boundary.joinUpper (j.succAbove k) := by
  rw [BoundaryLists.joinUpper, BoundaryLists.joinUpper, D.tiedBoundary_upperCut, skipCut_internal]

@[simp] theorem develop_tiedBoundary (z : (D.tiedDevelopment j h).boundary.Vertex) :
    D.develop (D.tiedBoundary j h z) = (D.tiedDevelopment j h).develop z := by
  rcases (D.tiedDevelopment j h).boundary.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [D.tiedBoundary_lower]
    have he := rows_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)
      (D.develop ∘ D.boundary.lower)
    rw [D.rows_develop_lower, ← D.tiedDevelopment_lowerPoints, ← rows_develop_lower] at he
    exact congrFun (rows_injective _ (Nat.succ_pos n) he) x
  · rw [D.tiedBoundary_upper]
    have he := rows_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)
      (D.develop ∘ D.boundary.upper)
    rw [D.rows_develop_upper, ← D.tiedDevelopment_upperPoints, ← rows_develop_upper] at he
    exact congrFun (rows_injective _ (Nat.succ_pos n) he) y

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
