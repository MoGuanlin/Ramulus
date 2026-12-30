module

public import DelaunayDirect.NumericInterface.UpperProfileCommonPhase
public import DelaunayDirect.NumericInterface.UpperProfileSimpleCorners
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DelaunayDirect

open Real Set ProfileGrid

namespace ProfilePositive

structure Leaf where
  index : ℕ
  depth : ℕ
  phase : Fin 129
  deriving DecidableEq, Repr

inductive Plan where
  | leaf (phase : Fin 129)
  | split (left right : Plan)

namespace Plan

def leaves : Plan → ℕ → ℕ → List Leaf
  | .leaf i, n, m => [⟨n, m, i⟩]
  | .split p q, n, m => p.leaves (2 * n) (m + 1) ++ q.leaves (2 * n + 1) (m + 1)

variable {l h : ℝ}

theorem iUnion_leaves (p : Plan) (hlh : l ≤ h) (n m : ℕ) :
    (⋃ v ∈ p.leaves n m, cell l h v.index v.depth) = cell l h n m := by
  induction p generalizing n m with
  | leaf i => simp [leaves]
  | split p q hp hq =>
    simp only [leaves, List.mem_append, iUnion_or, iUnion_union_distrib]
    rw [hp, hq, cell_split hlh]

theorem cover (p : Plan) (hlh : l ≤ h) :
    (⋃ v ∈ p.leaves 0 0, cell l h v.index v.depth) = Icc l h := by
  rw [p.iUnion_leaves hlh, cell_root]

theorem cell_subset {p : Plan} {v : Leaf} (hlh : l ≤ h) (hv : v ∈ p.leaves 0 0) :
    cell l h v.index v.depth ⊆ Icc l h :=
  iUnion₂_subset_iff.mp (p.cover hlh).subset v hv

theorem cover_prod {N : ℕ} (p : Fin N → Plan) (hlh : l ≤ h) {J : Fin N → Set ℝ} {I : Set ℝ}
    (hJ : (⋃ j, J j) = I) :
    (⋃ j, ⋃ v ∈ (p j).leaves 0 0, cell l h v.index v.depth ×ˢ J j) = Icc l h ×ˢ I := by
  simp_rw [← iUnion₂_prod_const, cover _ hlh, ← prod_iUnion, hJ]

local notation "φ" => Plan.leaf
local infixr:65 " ⧓ " => Plan.split

def table1 : Fin 32 → Plan :=
  [  φ 102 ⧓ φ 87, φ 102 ⧓ φ 87, φ 102 ⧓ φ 87, φ 102 ⧓ φ 87, φ 102 ⧓ φ 87,
   φ 102 ⧓ φ 86, φ 102 ⧓ φ 86, φ 102 ⧓ φ 86,
   φ 102 ⧓ φ 86, φ 102 ⧓ φ 86, φ 102 ⧓ φ 86, φ 102 ⧓ φ 86, φ 102 ⧓ φ 86,
   φ 102 ⧓ φ 86, φ 102 ⧓ φ 86, φ 102 ⧓ φ 86,
   φ 102 ⧓ φ 86, φ 102 ⧓ φ 85, φ 103 ⧓ φ 79 ⧓ φ 75, φ 103 ⧓ φ 79 ⧓ φ 75,
   φ 103 ⧓ φ 79 ⧓ φ 74, φ 103 ⧓ φ 79 ⧓ φ 74, φ 103 ⧓ φ 78 ⧓ φ 74,
   φ 104 ⧓ φ 78 ⧓ φ 74,
   φ 104 ⧓ φ 78 ⧓ φ 73, φ 105 ⧓ φ 77 ⧓ φ 73, φ 106 ⧓ φ 77 ⧓ φ 73,
   φ 107 ⧓ φ 77 ⧓ φ 72, φ 108 ⧓ φ 76 ⧓ φ 72, φ 110 ⧓ φ 76 ⧓ φ 72,
   (φ 86 ⧓ φ 80) ⧓ φ 75 ⧓ φ 70 ⧓ φ 68, (φ 85 ⧓ φ 79) ⧓ φ 75 ⧓ φ 69 ⧓ φ 67].get

def table2 : Fin 64 → Plan :=
  [  φ 76 ⧓ φ 65 ⧓ φ 57, φ 76 ⧓ φ 65 ⧓ φ 57, φ 76 ⧓ φ 65 ⧓ φ 57, φ 76 ⧓ φ 65 ⧓ φ 57,
   φ 76 ⧓ φ 65 ⧓ φ 57, φ 76 ⧓ φ 65 ⧓ φ 55 ⧓ φ 51, φ 76 ⧓ φ 64 ⧓ φ 55 ⧓ φ 51,
   (φ 72 ⧓ φ 68) ⧓ φ 64 ⧓ φ 55 ⧓ φ 51,
   (φ 72 ⧓ φ 68) ⧓ φ 64 ⧓ φ 54 ⧓ φ 51, (φ 72 ⧓ φ 68) ⧓ φ 64 ⧓ φ 54 ⧓ φ 51,
   (φ 72 ⧓ φ 68) ⧓ φ 64 ⧓ φ 54 ⧓ φ 49 ⧓ φ 47,
   (φ 72 ⧓ φ 68) ⧓ φ 64 ⧓ φ 54 ⧓ φ 49 ⧓ φ 47,
   (φ 71 ⧓ φ 68) ⧓ φ 64 ⧓ φ 54 ⧓ φ 48 ⧓ φ 46,
   (φ 71 ⧓ φ 68) ⧓ (φ 61 ⧓ φ 57) ⧓ φ 53 ⧓ φ 48 ⧓ φ 45,
   (φ 71 ⧓ φ 67) ⧓ (φ 60 ⧓ φ 57) ⧓ (φ 52 ⧓ φ 50) ⧓ φ 47 ⧓ φ 43,
   (φ 71 ⧓ φ 67) ⧓ (φ 60 ⧓ φ 56) ⧓ (φ 52 ⧓ φ 49) ⧓ φ 46 ⧓ φ 41,
   (φ 71 ⧓ φ 67) ⧓ (φ 60 ⧓ φ 56) ⧓ (φ 51 ⧓ φ 48) ⧓ φ 44 ⧓ φ 38,
   (φ 71 ⧓ φ 67) ⧓ (φ 60 ⧓ φ 55 ⧓ φ 53) ⧓ (φ 50 ⧓ φ 47) ⧓ φ 42 ⧓ φ 34,
   (φ 70 ⧓ φ 67) ⧓ (φ 59 ⧓ φ 54 ⧓ φ 52) ⧓ (φ 50 ⧓ φ 45) ⧓ φ 40,
   (φ 70 ⧓ φ 65 ⧓ φ 63) ⧓ (φ 59 ⧓ φ 54 ⧓ φ 52) ⧓ (φ 48 ⧓ φ 42) ⧓ φ 35,
   (φ 70 ⧓ φ 65 ⧓ φ 62) ⧓ (φ 59 ⧓ φ 53 ⧓ φ 51) ⧓ (φ 46 ⧓ φ 38) ⧓ φ 30,
   (φ 70 ⧓ φ 65 ⧓ φ 62) ⧓ ((φ 57 ⧓ φ 55) ⧓ φ 53 ⧓ φ 50) ⧓ (φ 43 ⧓ φ 34) ⧓ φ 25,
   (φ 70 ⧓ φ 65 ⧓ φ 61) ⧓ ((φ 57 ⧓ φ 54) ⧓ (φ 51 ⧓ φ 49) ⧓ φ 47) ⧓ φ 40 ⧓ φ 20,
   (φ 70 ⧓ φ 64 ⧓ φ 61) ⧓ ((φ 56 ⧓ φ 53 ⧓ φ 52) ⧓ φ 50 ⧓ φ 42) ⧓ φ 34 ⧓ φ 15,
   (φ 69 ⧓ φ 64 ⧓ φ 59 ⧓ φ 57) ⧓ (((φ 55 ⧓ φ 54) ⧓ φ 52 ⧓ φ 49) ⧓ φ 47 ⧓ φ 37) ⧓ φ 35,
   ((φ 68 ⧓ φ 66) ⧓ φ 63 ⧓ φ 59 ⧓ φ 57) ⧓ (((φ 54 ⧓ φ 52) ⧓ φ 49 ⧓ φ 45) ⧓ φ 46) ⧓ φ 25,
   ((φ 67 ⧓ φ 65) ⧓ φ 63 ⧓ φ 58 ⧓ φ 55 ⧓ φ 54) ⧓ (((φ 52 ⧓ φ 49) ⧓ φ 46) ⧓ φ 37) ⧓ φ 18,
   ((φ 67 ⧓ φ 65) ⧓ (φ 61 ⧓ φ 59) ⧓ (φ 57 ⧓ φ 56) ⧓ φ 54 ⧓ φ 52) ⧓
            ((φ 50 ⧓ φ 39) ⧓ φ 29) ⧓ φ 11,
   ((φ 67 ⧓ φ 65) ⧓ (φ 60 ⧓ φ 58 ⧓ φ 57) ⧓ (φ 56 ⧓ φ 54) ⧓ φ 52 ⧓ φ 47) ⧓
            ((φ 43 ⧓ φ 32) ⧓ φ 22) ⧓ φ 4,
   ((φ 66 ⧓ φ 64) ⧓ (φ 59 ⧓ φ 57 ⧓ φ 56) ⧓ (φ 54 ⧓ φ 51) ⧓ φ 47) ⧓ (φ 37 ⧓ φ 15) ⧓ φ 0,
   ((φ 66 ⧓ φ 62 ⧓ φ 60) ⧓ ((φ 58 ⧓ φ 57) ⧓ φ 55 ⧓ φ 53) ⧓ φ 51 ⧓ φ 39) ⧓
            (φ 29 ⧓ φ 8) ⧓ φ 0,
   ((φ 65 ⧓ φ 61 ⧓ φ 59 ⧓ φ 58) ⧓ ((φ 56 ⧓ φ 55) ⧓ φ 52 ⧓ φ 47) ⧓ φ 42 ⧓ φ 30) ⧓
            φ 23 ⧓ φ 0,
   (((φ 64 ⧓ φ 62) ⧓ φ 60 ⧓ φ 57 ⧓ φ 56) ⧓ ((φ 54 ⧓ φ 49) ⧓ φ 45) ⧓ φ 34) ⧓ φ 13 ⧓ φ 0,
   (((φ 62 ⧓ φ 61) ⧓ (φ 58 ⧓ φ 57) ⧓ φ 55 ⧓ φ 51) ⧓ (φ 47 ⧓ φ 35) ⧓ φ 24) ⧓ φ 9,
   (((φ 61 ⧓ φ 59 ⧓ φ 57) ⧓ (φ 56 ⧓ φ 53) ⧓ φ 51) ⧓ φ 40 ⧓ φ 14) ⧓ φ 0,
   ((((φ 59 ⧓ φ 58) ⧓ φ 57 ⧓ φ 55) ⧓ (φ 52 ⧓ φ 46) ⧓ φ 41) ⧓ φ 29 ⧓ φ 5) ⧓ φ 0,
   ((((φ 58 ⧓ φ 56) ⧓ φ 54 ⧓ φ 49) ⧓ φ 44 ⧓ φ 31) ⧓ φ 23) ⧓ φ 0,
   ((((φ 56 ⧓ φ 53) ⧓ φ 49) ⧓ φ 37) ⧓ φ 12) ⧓ φ 0,
   ((((φ 51 ⧓ φ 45) ⧓ φ 39) ⧓ φ 27) ⧓ φ 3) ⧓ φ 0,
   (((φ 44 ⧓ φ 30) ⧓ φ 17) ⧓ φ 0) ⧓ φ 0,
   ((φ 38 ⧓ φ 8) ⧓ φ 0) ⧓ φ 0, ((φ 26 ⧓ φ 0) ⧓ φ 0) ⧓ φ 0, (φ 21 ⧓ φ 0) ⧓ φ 0,
   (φ 10 ⧓ φ 0) ⧓ φ 0, φ 6 ⧓ φ 0, φ 0 ⧓ φ 0, φ 0, φ 0,
   φ 0, φ 0, φ 0, φ 0, φ 0, φ 0, φ 0, φ 0,
   φ 0, φ 0, φ 0, φ 0, φ 0, φ 0, φ 0, φ 0].get

def table3 : Fin 32 → Plan :=
  [  (((φ 48 ⧓ φ 45) ⧓ φ 42 ⧓ φ 38 ⧓ φ 36) ⧓ ((φ 33 ⧓ φ 29) ⧓ φ 24) ⧓ φ 16) ⧓ φ 0 ⧓ φ 0,
   (((φ 48 ⧓ φ 45) ⧓ (φ 42 ⧓ φ 40) ⧓ φ 38 ⧓ φ 36) ⧓ ((φ 32 ⧓ φ 27) ⧓ φ 23) ⧓ φ 14) ⧓
            φ 0 ⧓ φ 0,
   (((φ 48 ⧓ φ 45) ⧓ (φ 41 ⧓ φ 40) ⧓ (φ 37 ⧓ φ 36) ⧓ φ 35) ⧓
            ((φ 30 ⧓ φ 25) ⧓ φ 20) ⧓ φ 11) ⧓ φ 0 ⧓ φ 0,
   (((φ 48 ⧓ φ 45) ⧓ (φ 41 ⧓ φ 39 ⧓ φ 38) ⧓ (φ 37 ⧓ φ 35) ⧓ φ 33) ⧓ (φ 30 ⧓ φ 18) ⧓ φ 9) ⧓
            φ 0 ⧓ φ 0,
   (((φ 47 ⧓ φ 44 ⧓ φ 42) ⧓ (φ 41 ⧓ φ 39 ⧓ φ 37) ⧓ φ 36 ⧓ φ 31) ⧓ (φ 27 ⧓ φ 15) ⧓ φ 6) ⧓
            φ 0 ⧓ φ 0,
   (((φ 47 ⧓ φ 44 ⧓ φ 42) ⧓ (φ 40 ⧓ φ 38) ⧓ φ 34 ⧓ φ 28) ⧓ (φ 24 ⧓ φ 13) ⧓ φ 4) ⧓
            φ 0 ⧓ φ 0,
   (((φ 47 ⧓ φ 43 ⧓ φ 41) ⧓ (φ 39 ⧓ φ 36) ⧓ φ 33) ⧓ φ 25 ⧓ φ 1) ⧓ φ 0 ⧓ φ 0,
   (((φ 47 ⧓ φ 42 ⧓ φ 40) ⧓ (φ 37 ⧓ φ 33) ⧓ φ 29) ⧓ φ 20 ⧓ φ 0) ⧓ φ 0 ⧓ φ 0,
   ((((φ 46 ⧓ φ 44) ⧓ φ 42 ⧓ φ 39) ⧓ (φ 35 ⧓ φ 30) ⧓ φ 25) ⧓ φ 16 ⧓ φ 0) ⧓ φ 0,
   ((((φ 45 ⧓ φ 43) ⧓ φ 40 ⧓ φ 36) ⧓ φ 33 ⧓ φ 22) ⧓ φ 13 ⧓ φ 0) ⧓ φ 0,
   ((((φ 44 ⧓ φ 42) ⧓ φ 38 ⧓ φ 33) ⧓ φ 29 ⧓ φ 18) ⧓ φ 9 ⧓ φ 0) ⧓ φ 0,
   ((((φ 43 ⧓ φ 40) ⧓ φ 37) ⧓ φ 31) ⧓ φ 16) ⧓ φ 0,
   (((φ 43 ⧓ φ 33) ⧓ φ 25) ⧓ φ 8) ⧓ φ 0, (((φ 41 ⧓ φ 30) ⧓ φ 21) ⧓ φ 3) ⧓ φ 0,
   (((φ 38 ⧓ φ 26) ⧓ φ 16) ⧓ φ 0) ⧓ φ 0, (((φ 34 ⧓ φ 22) ⧓ φ 12) ⧓ φ 0) ⧓ φ 0,
   ((φ 36 ⧓ φ 8) ⧓ φ 0) ⧓ φ 0, ((φ 29 ⧓ φ 4) ⧓ φ 0) ⧓ φ 0,
   ((φ 24 ⧓ φ 0) ⧓ φ 0) ⧓ φ 0, ((φ 19 ⧓ φ 0) ⧓ φ 0) ⧓ φ 0,
   ((φ 14 ⧓ φ 0) ⧓ φ 0) ⧓ φ 0, (φ 17 ⧓ φ 0) ⧓ φ 0, (φ 10 ⧓ φ 0) ⧓ φ 0,
   (φ 4 ⧓ φ 0) ⧓ φ 0,
   (φ 0 ⧓ φ 0) ⧓ φ 0, (φ 0 ⧓ φ 0) ⧓ φ 0, (φ 0 ⧓ φ 0) ⧓ φ 0, φ 0 ⧓ φ 0, φ 0 ⧓ φ 0,
   φ 0 ⧓ φ 0, φ 0 ⧓ φ 0, φ 0 ⧓ φ 0].get

end Plan

end ProfilePositive

open ProfilePositive ProfileMatch

noncomputable section

namespace ODERootData

variable (R : ODERootData)

def profilePhaseValueAt (r : Bool) (i : Fin 129) (j : Fin 65) (b a : ℝ) : ℝ :=
  let t := R.profileKnot j
  (1 - t) * (R.U_star * sin (b - a + R.profilePhase i) - 1) -
    sin a / sin b * R.profilePhaseG i + weight r b * (R.profileKnotValue j - t)

def profilePhaseSlopeAt (r : Bool) (i : Fin 129) (j : Fin 65) (b a : ℝ) : ℝ :=
  let t := R.profileKnot j
  let eb := (1 - cos b) / (1 + cos a)
  let kb := (eb * cos a - sin a / sin b * cos b) / sin b
  (1 - t) * (R.U_star * cos (b - a + R.profilePhase i) * (1 - eb)) -
    kb * R.profilePhaseG i + weightSlope r b * (R.profileKnotValue j - t)

theorem profilePhaseValueAt_match (r : Bool) (i : Fin 129) (j : Fin 65) (b : ℝ) :
    R.profilePhaseValueAt r i j b (e b) = R.profilePhaseValue r i j b := rfl

theorem profilePhaseSlopeAt_match (r : Bool) (i : Fin 129) (j : Fin 65) (b : ℝ) :
    R.profilePhaseSlopeAt r i j b (e b) = R.profilePhaseSlope r i j b := rfl

def profilePhaseBounds (r : Bool) (l h : ℝ) (v : Leaf) (E₀ E : ℝ × ℝ) (j : Fin 65) : Prop :=
  ∃ B M : ℝ,
    (∀ a ∈ Icc E₀.1 E₀.2, B ≤ R.profilePhaseValueAt r v.phase j (center l h v.index v.depth) a) ∧
    (∀ b ∈ cell l h v.index v.depth, ∀ a ∈ Icc E.1 E.2,
      |R.profilePhaseSlopeAt r v.phase j b a| ≤ M) ∧
    0.0001 < B - radius l h v.depth * M

def profilePhaseTable {N : ℕ} (r : Bool) (l h : ℝ) (p : Fin N → Plan)
    (pair : Fin N → Fin 64) : Prop :=
  ∀ j, ∀ v ∈ (p j).leaves 0 0, ∃ E₀ E : Fin 7 → ℝ × ℝ,
    Steps {center l h v.index v.depth} E₀ ∧ Steps (cell l h v.index v.depth) E ∧
    R.profilePhaseBounds r l h v (E₀ 6) (E 6) (pair j).castSucc ∧
    R.profilePhaseBounds r l h v (E₀ 6) (E 6) (pair j).succ

variable {r : Bool} {l h : ℝ} {v : Leaf} {N : ℕ} {p : Fin N → Plan} {pair : Fin N → Fin 64}

theorem profilePhaseTest_of_steps {j : Fin 65} {E₀ E : Fin 7 → ℝ × ℝ}
    (hlh : l ≤ h) (hs : cell l h v.index v.depth ⊆ Ioc 0 R.profileEnd)
    (h₀ : Steps {center l h v.index v.depth} E₀) (he : Steps (cell l h v.index v.depth) E)
    (hk : R.profilePhaseBounds r l h v (E₀ 6) (E 6) j) :
    R.profilePhaseTest r l h v.index v.depth v.phase j := by
  obtain ⟨B, M, hc, hd, hp⟩ := hk
  refine R.profilePhaseTest_of_bounds hlh ?_ ?_ hp
  · have hm := hs (center_mem hlh v.index v.depth)
    rw [← R.profilePhaseValueAt_match]
    exact hc _ (h₀.mem (mem_singleton _) (Ioo_subset_Icc_self (R.profileMatch_subset hm))
      (R.profileMatch_unit (mem_Icc_of_Ioc hm)) 6)
  · intro b hb
    rw [← R.profilePhaseSlopeAt_match]
    exact hd b hb _ (he.mem hb (Ioo_subset_Icc_self (R.profileMatch_subset (hs hb)))
      (R.profileMatch_unit (mem_Icc_of_Ioc (hs hb))) 6)

theorem profileCommonPhaseTest_of_table {j : Fin N}
    (htab : R.profilePhaseTable r l h p pair) (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ R.profileEnd)
    (hv : v ∈ (p j).leaves 0 0) :
    R.profileCommonPhaseTest r l h v.index v.depth v.phase (pair j) := by
  obtain ⟨E₀, E, h₀, he, ha, hb⟩ := htab j v hv
  have hs := (Plan.cell_subset hlh hv).trans (Icc_subset_Ioc hl hh)
  exact ⟨R.profilePhaseTest_of_steps hlh hs h₀ he ha, R.profilePhaseTest_of_steps hlh hs h₀ he hb⟩

end ODERootData

structure UpperProfileCommonPhaseCert (R : ODERootData) : Prop where
  table1 : R.profilePhaseTable false 0.6 1.1 Plan.table1 (Fin.castAdd 32)
  table2 : R.profilePhaseTable false 1.1 (π / 2) Plan.table2 id
  table3 : R.profilePhaseTable true (π / 2) R.profileEnd Plan.table3 (Fin.castAdd 32)

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) {b t l h : ℝ} {r : Bool}
include T S H

theorem profileCornerLHS_of_phaseLeaf {N : ℕ} {p : Fin N → Plan} {pair : Fin N → Fin 64}
    {j : Fin N} {v : Leaf} {Q : ℝ → ℝ}
    (htab : R.profilePhaseTable r l h p pair) (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ R.profileEnd)
    (hv : v ∈ (p j).leaves 0 0) (hQ : ConcaveOn ℝ (R.profileKnotCell (pair j)) Q)
    (h₀ : Q (R.profileKnot (pair j).castSucc) = R.profileKnotValue (pair j).castSucc)
    (h₁ : Q (R.profileKnot (pair j).succ) = R.profileKnotValue (pair j).succ)
    (hb : b ∈ cell l h v.index v.depth) (ht : t ∈ R.profileKnotCell (pair j)) :
    0.0001 < R.profileCornerLHS b t (R.profilePhase v.phase) - (1 - value r b t (Q t)) :=
  T.profileCornerLHS_of_commonPhase S H hlh
    ((Plan.cell_subset hlh hv).trans (Icc_subset_Ioo hl (hh.trans_lt R.profileEnd_mem.2)))
    (R.profileCommonPhaseTest_of_table htab hl hlh hh hv) hQ h₀ h₁ hb ht

theorem profileCornerLHS_of_phaseTable {N : ℕ} {p : Fin N → Plan} {pair : Fin N → Fin 64}
    {I : Set ℝ} {Q : ℝ → ℝ}
    (htab : R.profilePhaseTable r l h p pair) (hl : 0 < l) (hh : h ≤ R.profileEnd)
    (hJ : (⋃ j, R.profileKnotCell (pair j)) = I) (hQ : ConcaveOn ℝ I Q)
    (hk : ∀ j, R.profileKnot j ∈ I → Q (R.profileKnot j) = R.profileKnotValue j)
    (hb : b ∈ Icc l h) (ht : t ∈ I) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) -
      (1 - value r b t (Q t)) := by
  have hlh := hb.1.trans hb.2
  have hx := mk_mem_prod hb ht
  rw [← Plan.cover_prod p hlh hJ] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨v, hv, hb', ht'⟩ := mem_iUnion₂.mp hj
  have hs : R.profileKnotCell (pair j) ⊆ I := iUnion_subset_iff.mp hJ.subset j
  have hle := ht'.1.trans ht'.2
  exact ⟨v.phase, T.profileCornerLHS_of_phaseLeaf S H htab hl hlh hh hv
    (hQ.subset hs (convex_Icc _ _)) (hk _ (hs (left_mem_Icc.mpr hle)))
    (hk _ (hs (right_mem_Icc.mpr hle))) hb' ht'⟩

theorem profileCornerLHS_of_polyTable {p : Fin 32 → Plan}
    (htab : R.profilePhaseTable r l h p (Fin.castAdd 32)) (hl : 0 < l) (hh : h ≤ R.profileEnd)
    (hb : b ∈ Icc l h) (ht : t ∈ Icc 0 R.profileD) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) -
      (1 - value r b t (R.profilePoly t)) :=
  T.profileCornerLHS_of_phaseTable S H htab hl hh R.profileKnot_cover_poly
    R.strictConcaveOn_profilePoly.concaveOn
    (fun j hj => (R.profileKnotValue_poly ((T.profileKnot_le_d_iff j).mp hj.2)).symm) hb ht

end UpperTraceCert

namespace UpperProfileCommonPhaseCert

variable {R : ODERootData} (C : UpperProfileCommonPhaseCert R) {v : Leaf}
include C

variable (S : UpperSectorSpanCert) (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {b t : ℝ}
include S H T

theorem profileCornerLHS_table1 (hb : b ∈ Icc 0.6 1.1) (ht : t ∈ Icc 0 R.profileD) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - R.profilePoly t) := by
  simpa only [value_false] using T.profileCornerLHS_of_polyTable S H C.table1 (by norm_num)
    (by linarith only [pi_gt_three, R.profileEnd_mem.1]) hb ht

theorem profileCornerLHS_table2 {Q : ℝ → ℝ} (hQ : ConcaveOn ℝ (Icc 0 (R.rho R.p)) Q)
    (hk : ∀ j, Q (R.profileKnot j) = R.profileKnotValue j)
    (hb : b ∈ Icc 1.1 (π / 2)) (ht : t ∈ Icc 0 (R.rho R.p)) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - Q t) := by
  simpa only [value_false] using T.profileCornerLHS_of_phaseTable S H C.table2 (by norm_num)
    R.profileEnd_mem.1.le T.profileKnot_cover hQ (fun j _ => hk j) hb ht

theorem profileCornerLHS_table3 (hb : b ∈ Icc (π / 2) R.profileEnd) (ht : t ∈ Icc 0 R.profileD) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) -
      (1 - value true b t (R.profilePoly t)) :=
  T.profileCornerLHS_of_polyTable S H C.table3 pi_div_two_pos le_rfl hb ht

end UpperProfileCommonPhaseCert

end

end DelaunayDirect
