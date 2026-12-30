import DelaunayDirect.MediumAngles.ProfileInitial
import DelaunayDirect.MediumAngles.ProfileStep

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable (M : MatchingRootBounds)

def profileKnot (i : ℕ) : ℝ := T M + i * profileStepSize

@[simp] theorem profileKnot_zero : profileKnot M 0 = T M := by simp [profileKnot]

theorem profileKnot_succ (i : ℕ) :
    profileKnot M (i + 1) = profileKnot M i + profileStepSize := by
  rw [profileKnot, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, profileKnot]

theorem profileKnot_strictMono : StrictMono (profileKnot M) :=
  fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) profileStepSize_pos) _

theorem profileCell_subset {i : ℕ} (hi : i ≤ 1534) :
    Icc (profileKnot M i) (profileKnot M i + profileStepSize) ⊆ Icc (T M) 1.05 := by
  have hm := (profileKnot_strictMono M).monotone
  rw [← profileKnot_succ]
  refine Icc_subset_Icc ((profileKnot_zero M).symm.le.trans (hm (Nat.zero_le i)))
    ((hm (Nat.succ_le_succ hi)).trans ?_)
  norm_num [profileKnot, profileStepSize]
  linarith only [(T_initial_bounds M).2]

def profileKnotLo (i : ℕ) : ℕ :=
  let piLo := 31415926535897932 * 2 ^ 44 / 10 ^ 16
  let aHi := (7390851332151606 * 2 ^ 44 + (10 ^ 16 - 1)) / 10 ^ 16 + 1
  piLo / 2 - aHi + i * (2 ^ 44 / 8192)

def profileKnotHi (i : ℕ) : ℕ :=
  let piHi := (31415926535897932 * 2 ^ 44 + (10 ^ 16 - 1)) / 10 ^ 16 + 1
  let aLo := 7390851332151606 * 2 ^ 44 / 10 ^ 16
  (piHi + 1) / 2 - aLo + i * (2 ^ 44 / 8192)

theorem profileKnot_bounds (i : ℕ) :
    profileKnot M i ∈ Icc (profileKnotLo i / (2 : ℝ) ^ 44) (profileKnotHi i / (2 : ℝ) ^ 44) := by
  obtain ⟨hl, hu⟩ := T_initial_bounds M
  norm_num [profileKnotLo, profileKnotHi, profileKnot, profileStepSize]
  constructor <;> linarith only [hl, hu]

theorem profileCell_grid_bounds (i : ℕ) :
    Icc (profileKnot M i) (profileKnot M i + profileStepSize) ⊆
      Icc (profileKnotLo i / (2 : ℝ) ^ 44) (profileKnotHi (i + 1) / (2 : ℝ) ^ 44) := by
  rw [← profileKnot_succ]
  exact Icc_subset_Icc (profileKnot_bounds M i).1 (profileKnot_bounds M (i + 1)).2

theorem gridLo_lt_gridHi : gridLo < gridHi := by norm_num [gridLo, gridHi]

theorem grid_offset_bounds_of_mem {r : ℝ}
    (hr : r ∈ Icc (profileKnotLo 1534 / (2 : ℝ) ^ 44) (profileKnotHi 1534 / (2 : ℝ) ^ 44)) :
    gridLo - r ∈ Ioo 0.000074647 0.000074648 ∧
    gridHi - r ∈ Ioo 0.000075347 0.000075348 := by
  norm_num [gridLo, gridHi, profileKnotLo, profileKnotHi] at hr ⊢
  constructor <;> constructor <;> linarith only [hr.1, hr.2]

theorem gridLo_offset_bounds :
    gridLo - profileKnot M 1534 ∈ Ioo 0.000074647 0.000074648 :=
  (grid_offset_bounds_of_mem (profileKnot_bounds M 1534)).1

theorem gridHi_offset_bounds :
    gridHi - profileKnot M 1534 ∈ Ioo 0.000075347 0.000075348 :=
  (grid_offset_bounds_of_mem (profileKnot_bounds M 1534)).2

theorem gridHull_subset_profileCell :
    Icc gridLo gridHi ⊆ Ioo (profileKnot M 1534) (profileKnot M 1535) := by
  refine Icc_subset_Ioo (sub_pos.mp (lt_trans (by norm_num) (gridLo_offset_bounds M).1)) ?_
  rw [profileKnot_succ M 1534, ← sub_lt_iff_lt_add']
  exact (gridHi_offset_bounds M).2.trans (by norm_num [profileStepSize])

theorem gridHull_cell_iff {x : ℝ} (hx : x ∈ Icc gridLo gridHi) (i : ℕ) :
    x ∈ Icc (profileKnot M i) (profileKnot M (i + 1)) ↔ i = 1534 := by
  have h := gridHull_subset_profileCell M hx
  have hm := profileKnot_strictMono M
  constructor
  · intro hi
    exact le_antisymm (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hi.1.trans_lt h.2)))
      (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (h.1.trans_le hi.2)))
  · rintro rfl
    exact Ioo_subset_Icc_self h

theorem gridHull_offset {x : ℝ} (hx : x ∈ Icc gridLo gridHi) :
    profileStepOffset (profileKnot M 1534) x = x - profileKnot M 1534 := by
  have hm := (gridHull_cell_iff M hx 1534).mpr rfl
  rw [profileKnot_succ M 1534] at hm
  exact eq_sub_of_add_eq' (add_profileStepOffset_of_mem hm)

structure ProfileGridRow where
  wl : ℝ
  wu : ℝ
  fl : ℝ
  fu : ℝ
  ql : ℝ
  qu : ℝ

variable {M} (P : ProfileBounds M) {i : ℕ} {bl bu zl zu : ℝ}

local notation "V" => M.V_fam M.C_circ

namespace ProfileGridRow

def values (a : ProfileGridRow) := Icc a.wl a.wu

def valueRange (a : ProfileGridRow) (d : ℝ) :=
  Icc (a.wl + d * (a.fl + d * a.ql / 2)) (a.wu + d * (a.fu + d * a.qu / 2))

structure Bounds (a : ProfileGridRow) (M : MatchingRootBounds) (i : ℕ) (B D : Set ℝ) : Prop where
  anchor : ∀ w ∈ a.values,
    let r := profileKnot M i
    let A := Q₁ M r
    let s := M.C_circ * sin r
    ∀ p, IsProfileRoot A s w p →
      -profileF A s w p ∈ Icc a.fl a.fu ∧ 2 * arctan p ∈ B
  cell : ProfileStepBounds M (profileKnot M i) a.wl a.wu univ (Icc a.ql a.qu) D

def Encloses (a : ProfileGridRow) (M : MatchingRootBounds) (x d bl bu zl zu : ℝ) : Prop :=
  M.V_fam M.C_circ x ∈ a.valueRange d ∧
  deriv (M.V_fam M.C_circ) x ∈ Icc (a.fl + d * a.ql) (a.fu + d * a.qu) ∧
  beta M x ∈ Icc (bl + d * zl) (bu + d * zu)

namespace Bounds

variable {a : ProfileGridRow} {B D : Set ℝ} (hi : i ≤ 1534)
  (hw : M.V_fam M.C_circ (profileKnot M i) ∈ a.values)

include hi hw

theorem anchor_mem (h : a.Bounds M i B D) :
    deriv V (profileKnot M i) ∈ Icc a.fl a.fu ∧ beta M (profileKnot M i) ∈ B := by
  have hr := profileCell_subset M hi
    (left_mem_Icc.mpr (le_add_of_nonneg_right profileStepSize_pos.le))
  obtain ⟨hp, hf, _, _⟩ := initialProfile_jet M hr
  rw [hf.deriv, beta_eq_two_arctan M (interior_subset (initialProfile_mem_interior M hr))]
  exact h.anchor _ hw _ hp

include P

theorem next_knot (h : a.Bounds M i B D) :
    V (profileKnot M (i + 1)) ∈ a.valueRange profileStepSize := by
  rw [profileKnot_succ]
  exact h.cell.next_knot P (profileCell_subset M hi) hw (h.anchor_mem hi hw).1

theorem eval (h : a.Bounds M i (Icc bl bu) (Icc zl zu)) {d : ℝ}
    (hd : d ∈ Icc 0 profileStepSize) :
    a.Encloses M (profileKnot M i + d) d bl bu zl zu := by
  obtain ⟨hf, hb⟩ := h.anchor_mem hi hw
  exact h.cell.eval P (profileCell_subset M hi) hw hf hb hd

end Bounds

end ProfileGridRow

variable {rows : ℕ → ProfileGridRow}
  (h₀ : Icc 0.073399826689 0.073399826691 ⊆ (rows 0).values)
  (hs : ∀ j < 1534, (rows j).Bounds M j univ univ ∧
    (rows j).valueRange profileStepSize ⊆ (rows (j + 1)).values)

include P h₀ hs

theorem profileGrid_value_mem (hi : i ≤ 1534) :
    V (profileKnot M i) ∈ (rows i).values := by
  induction i with
  | zero =>
    rw [profileKnot_zero]
    exact h₀ (Ioo_subset_Icc_self (V_T_bounds M))
  | succ j ih =>
    obtain ⟨hb, hnext⟩ := hs j hi
    have hj := Nat.le_of_succ_le hi
    exact hnext (hb.next_knot P hj (ih hj))

variable (he : (rows 1534).Bounds M 1534 (Icc bl bu) (Icc zl zu))

include he

theorem profileGrid_eval {x : ℝ} (hx : x ∈ Icc gridLo gridHi) :
    (rows 1534).Encloses M x (x - profileKnot M 1534) bl bu zl zu := by
  have hd := profileStepOffset_mem (profileKnot M 1534) x
  rw [gridHull_offset M hx] at hd
  have hw := profileGrid_value_mem P h₀ hs (le_refl 1534)
  have h := he.eval P (le_refl 1534) hw hd
  rw [add_sub_cancel] at h
  exact h

theorem profileGrid_endpoints :
    (rows 1534).Encloses M gridLo (gridLo - profileKnot M 1534) bl bu zl zu ∧
    (rows 1534).Encloses M gridHi (gridHi - profileKnot M 1534) bl bu zl zu :=
  ⟨profileGrid_eval P h₀ hs he (left_mem_Icc.mpr gridLo_lt_gridHi.le),
    profileGrid_eval P h₀ hs he (right_mem_Icc.mpr gridLo_lt_gridHi.le)⟩

theorem profileGrid_angle_bounds (hz : zu ≤ 0) :
    bl + 0.000074648 * zl ≤ beta M gridLo ∧
    beta M gridHi ≤ bu + 0.000075347 * zu := by
  obtain ⟨⟨_, _, hl⟩, _, _, hu⟩ := profileGrid_endpoints P h₀ hs he
  have hw := profileGrid_value_mem P h₀ hs (le_refl 1534)
  have hd := (he.cell.rates P (profileCell_subset M (le_refl 1534)) hw
    (left_mem_Icc.mpr (le_add_of_nonneg_right profileStepSize_pos.le))).2.2
  have hzl := hd.1.trans (hd.2.trans hz)
  have hleft := mul_le_mul_of_nonpos_right (gridLo_offset_bounds M).2.le hzl
  have hright := mul_le_mul_of_nonpos_right (gridHi_offset_bounds M).1.le hz
  exact ⟨(add_le_add_right hleft bl).trans hl.1, hu.2.trans (add_le_add_right hright bu)⟩

theorem crossingSigns_of_profileGrid (hz : zu ≤ 0)
    (hl : 0.8317111935797361 ≤ bl + 0.000074648 * zl)
    (hu : bu + 0.000075347 * zu ≤ 0.8317111935797359) : CrossingSigns M := by
  obtain ⟨hl', hu'⟩ := profileGrid_angle_bounds P h₀ hs he hz
  obtain ⟨ht, ht'⟩ := T_initial_bounds M
  exact ⟨ht'.trans_le (hl.trans hl'), (hu'.trans hu).trans_lt ht⟩

end

end DelaunayDirect.MediumAngles
