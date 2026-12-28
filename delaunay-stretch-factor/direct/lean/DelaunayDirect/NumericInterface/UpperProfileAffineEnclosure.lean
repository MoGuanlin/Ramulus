module

public import DelaunayDirect.NumericInterface.UpperProfileAffineContact
public import DelaunayDirect.NumericInterface.UpperProfileAffineSubdivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace ProfileBernstein

theorem displacement_mul_mem {s h : ℝ} (hs : s ∈ Icc 0 h) (v : ℝ) :
    s * v ∈ Icc (min 0 (h * v)) (max 0 (h * v)) := by
  rcases le_total 0 v with hv | hv
  · exact mem_uIcc_of_le (mul_nonneg hs.1 hv) (mul_le_mul_of_nonneg_right hs.2 hv)
  · exact mem_uIcc_of_ge (mul_le_mul_of_nonpos_right hs.2 hv)
      (mul_nonpos_of_nonneg_of_nonpos hs.1 hv)

def lowerRow (h : ℝ) (a m : Fin 8 → ℝ) (j : Fin 8) : ℝ :=
  a j + min 0 (h * m j)

end ProfileBernstein

namespace ODERootData

open ProfileBernstein ProfileMatch

variable (R : ODERootData) {i n : ℕ} {δ u t : ℝ}

theorem profileAffineNode_mem (hi : i ≤ 32768) :
    R.profileAffineNode i ∈ Icc 0 R.profileAffineWidth := by
  rw [← R.profileAffineNode_zero, ← R.profileAffineNode_last]
  exact ⟨R.strictMono_profileAffineNode.monotone (Nat.zero_le _),
    R.strictMono_profileAffineNode.monotone hi⟩

theorem profileAffineCell_subset (hi : i < 32768) :
    R.profileAffineCell i ⊆ Icc 0 R.profileAffineWidth :=
  Icc_subset_Icc (R.profileAffineNode_mem hi.le).1 (R.profileAffineNode_mem hi).2

theorem mem_profileAffineCell_iff_sub_mem :
    δ ∈ R.profileAffineCell i ↔ δ - R.profileAffineNode i ∈ Icc 0 R.profileAffineStep := by
  rw [profileAffineCell, R.profileAffineNode_succ, mem_Icc, mem_Icc, sub_nonneg, sub_le_iff_le_add']

theorem exists_profileAffineRow_eq_of_lt (hi : i < 32768)
    (hδ : δ ∈ Ioc (R.profileAffineNode i) (R.profileAffineNode (i + 1))) (j : Fin 8) :
    ∃ x ∈ Ioo (R.profileAffineNode i) δ, R.profileAffineRow δ j =
      R.profileAffineRow (R.profileAffineNode i) j +
        (δ - R.profileAffineNode i) * R.profileAffineRowSlope x j := by
  have hs : Icc (R.profileAffineNode i) δ ⊆ Icc 0 R.profileAffineWidth :=
    (Icc_subset_Icc_right hδ.2).trans (R.profileAffineCell_subset hi)
  have hd (x : ℝ) (hx : x ∈ Icc (R.profileAffineNode i) δ) :=
    R.hasDerivAt_profileAffineRow (hs hx) j
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun y => R.profileAffineRow y j)
    (fun y => R.profileAffineRowSlope y j) hδ.1
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  rw [eq_div_iff (sub_pos.mpr hδ.1).ne', mul_comm] at he
  exact ⟨x, hx, sub_eq_iff_eq_add'.mp he.symm⟩

theorem exists_profileAffineRow_eq (hi : i < 32768) (hδ : δ ∈ R.profileAffineCell i)
    (j : Fin 8) :
    ∃ x ∈ Icc (R.profileAffineNode i) δ, R.profileAffineRow δ j =
      R.profileAffineRow (R.profileAffineNode i) j +
        (δ - R.profileAffineNode i) * R.profileAffineRowSlope x j := by
  rcases hδ.1.eq_or_lt with h | h
  · subst δ
    exact ⟨_, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨x, hx, he⟩ := R.exists_profileAffineRow_eq_of_lt hi ⟨h, hδ.2⟩ j
  exact ⟨x, Ioo_subset_Icc_self hx, he⟩

variable {a b m M : Fin 8 → ℝ}

theorem profileAffineRow_lower (hi : i < 32768)
    (ha : a ≤ R.profileAffineRow (R.profileAffineNode i))
    (hm : ∀ x ∈ R.profileAffineCell i, m ≤ R.profileAffineRowSlope x)
    (hδ : δ ∈ R.profileAffineCell i) :
    lowerRow R.profileAffineStep a m ≤ R.profileAffineRow δ := by
  have hs := R.mem_profileAffineCell_iff_sub_mem.mp hδ
  intro j
  obtain ⟨x, hx, he⟩ := R.exists_profileAffineRow_eq hi hδ j
  have hv := hm x ⟨hx.1, hx.2.trans hδ.2⟩ j
  rw [he]
  exact add_le_add (ha j) ((displacement_mul_mem hs (m j)).1.trans
    (mul_le_mul_of_nonneg_left hv hs.1))

theorem profileAffineF_pos_of_cell (hi : i < 32768)
    (ha : a ≤ R.profileAffineRow (R.profileAffineNode i))
    (hm : ∀ x ∈ R.profileAffineCell i, m ≤ R.profileAffineRowSlope x)
    (hc : Cover (fun N => ∀ j, 0 < N (lowerRow R.profileAffineStep a m) j) n LinearMap.id)
    (hδ : δ ∈ R.profileAffineCell i) (ht : t ∈ Icc 0 R.profileD) :
    0 < R.profileAffineF δ t :=
  R.profileAffineF_pos_of_cover (hc.mono_row (R.profileAffineRow_lower hi ha hm hδ)) ht

end ODERootData

end DelaunayDirect
