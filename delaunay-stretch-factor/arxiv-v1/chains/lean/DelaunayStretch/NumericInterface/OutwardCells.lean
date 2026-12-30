module

public import DelaunayStretch.NumericInterface.OutwardPlans
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration.OutwardSplit
open Set

abbrev Test := ℝ → ℝ → ℝ → ℝ → ℤ → Prop

def All (test : Test) : OutwardSplit → ℝ → ℝ → ℝ → ℝ → Prop
  | leaf n, p, q, a, b => test p q a b n
  | visit l r, p, q, a, b =>
    l.All test p ((p + q) / 2) a b ∧ r.All test ((p + q) / 2) q a b
  | width l r, p, q, a, b =>
    l.All test p q a ((a + b) / 2) ∧ r.All test p q ((a + b) / 2) b

def Covered (test : Test) (x w p q a b : ℝ) : Prop :=
  ∃ u v c d n, Icc u v ⊆ Icc p q ∧ Icc c d ⊆ Icc a b ∧
    x ∈ Icc u v ∧ w ∈ Icc c d ∧ test u v c d n

variable {test : Test} {x w p q a b : ℝ}

theorem Covered.mono {p' q' a' b' : ℝ} (h : Covered test x w p q a b)
    (hv : Icc p q ⊆ Icc p' q') (hw : Icc a b ⊆ Icc a' b') :
    Covered test x w p' q' a' b' := by
  obtain ⟨u, v, c, d, n, hs, ht, hcell⟩ := h
  exact ⟨u, v, c, d, n, hs.trans hv, ht.trans hw, hcell⟩

theorem All.exists_cell {tree : OutwardSplit} (h : tree.All test p q a b)
    (hx : x ∈ Icc p q) (hw : w ∈ Icc a b) : Covered test x w p q a b := by
  induction tree generalizing p q a b with
  | leaf n => exact ⟨p, q, a, b, n, Subset.rfl, Subset.rfl, hx, hw, h⟩
  | visit l r ihl ihr =>
    have hpq := hx.1.trans hx.2
    rcases Icc_subset_Icc_union_Icc (b := (p + q) / 2) hx with hl | hr
    · exact (ihl h.1 hl hw).mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
    · exact (ihr h.2 hr hw).mono (Icc_subset_Icc (by linarith) le_rfl) Subset.rfl
  | width l r ihl ihr =>
    have hab := hw.1.trans hw.2
    rcases Icc_subset_Icc_union_Icc (b := (a + b) / 2) hw with hl | hr
    · exact (ihl h.1 hx hl).mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith))
    · exact (ihr h.2 hx hr).mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)

def Row.All (row : Row) (test : Test) (p q : ℝ) : Prop :=
  row.lower.All test p q 0.077 0.6816 ∧
  row.middle.elim True (fun t => t.All test p q 0.6816 0.6842) ∧
  row.upper.All test p q 0.6842 1.4566

theorem Row.All.exists_cell {row : Row} (h : row.All test p q)
    (hx : x ∈ Icc p q) (hw : w ∈ Icc (0.077 : ℝ) 1.4566)
    (hout : row.middle = none → w ∉ Icc (0.6816 : ℝ) 0.6842) :
    Covered test x w p q 0.077 1.4566 := by
  obtain ⟨hl, hm, hr⟩ := h
  rcases Icc_subset_Icc_union_Icc (b := 0.6816) hw with hw' | hw'
  · exact (hl.exists_cell hx hw').mono Subset.rfl (Icc_subset_Icc le_rfl (by norm_num))
  rcases Icc_subset_Icc_union_Icc (b := 0.6842) hw' with hw'' | hw''
  · cases e : row.middle with
    | none => exact (hout e hw'').elim
    | some t =>
      rw [e] at hm
      change t.All test p q 0.6816 0.6842 at hm
      exact (hm.exists_cell hx hw'').mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact (hr.exists_cell hx hw'').mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)

def LineChecks (test : Test) : Prop := lineRow.All test (-1) (-0.42)
def PolyChecks (test : Test) : Prop := polyRow.All test (-0.42) 0.5
def AnalyticChecks (test : Test) : Prop :=
  leftRow.All test (-0.81) (-0.2855) ∧ contactRow.All test (-0.2855) (-0.2823) ∧
  rightRow.All test (-0.2823) 0.31

theorem LineChecks.exists_cell (h : LineChecks test) (hx : x ∈ Icc (-1 : ℝ) (-0.42))
    (hw : w ∈ Icc (0.077 : ℝ) 1.4566) :
    Covered test x w (-1) (-0.42) 0.077 1.4566 :=
  Row.All.exists_cell h hx hw (by simp [lineRow])

theorem PolyChecks.exists_cell (h : PolyChecks test) (hx : x ∈ Icc (-0.42 : ℝ) 0.5)
    (hw : w ∈ Icc (0.077 : ℝ) 1.4566) :
    Covered test x w (-0.42) 0.5 0.077 1.4566 :=
  Row.All.exists_cell h hx hw (by simp [polyRow])

theorem AnalyticChecks.exists_cell (h : AnalyticChecks test) (hx : x ∈ Icc (-0.81 : ℝ) 0.31)
    (hw : w ∈ Icc (0.077 : ℝ) 1.4566)
    (hout : x ∈ Icc (-0.2855 : ℝ) (-0.2823) → w ∉ Icc (0.6816 : ℝ) 0.6842) :
    Covered test x w (-0.81) 0.31 0.077 1.4566 := by
  obtain ⟨hl, hm, hr⟩ := h
  rcases Icc_subset_Icc_union_Icc (b := -0.2855) hx with hx' | hx'
  · exact (hl.exists_cell hx' hw (by simp [leftRow])).mono
      (Icc_subset_Icc le_rfl (by norm_num)) Subset.rfl
  rcases Icc_subset_Icc_union_Icc (b := -0.2823) hx' with hx'' | hx''
  · exact (hm.exists_cell hx'' hw (fun _ => hout hx'')).mono
      (Icc_subset_Icc (by norm_num) (by norm_num)) Subset.rfl
  · exact (hr.exists_cell hx'' hw (by simp [rightRow])).mono
      (Icc_subset_Icc (by norm_num) le_rfl) Subset.rfl

end DelaunayStretch.Calibration.OutwardSplit
