module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real Set

noncomputable section

structure ExitInterval where
  lo : ℝ
  hi : ℝ

namespace ExitInterval

def carrier (I : ExitInterval) := Icc I.lo I.hi
def point (x : ℝ) : ExitInterval := ⟨x, x⟩
def hull (I J : ExitInterval) : ExitInterval := ⟨min I.lo J.lo, max I.hi J.hi⟩
def inter (I J : ExitInterval) : ExitInterval := ⟨max I.lo J.lo, min I.hi J.hi⟩
def add (I J : ExitInterval) : ExitInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : ExitInterval) : ExitInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def clamp (I J : ExitInterval) (m : ℝ) : ExitInterval :=
  ⟨min J.lo (max I.lo m), min J.hi (max I.hi m)⟩

def mul (I J : ExitInterval) : ExitInterval :=
  let row (a : ℝ) := (point (a * J.lo)).hull (point (a * J.hi))
  (row I.lo).hull (row I.hi)

def divPos (I J : ExitInterval) : ExitInterval :=
  ⟨I.lo / (if 0 ≤ I.lo then J.hi else J.lo), I.hi / (if I.hi ≤ 0 then J.hi else J.lo)⟩

def update (m : ℝ) (Q S E C : ExitInterval) : ExitInterval :=
  let numerator := ((Q.sub (point m)).sub S).add E
  (point m).add (numerator.divPos ((point 1).add C))

def Covers (R I : ExitInterval) : Prop := R.lo ≤ I.lo ∧ I.hi ≤ R.hi

variable {I J : ExitInterval} {x y : ℝ}

theorem Covers.subset (h : I.Covers J) : J.carrier ⊆ I.carrier := Icc_subset_Icc h.1 h.2

theorem mem_point (x : ℝ) : x ∈ (point x).carrier := ⟨le_rfl, le_rfl⟩

theorem hull_covers (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) :
    uIcc x y ⊆ (I.hull J).carrier :=
  uIcc_subset_Icc ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
    ⟨(min_le_right _ _).trans hy.1, hy.2.trans (le_max_right _ _)⟩

theorem mem_inter (hx : x ∈ I.carrier) (hx' : x ∈ J.carrier) : x ∈ (I.inter J).carrier :=
  ⟨max_le hx.1 hx'.1, le_min hx.2 hx'.2⟩

theorem mem_add (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x + y ∈ (I.add J).carrier :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_sub (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x - y ∈ (I.sub J).carrier :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mem_clamp (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) (m : ℝ) :
    min y (max x m) ∈ (I.clamp J m).carrier :=
  ⟨min_le_min hy.1 (max_le_max hx.1 le_rfl), min_le_min hy.2 (max_le_max hx.2 le_rfl)⟩

theorem mem_mul (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x * y ∈ (I.mul J).carrier := by
  have line {z l r : ℝ} (hz : z ∈ Icc l r) (a : ℝ) : a * z ∈ uIcc (a * l) (a * r) := by
    rcases le_total 0 a with ha | ha
    · exact mem_uIcc_of_le (mul_le_mul_of_nonneg_left hz.1 ha) (mul_le_mul_of_nonneg_left hz.2 ha)
    · exact mem_uIcc_of_ge (mul_le_mul_of_nonpos_left hz.2 ha) (mul_le_mul_of_nonpos_left hz.1 ha)
  have row (a : ℝ) : a * y ∈ ((point (a * J.lo)).hull (point (a * J.hi))).carrier :=
    hull_covers (mem_point _) (mem_point _) (line hy a)
  apply hull_covers (row I.lo) (row I.hi)
  simpa only [mul_comm y] using line hx y

theorem mem_divPos (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) (hp : 0 < J.lo) :
    x / y ∈ (I.divPos J).carrier := by
  have h := hp.trans_le hy.1
  have hh := h.trans_le hy.2
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right hx.1 h.le)
    dsimp only [divPos]
    split
    · exact (div_le_div_iff₀ hh h).mpr (mul_le_mul_of_nonneg_left hy.2 ‹0 ≤ I.lo›)
    · exact (div_le_div_iff₀ hp h).mpr
        (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ‹¬0 ≤ I.lo›))
  · refine le_trans (div_le_div_of_nonneg_right hx.2 h.le) ?_
    dsimp only [divPos]
    split
    · exact (div_le_div_iff₀ h hh).mpr (mul_le_mul_of_nonpos_left hy.2 ‹I.hi ≤ 0›)
    · exact (div_le_div_iff₀ h hp).mpr
        (mul_le_mul_of_nonneg_left hy.1 (le_of_not_ge ‹¬I.hi ≤ 0›))

theorem mem_update {m q e z : ℝ} {Q S E C : ExitInterval}
    (hq : q ∈ Q.carrier) (hs : sin m ∈ S.carrier) (he : e ∈ E.carrier)
    (hc : cos z ∈ C.carrier) (hp : 0 < 1 + C.lo) :
    m + (q - m - sin m + e) / (1 + cos z) ∈ (update m Q S E C).carrier :=
  mem_add (mem_point m) (mem_divPos (mem_add (mem_sub (mem_sub hq (mem_point m)) hs) he)
    (mem_add (mem_point 1) hc) hp)

end ExitInterval

end

end DelaunayDirect.SignChanges
