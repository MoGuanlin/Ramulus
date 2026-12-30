module

public import DelaunayChains.MaximalChain.WeakChain

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

namespace IsChord

variable {A B : Disk} {a b : Pt} (ha : IsChord A a b) (hb : IsChord B a b)
  (hx : x A.center = x B.center)
include ha hb hx

theorem offset_eq_of_centerX_eq : chordOffset A a b = chordOffset B a b := by
  apply mul_right_cancel₀ ha.normal_x_pos.ne'
  change x (chordOffset A a b • chordNormal a b) = x (chordOffset B a b • chordNormal a b)
  rw [← ha.center_sub_midpoint, ← hb.center_sub_midpoint]
  exact congrArg (· - x (midpoint ℝ a b)) hx

theorem center_eq_of_centerX_eq : A.center = B.center := by
  apply sub_left_injective (b := midpoint ℝ a b)
  simp only [ha.center_sub_midpoint, hb.center_sub_midpoint, ha.offset_eq_of_centerX_eq hb hx]

theorem disk_eq_of_centerX_eq : A = B := by
  have hc := ha.center_eq_of_centerX_eq hb hx
  have hr : A.radius = B.radius := by
    rw [← (A.mem_circle a).mp ha.upper_on, ← (B.mem_circle a).mp hb.upper_on, hc]
  cases A
  cases B
  rw [Disk.mk.injEq]
  exact ⟨hc, hr⟩

end IsChord

variable {n : ℕ} {D : GateData n} {O : Fin (n + 1) → Disk} (j : Fin n)

theorem IsWeakChain.disk_eq_of_centerX_eq (h : IsWeakChain D O)
    (hx : x (O j.castSucc).center = x (O j.succ).center) : O j.castSucc = O j.succ :=
  (h.isChord _ j (Or.inl rfl)).disk_eq_of_centerX_eq (h.isChord _ j (Or.inr rfl)) hx

theorem IsWeakChain.ordered_join (h : IsWeakChain D O) (he : O j.castSucc = O j.succ)
    (s : Side) :
    (O j.castSucc).arcPos s (D.pos (tag j.castSucc.castSucc s)) ≤
      (O j.castSucc).arcPos s (D.pos (tag j.succ.succ s)) := by
  have hr := h.ordered j.succ s
  rw [← he, Fin.castSucc_succ] at hr
  exact (h.ordered j.castSucc s).trans hr

theorem GateData.rail_add_of_disk_eq (D : GateData n) (he : O j.castSucc = O j.succ) (s : Side) :
    D.rail O j.castSucc s + D.rail O j.succ s =
      arcFromLeft (O j.castSucc) s (D.pos (tag j.succ.succ s)) -
        arcFromLeft (O j.castSucc) s (D.pos (tag j.castSucc.castSucc s)) := by
  rw [D.rail_eq_sub, D.rail_eq_sub, ← he, Fin.castSucc_succ, sub_add_sub_cancel']

end DelaunayChains.MaximalChain
