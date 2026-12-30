module

public import DelaunayChains.MaximalChain.Wedge
public import DelaunayChains.MaximalChain.RadialCircle

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ}

theorem UpperWedge.lower_ne {C : DiskChain (n + 1)} {j : Fin n} (h : UpperWedge C j) :
    C.pos (.gate j.castSucc lower) ≠ C.pos (.gate j.succ lower) := by
  intro he
  apply h.lower_pos.ne'
  rw [C.rail_eq_zero_iff, Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate]
  exact he

structure AdjacentWedges (C : DiskChain (n + 2)) (j : Fin n) : Prop where
  left : UpperWedge C j.castSucc
  right : UpperWedge C j.succ

theorem adjacentWedges_iff (C : DiskChain (n + 2)) (j : Fin n) :
    AdjacentWedges C j ↔
      C.rail j.castSucc.succ.castSucc upper = 0 ∧ C.rail j.castSucc.succ.succ upper = 0 := by
  constructor
  · intro h
    exact ⟨(upperWedge_iff C j.castSucc).mp h.left, (upperWedge_iff C j.succ).mp h.right⟩
  · rintro ⟨hl, hr⟩
    exact ⟨(upperWedge_iff C j.castSucc).mpr hl, (upperWedge_iff C j.succ).mpr hr⟩

theorem adjacentWedges_of_zeros {m : ℕ} (C : DiskChain m) (k : Fin m)
    (hl : C.rail k.castSucc upper = 0) (hr : C.rail k.succ upper = 0) :
    ∃ (n : ℕ) (e : m = n + 2) (j : Fin n),
      Fin.cast e k = j.castSucc.succ ∧ AdjacentWedges (e ▸ C) j := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m =>
    cases k using Fin.cases with
    | zero => exact ((terminal_rails_pos C upper).1.ne' hl).elim
    | succ k =>
      cases m with
      | zero => exact Fin.elim0 k
      | succ n =>
        cases k using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.succ_last] at hr
          exact ((terminal_rails_pos C upper).2.ne' hr).elim
        | cast j => exact ⟨n, rfl, j, rfl, (adjacentWedges_iff C j).mpr ⟨hl, hr⟩⟩

namespace AdjacentWedges

variable (C : DiskChain (n + 2)) (j : Fin n)

def A : Pt := C.pos (.gate j.castSucc.succ upper)
def B : Pt := C.pos (.gate j.castSucc.succ lower)

def leftB : Pt := C.pos (.gate j.castSucc.castSucc lower)

def rightB : Pt := C.pos (.gate j.succ.succ lower)

theorem start_eq_g : ‖B C j - A C j‖ = C.g j.castSucc.succ.castSucc.succ := by
  rw [DiskChain.g, tag_gate, tag_gate, dist_eq_norm']
  rfl

variable {C j} (h : AdjacentWedges C j)
include h

theorem left_tip : C.pos (.gate j.castSucc.castSucc upper) = A C j := h.left

theorem right_tip : C.pos (.gate j.succ.succ upper) = A C j := Eq.symm h.right

theorem lower_pos :
    0 < C.rail j.castSucc.succ.castSucc lower ∧ 0 < C.rail j.castSucc.succ.succ lower :=
  ⟨h.left.lower_pos, h.right.lower_pos⟩

theorem leftTriple :
    RadialTriple (C.disk j.castSucc.succ.castSucc) (A C j) (leftB C j) (B C j) := by
  have hf := isChord_of_incident C _ j.castSucc.castSucc (Or.inr rfl)
  rw [h.left_tip] at hf
  exact .of_chords hf (isChord_of_incident C _ j.castSucc.succ (Or.inl rfl)) h.left.lower_ne

theorem rightTriple :
    RadialTriple (C.disk j.castSucc.succ.succ) (A C j) (rightB C j) (B C j) := by
  have hf := isChord_of_incident C _ j.succ.succ (Or.inl rfl)
  rw [h.right_tip] at hf
  exact .of_chords hf (isChord_of_incident C _ j.castSucc.succ (Or.inr rfl)) h.right.lower_ne.symm

theorem noncollinear :
    ¬ Collinear ℝ ({A C j, leftB C j, B C j} : Set Pt) ∧
    ¬ Collinear ℝ ({A C j, B C j, rightB C j} : Set Pt) := by
  rw [Set.pair_comm (B C j) (rightB C j)]
  exact ⟨h.leftTriple.noncollinear, h.rightTriple.noncollinear⟩

theorem eventually_redrawn :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖, 0 < t ∧ dist (A C j) (radialPoint (A C j) (B C j) t) = t ∧
      RadialTriple (h.leftTriple.disk t) (A C j) (leftB C j) (radialPoint (A C j) (B C j) t) ∧
      RadialTriple (h.rightTriple.disk t) (A C j) (rightB C j) (radialPoint (A C j) (B C j) t) := by
  filter_upwards [h.leftTriple.eventually_redraw] with t ht
  refine ⟨ht.1, ?_, ht.2, h.rightTriple.redraw ht.1.ne'⟩
  rw [dist_radialPoint h.leftTriple.tip_ne_moving, abs_of_pos ht.1]

end AdjacentWedges
end DelaunayChains.MaximalChain
