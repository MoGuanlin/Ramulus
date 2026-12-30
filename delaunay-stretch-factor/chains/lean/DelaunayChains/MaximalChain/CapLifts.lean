module

public import DelaunayChains.MaximalChain.GateSides
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped Real

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) (j : Fin n) {z : Pt}

theorem entryArg_mem (a : Side) :
    entryArg C i a ∈ Icc (entryArg C i lower) (entryArg C i upper) := by
  obtain ⟨hl, hr, _⟩ := circular_order C i
  cases a
  · exact right_mem_Icc.mpr (hl.trans hr)
  · exact left_mem_Icc.mpr (hl.trans hr)

theorem exitArg_mem (a : Side) :
    exitArg C i a ∈ Icc (exitArg C i upper) (exitArg C i lower) := by
  obtain ⟨_, _, _, hl, hr, _⟩ := circular_order C i
  cases a
  · exact left_mem_Icc.mpr (hl.trans hr)
  · exact right_mem_Icc.mpr (hl.trans hr)

theorem entry_lift_of_neg (hz : z ∈ (C.disk j.succ).circle) (hs : gateSide C j z < 0) :
    ∃ θ ∈ Ioo (entryArg C j.succ lower) (entryArg C j.succ upper),
      (C.disk j.succ).arcPoint upper θ = z := by
  let O := C.disk j.succ
  have cap : ∃ θ ∈ Icc (entryArg C j.succ lower) (entryArg C j.succ upper),
      O.arcPoint upper θ = z := by
    obtain ⟨hl, hr, _⟩ := circular_order C j.succ
    have hw := axis_width C j.succ
    have le (a) (ha : 0 ≤ Side.height a z) :=
      (gateSide_arc C j _ (Or.inr rfl) a hz ha).1.mp hs.le
    rcases le_total 0 (y z) with hy | hy
    · refine ⟨O.arcPos upper z, ⟨hl.trans ((O.arcPos_mem_iff upper hw hz).mpr hy).1, ?_⟩,
        O.arcPoint_arcPos upper hz⟩
      rw [entryArg, Fin.castSucc_succ, tag_gate]
      exact le upper hy
    · have hy' : 0 ≤ lower.height z := neg_nonneg.mpr hy
      refine ⟨-π - O.arcPos lower z, ⟨?_, le_trans ?_ hr⟩,
        (lower_lift O _).2.trans (O.arcPoint_arcPos lower hz)⟩
      · rw [entryArg, Fin.castSucc_succ, tag_gate]
        exact sub_le_sub_left (le lower hy') _
      · change -π - O.arcPos lower z ≤ -O.arcHalfAngle upper
        linarith only [((O.arcPos_mem_iff lower hw hz).mpr hy').1, O.arcHalfAngle_add]
  obtain ⟨θ, hθ, he⟩ := cap
  have ne (a) : θ ≠ entryArg C j.succ a := by
    intro ha
    rw [← he, ha, entry_point, Fin.castSucc_succ, tag_gate, gateSide_endpoint] at hs
    exact lt_irrefl _ hs
  exact ⟨θ, ⟨hθ.1.lt_of_ne (ne lower).symm, hθ.2.lt_of_ne (ne upper)⟩, he⟩

theorem exit_lift_of_pos (hz : z ∈ (C.disk j.castSucc).circle) (hs : 0 < gateSide C j z) :
    ∃ θ ∈ Ioo (exitArg C j.castSucc upper) (exitArg C j.castSucc lower),
      (C.disk j.castSucc).arcPoint upper θ = z := by
  let O := C.disk j.castSucc
  have cap : ∃ θ ∈ Icc (exitArg C j.castSucc upper) (exitArg C j.castSucc lower),
      O.arcPoint upper θ = z := by
    obtain ⟨_, _, _, hl, hr, _⟩ := circular_order C j.castSucc
    have hw := axis_width C j.castSucc
    have le (a) (ha : 0 ≤ Side.height a z) :=
      (gateSide_arc C j _ (Or.inl rfl) a hz ha).2.mp hs.le
    rcases le_total 0 (y z) with hy | hy
    · refine ⟨O.arcPos upper z, ⟨?_, ((O.arcPos_mem_iff upper hw hz).mpr hy).2.trans hr⟩,
        O.arcPoint_arcPos upper hz⟩
      rw [exitArg, tag_gate]
      exact le upper hy
    · have hy' : 0 ≤ lower.height z := neg_nonneg.mpr hy
      refine ⟨π - O.arcPos lower z, ⟨hl.trans ?_, ?_⟩,
        (lower_lift O _).1.trans (O.arcPoint_arcPos lower hz)⟩
      · change O.arcHalfAngle upper ≤ π - O.arcPos lower z
        linarith only [((O.arcPos_mem_iff lower hw hz).mpr hy').2, O.arcHalfAngle_add]
      · rw [exitArg, tag_gate]
        exact sub_le_sub_left (le lower hy') _
  obtain ⟨θ, hθ, he⟩ := cap
  have ne (a) : θ ≠ exitArg C j.castSucc a := by
    intro ha
    rw [← he, ha, exit_point, tag_gate, gateSide_endpoint] at hs
    exact lt_irrefl _ hs
  exact ⟨θ, ⟨hθ.1.lt_of_ne (ne upper).symm, hθ.2.lt_of_ne (ne lower)⟩, he⟩

end DelaunayChains.MaximalChain
