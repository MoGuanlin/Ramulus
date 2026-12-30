module

public import DelaunayChains.MaximalChain.ClockwiseMotion
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped Real

variable {n m : ℕ} {p q : Fin (n + 2)}

theorem cap_lifts_order {C : DiskChain n} {i : Fin (n + 1)} {l u : ℝ}
    (hl : l ∈ Icc (entryArg C i lower) (entryArg C i upper))
    (hu : u ∈ Icc (exitArg C i upper) (exitArg C i lower)) :
    l ≤ u ∧ u ≤ l + 2 * π := by
  obtain ⟨_, _, ha, _, _, hb⟩ := circular_order C i
  exact ⟨hl.2.trans (ha.trans hu.1), hu.2.trans (hb.trans (add_le_add hl.1 le_rfl))⟩

def railSweep (C : DiskChain n) (i : Fin (n + 1)) (s t : Side) : Side → ℝ
  | upper => exitArg C i t - entryArg C i s
  | lower => entryArg C i s + 2 * π - exitArg C i t

theorem railSweep_nonneg (C : DiskChain n) (i : Fin (n + 1)) (s t a : Side) :
    0 ≤ railSweep C i s t a := by
  obtain ⟨ha, hb⟩ := cap_lifts_order (entryArg_mem C i s) (exitArg_mem C i t)
  cases a
  · exact sub_nonneg.mpr ha
  · exact sub_nonneg.mpr hb

theorem rail_eq_radius_mul_railSweep (C : DiskChain n) (i : Fin (n + 1)) (a : Side) :
    C.rail i a = (C.disk i).radius * railSweep C i a a a := by
  cases a
  · rfl
  · rw [DiskChain.rail, railSweep, entryArg, exitArg]
    ring

theorem railSweep_length (C : DiskChain n) (i : Fin (n + 1)) (s t a : Side) :
    (C.disk i).radius * railSweep C i s t a =
      (C.disk i).radius * |entryArg C i s - entryArg C i a| + C.rail i a +
      (C.disk i).radius * |exitArg C i a - exitArg C i t| := by
  have hl := entryArg_mem C i s
  have hu := exitArg_mem C i t
  rw [rail_eq_radius_mul_railSweep]
  cases a
  · rw [abs_of_nonpos (sub_nonpos.mpr hl.2), abs_of_nonpos (sub_nonpos.mpr hu.1),
      railSweep, railSweep]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hu.2),
      railSweep, railSweep]
    ring

def entrySide (i : Fin (m + 1)) (s a : Side) : Side := if i = 0 then s else a
def exitSide (i : Fin (m + 1)) (t a : Side) : Side := if i = Fin.last m then t else a

namespace StripSize

variable (r : StripSize p q m) (s t : Side) (i : Fin (m + 1)) (a : Side)

theorem liftTag_entry :
    r.liftTag s t (tag i.castSucc a) = tag (r.disk i).castSucc (entrySide i s a) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, tag_zero, liftTag, ← r.column_castSucc, Fin.castSucc_zero,
      r.column_zero, entrySide, ite_eq_left rfl]
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate, liftTag, r.disk_succ, Fin.castSucc_succ,
      tag_gate, entrySide, ite_eq_right (Fin.succ_ne_zero j)]

theorem liftTag_exit :
    r.liftTag s t (tag i.succ a) = tag (r.disk i).succ (exitSide i t a) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, tag_last, liftTag, ← r.column_succ, Fin.succ_last, r.column_last,
      exitSide, ite_eq_left rfl]
  | cast j =>
    rw [tag_gate, liftTag, r.disk_castSucc, tag_gate, exitSide,
      ite_eq_right (Fin.castSucc_ne_last j)]

end StripSize

namespace InteriorStripMin

variable {C : DiskChain n} {s t : Side} {v : Fin (n + 2) → Pt}
  (h : InteriorStripMin p q C s t v) (hk : 2 ≤ q.val - p.val) (r : StripSize p q m)

theorem aligned_advance (i : Fin (m + 1)) (a : Side) :
    (h.alignedDisk hk r i).arcPos a (h.alignedPos hk r (tag i.succ a)) -
      (h.alignedDisk hk r i).arcPos a (h.alignedPos hk r (tag i.castSucc a)) =
      railSweep C (r.disk i) (entrySide i s a) (exitSide i t a) a := by
  obtain ⟨l, hl, el, sl⟩ := h.aligned_entry_lift hk r i
  obtain ⟨u, hu, eu, tu⟩ := h.aligned_exit_lift hk r i
  let D := h.alignedDisk hk r i
  have hw := h.aligned_axis_width hk r i
  have move (θ : ℝ) : h.motion hk ((C.disk (r.disk i)).arcPoint upper θ) =
      D.arcPoint upper (-D.arcHalfAngle upper + (θ - l)) :=
    directAlign_arcPoint (h.straight hk).1 (v p) (C.disk (r.disk i))
      (l := l) (a := -D.arcHalfAngle upper) el θ
  obtain ⟨hlu, hul⟩ := cap_lifts_order hl hu
  have span := clockwise_axis_sweep D hw (δ := u - l)
    ⟨sub_nonneg.mpr hlu, sub_le_iff_le_add'.mpr hul⟩ ((move u).symm.trans eu)
  let E (b : Side) := entryArg C (r.disk i) (entrySide i s b)
  let F (b : Side) := exitArg C (r.disk i) (exitSide i t b)
  have left : l ≤ E upper ∧ E lower ≤ l := by
    by_cases hi : i = 0
    · simp only [E, entrySide, ite_eq_left hi, sl hi, le_refl, and_self]
    · simp only [E, entrySide, ite_eq_right hi]
      exact ⟨hl.2, hl.1⟩
  have right : F upper ≤ u ∧ u ≤ F lower := by
    by_cases hi : i = Fin.last m
    · simp only [F, exitSide, ite_eq_left hi, tu hi, le_refl, and_self]
    · simp only [F, exitSide, ite_eq_right hi]
      exact hu
  have middle (b : Side) : E b ≤ F b ∧ F b ≤ E b + 2 * π :=
    cap_lifts_order (entryArg_mem C _ _) (exitArg_mem C _ _)
  rw [alignedPos, alignedPos, r.liftTag_entry, r.liftTag_exit, ← entry_point, ← exit_point]
  cases a
  · have mid := (middle upper).1
    have he : E upper ∈ Icc l u := ⟨left.1, mid.trans right.1⟩
    have hf : F upper ∈ Icc l u := ⟨left.1.trans mid, right.1⟩
    rw [move, move, upper_pos_of_sweep D hw span he, upper_pos_of_sweep D hw span hf]
    change _ = F upper - E upper
    ring
  · have mid := (middle lower).2
    have last : E lower + 2 * π ≤ l + 2 * π := add_le_add left.2 le_rfl
    have he : E lower + 2 * π ∈ Icc u (l + 2 * π) := ⟨right.2.trans mid, last⟩
    have hf : F lower ∈ Icc u (l + 2 * π) := ⟨right.2, mid.trans last⟩
    rw [← arcPoint_add_turn _ (E lower), move, move, lower_pos_of_sweep D hw span he,
      lower_pos_of_sweep D hw span hf]
    change _ = E lower + 2 * π - F lower
    ring

theorem aligned_ordered : h.AlignedOrdered hk r := by
  intro i a
  rw [← sub_nonneg, h.aligned_advance hk r]
  exact railSweep_nonneg ..

variable (ho : h.AlignedOrdered hk r)

theorem alignedChain_rail (i : Fin (m + 1)) (a : Side) :
    (h.alignedChain hk r ho).rail i a =
      (C.disk (r.disk i)).radius * railSweep C (r.disk i) (entrySide i s a) (exitSide i t a) a :=
  congrArg ((C.disk (r.disk i)).radius * ·) (h.aligned_advance hk r i a)

theorem alignedChain_rail_interior (i : Fin (m + 1)) (hi : i ≠ 0) (hi' : i ≠ Fin.last m)
    (a : Side) : (h.alignedChain hk r ho).rail i a = C.rail (r.disk i) a := by
  rw [h.alignedChain_rail hk r ho, entrySide, ite_eq_right hi, exitSide, ite_eq_right hi',
    rail_eq_radius_mul_railSweep]

end InteriorStripMin
end DelaunayChains.MaximalChain
