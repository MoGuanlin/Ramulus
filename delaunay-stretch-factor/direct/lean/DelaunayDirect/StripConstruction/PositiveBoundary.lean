import DelaunayDirect.StripConstruction.BoundaryRows

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set
open scoped EuclideanGeometry

namespace BoundaryPath

variable {a b : Pt} {l : List BoundaryEntry}

theorem first (h : BoundaryPath a l b) (hl : 0 < l.length) :
    (l.get ⟨0, hl⟩).src = a := by
  cases h with
  | nil => simp at hl
  | cons => rfl

private theorem eq_of_length_zero (h : BoundaryPath a l b) (hl : l.length = 0) : a = b := by
  cases h with
  | nil => rfl
  | cons => simp at hl

theorem last (h : BoundaryPath a l b) (i : Fin l.length) (hi : i.val + 1 = l.length) :
    (l.get i).dst = b := by
  induction h with
  | nil => exact Fin.elim0 i
  | cons e ht ih =>
    cases i using Fin.cases with
    | zero => exact ht.eq_of_length_zero (Nat.succ.inj hi).symm
    | succ j => exact ih j (Nat.succ.inj hi)

theorem next (h : BoundaryPath a l b) (i : Fin l.length) (hi : i.val + 1 < l.length) :
    (l.get i).dst = (l.get ⟨i.val + 1, hi⟩).src := by
  induction h with
  | nil => exact Fin.elim0 i
  | cons e ht ih =>
    cases i using Fin.cases with
    | zero => exact (ht.first (Nat.lt_of_succ_lt_succ hi)).symm
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

end BoundaryPath

structure PositiveBoundary (b : ℕ) (X O : ℤ → Pt) (L α ω : ℤ → ℝ) : Prop where
  sides : 3 ≤ b
  vertex_period : Function.Periodic X b
  opposite_period : Function.Periodic O b
  length_period : Function.Periodic L b
  weight_period : Function.Periodic ω b
  turn : ∀ i : ℤ, α (i + b) = α i + 2 * π
  pos : ∀ i, 0 < L i
  length : ∀ i, dist (X i) (X (i + 1)) = L i
  vector : ∀ i, X (i + 1) - X i = ray (L i) (α i)
  face : ∀ i, PositiveFace (X i) (X (i + 1)) (O i)
  angle : ∀ i, ∠ (X i) (O i) (X (i + 1)) = ω i
  acute : ∀ i, ω i ∈ Ioo 0 (π / 2)
  ordered : ∀ i j : ℤ, i < j → j < i + b → α i + ω i - α j + ω j < π / 2

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

structure ClockwiseLifts : Prop where
  period : ∀ i : ℤ, (w.clockwise (i + w.circuit.length)).w = (w.clockwise i).w - 2 * π ∧
    (w.clockwise (i + w.circuit.length)).ω = (w.clockwise i).ω
  acute : ∀ i : ℤ, (w.clockwise i).ω ∈ Ioo 0 (π / 2)
  ordered : ∀ i j : ℤ, i < j → j < i + w.circuit.length →
    (w.clockwise j).w - (w.clockwise i).w + (w.clockwise i).ω + (w.clockwise j).ω < π / 2

theorem clockwise_zero : (w.clockwise 0).src = w.fan.P 0 := by
  simpa only [Nat.cast_zero] using
    (congrArg BoundaryEntry.src (w.clockwise_get ⟨0, w.circuit_length_pos⟩)).trans
      (w.circuit_closed.first w.circuit_length_pos)

theorem clockwise_next_get (i : Fin w.circuit.length) :
    (w.clockwise i.val).dst = (w.clockwise (i.val + 1)).src := by
  rw [w.clockwise_get]
  rcases Nat.lt_or_eq_of_le i.isLt with hi | hi
  · rw [w.circuit_closed.next i hi]
    exact (congrArg BoundaryEntry.src (w.clockwise_get ⟨i.val + 1, hi⟩)).symm
  · have ht := w.clockwise_add_mul 0 1
    rw [one_mul, zero_add] at ht
    rw [w.circuit_closed.last i hi, ← Nat.cast_succ, hi, ht]
    exact w.clockwise_zero.symm

theorem clockwise_next (i : ℤ) :
    (w.clockwise i).dst = (w.clockwise (i + 1)).src := by
  have hd : ((w.slot i).val : ℤ) + i / w.circuit.length * w.circuit.length = i := by
    change ((i % w.circuit.length).toNat : ℤ) + _ = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr w.circuit_length_pos.ne'))]
    exact Int.emod_add_ediv_mul ..
  rw [← hd, add_right_comm (↑(w.slot i).val : ℤ) _ 1, w.clockwise_add_mul, w.clockwise_add_mul]
  exact w.clockwise_next_get (w.slot i)

def reversedEntry (i : ℤ) : BoundaryEntry :=
  w.clockwise ((w.circuit.length : ℤ) - 1 - i)

theorem reversedEntry_get (i : Fin w.circuit.length) :
    w.reversedEntry i.val = w.circuit.get i.rev := by
  have hi : (w.circuit.length : ℤ) - 1 - i.val = i.rev.val := by
    rw [Fin.val_rev]
    omega
  rw [reversedEntry, hi, w.clockwise_get]

theorem reversedEntry_add_mul (i m : ℤ) :
    w.reversedEntry (i + m * w.circuit.length) = (w.reversedEntry i).translate (-m) := by
  unfold reversedEntry
  rw [show (w.circuit.length : ℤ) - 1 - (i + m * w.circuit.length) =
    (w.circuit.length : ℤ) - 1 - i + -m * w.circuit.length by ring, w.clockwise_add_mul]

theorem reversedEntry_period (i : ℤ) :
    w.reversedEntry (i + w.circuit.length) = (w.reversedEntry i).translate (-1) := by
  simpa only [one_mul] using w.reversedEntry_add_mul i 1

def positivePoint (i : ℤ) : Pt := (w.reversedEntry i).dst

def positiveArg (i : ℤ) : ℝ := (w.reversedEntry i).w + π

theorem positivePoint_succ (i : ℤ) :
    w.positivePoint (i + 1) = (w.reversedEntry i).src := by
  unfold positivePoint reversedEntry
  rw [w.clockwise_next, show (w.circuit.length : ℤ) - 1 - (i + 1) + 1 =
    (w.circuit.length : ℤ) - 1 - i by omega]

theorem positivePoint_zero : w.positivePoint 0 = w.fan.P 0 := by
  let i : Fin w.circuit.length := ⟨0, w.circuit_length_pos⟩
  change (w.reversedEntry i.val).dst = _
  rw [w.reversedEntry_get]
  apply w.circuit_closed.last
  rw [Fin.val_rev]
  exact Nat.sub_add_cancel w.circuit_length_pos

theorem positivePoint_half : w.positivePoint w.rightHalf.length = Fan.base := by
  have hN : w.circuit.length = w.rightHalf.length + w.rightHalf.length := by
    rw [circuit, List.length_append, List.length_map, List.length_reverse]
  have hpos := w.circuit_length_pos
  let i : Fin w.circuit.length := ⟨w.rightHalf.length, by omega⟩
  have hi : i.rev.val + 1 = w.rightHalf.length := by
    rw [Fin.val_rev]
    change w.circuit.length - (w.rightHalf.length + 1) + 1 = _
    omega
  let j : Fin w.rightHalf.length := ⟨i.rev.val, Nat.lt_of_succ_le hi.le⟩
  have he : w.circuit.get i.rev = w.rightHalf.get j :=
    List.getElem_append_left (bs := w.rightHalf.reverse.map BoundaryEntry.mirror)
      j.isLt (h' := i.rev.isLt)
  change (w.reversedEntry i.val).dst = _
  rw [w.reversedEntry_get, he]
  exact w.rightHalf_path.last j hi

theorem positive_vector (i : ℤ) :
    w.positivePoint (i + 1) - w.positivePoint i = ray (w.reversedEntry i).len (w.positiveArg i) := by
  rw [w.positivePoint_succ, positivePoint, ← neg_sub, (w.reversedEntry i).vector]
  ext j
  fin_cases j <;> simp [positiveArg, ray, cos_add_pi, sin_add_pi]

theorem positive_length (i : ℤ) :
    dist (w.positivePoint i) (w.positivePoint (i + 1)) = (w.reversedEntry i).len := by
  rw [w.positivePoint_succ]
  exact (w.reversedEntry i).length

theorem positive_face (i : ℤ) :
    PositiveFace (w.positivePoint i) (w.positivePoint (i + 1)) (w.reversedEntry i).opp := by
  rw [w.positivePoint_succ]
  exact (w.reversedEntry i).face.cycle

theorem positive_angle (i : ℤ) :
    ∠ (w.positivePoint i) (w.reversedEntry i).opp (w.positivePoint (i + 1)) =
      (w.reversedEntry i).ω := by
  rw [w.positivePoint_succ, EuclideanGeometry.angle_comm]
  exact (w.reversedEntry i).angle

theorem positiveArg_period (i : ℤ) :
    w.positiveArg (i + w.circuit.length) = w.positiveArg i + 2 * π := by
  rw [positiveArg, w.reversedEntry_period, positiveArg]
  simp only [BoundaryEntry.translate, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
  exact add_right_comm _ _ _

abbrev HasPositiveBoundary : Prop :=
  PositiveBoundary w.circuit.length w.positivePoint (fun i => (w.reversedEntry i).opp)
    (fun i => (w.reversedEntry i).len) w.positiveArg (fun i => (w.reversedEntry i).ω)

namespace ClockwiseLifts

variable {w : GroupWord p n k} (h : w.ClockwiseLifts)

include h

theorem positive_ordered (i j : ℤ) (hij : i < j) (hj : j < i + w.circuit.length) :
    w.positiveArg i + (w.reversedEntry i).ω - w.positiveArg j + (w.reversedEntry j).ω < π / 2 := by
  have hr := h.ordered ((w.circuit.length : ℤ) - 1 - j) ((w.circuit.length : ℤ) - 1 - i)
    (by omega) (by omega)
  unfold positiveArg reversedEntry
  linarith only [hr]

theorem positiveBoundary : w.HasPositiveBoundary where
  sides := by rw [w.circuit_length]; have := w.fan.hn; omega
  vertex_period i := by simp only [positivePoint, w.reversedEntry_period, BoundaryEntry.translate]
  opposite_period i := by simp only [w.reversedEntry_period, BoundaryEntry.translate]
  length_period i := by simp only [w.reversedEntry_period, BoundaryEntry.translate]
  weight_period i := by simp only [w.reversedEntry_period, BoundaryEntry.translate]
  turn := w.positiveArg_period
  pos i := (w.reversedEntry i).pos
  length := w.positive_length
  vector := w.positive_vector
  face := w.positive_face
  angle := w.positive_angle
  acute i := h.acute _
  ordered := h.positive_ordered

end ClockwiseLifts

end GroupWord
end DelaunayDirect.StripConstruction
