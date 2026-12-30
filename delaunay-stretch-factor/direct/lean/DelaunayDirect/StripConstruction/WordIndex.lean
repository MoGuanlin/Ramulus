import DelaunayDirect.StripConstruction.GroupWord
import DelaunayDirect.StripConstruction.FanPairAngles

noncomputable section
namespace DelaunayDirect.StripConstruction

inductive WordIndex (n k : ℕ)
  | base
  | fan (j : Fin (n + 1))
  | pairB (i : Fin k) (j : Fin n)
  | pairA (i : Fin k) (j : Fin n)
  | moving (i : Fin k) (j : Fin n)
  deriving DecidableEq, Fintype

namespace WordIndex

variable {n k : ℕ}

def offset (n g : ℕ) : ℕ := n + 2 + g * (3 * n)

theorem offset_succ (n g : ℕ) : offset n (g + 1) = offset n g + 3 * n := by
  rw [offset, Nat.succ_mul, ← add_assoc, offset]

theorem offset_mono (n : ℕ) : Monotone (offset n) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def rank : WordIndex n k → ℕ
  | .base => 0
  | .fan j => j.val + 1
  | .pairB i j => offset n i.val + 2 * j.val
  | .pairA i j => offset n i.val + (2 * j.val + 1)
  | .moving i j => offset n i.val + (2 * n + j.val)

theorem card (n k : ℕ) : Fintype.card (WordIndex n k) = offset n k := by
  rw [← Fintype.card_congr (WordIndex.proxyTypeEquiv n k), offset]
  simp
  ring

theorem rank_lt (v : WordIndex n k) : v.rank < offset n k := by
  cases v with
  | base | fan => simp only [rank, offset]; omega
  | pairB i j | pairA i j | moving i j =>
    have h := offset_mono n (show i.val + 1 ≤ k from i.isLt)
    rw [offset_succ] at h
    simp only [rank]
    omega

private theorem same_group {i j a b : ℕ} (h : offset n i + a = offset n j + b)
    (ha : a < 3 * n) (hb : b < 3 * n) : i = j ∧ a = b := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hl := offset_mono n (Nat.succ_le_of_lt hij)
    rw [offset_succ] at hl
    omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have hl := offset_mono n (Nat.succ_le_of_lt hji)
    rw [offset_succ] at hl
    omega

theorem rank_injective : Function.Injective (rank (n := n) (k := k)) := by
  intro u v h
  cases u <;> cases v <;> simp only [rank] at h
  all_goals simp [Fin.ext_iff]
  all_goals
    first
    | have he := same_group h (by omega) (by omega)
      omega
    | unfold offset at h
      omega
    | omega

def chronology (n k : ℕ) : WordIndex n k ≃ Fin (offset n k) :=
  Equiv.ofBijective (fun v => ⟨v.rank, v.rank_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rank_injective (congrArg Fin.val h), by rw [card, Fintype.card_fin]⟩)

theorem fan_fresh (k : ℕ) (j : Fin n) :
    (base : WordIndex n k).rank < (fan j.castSucc : WordIndex n k).rank ∧
    (fan j.castSucc : WordIndex n k).rank < (fan j.succ : WordIndex n k).rank := by
  simp [rank]

end WordIndex

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

def boundaryHigh : Fin (k + 1) → WordIndex n k :=
  Fin.cases (.fan (Fin.last n)) (fun i => .moving i (w.group i).lastIdx)

def boundaryLow : Fin (k + 1) → WordIndex n k :=
  Fin.cases .base (fun i => .pairA i (w.group i).lastIdx)

def pairHigh (i : Fin k) : Fin (n + 1) → WordIndex n k :=
  Fin.cases (w.boundaryHigh i.castSucc) (.pairA i)

def pairLow (i : Fin k) : Fin (n + 1) → WordIndex n k :=
  Fin.cases (w.boundaryLow i.castSucc) (.pairB i)

def pivot (i : Fin k) : WordIndex n k := w.pairHigh i (Fin.last n)

def switchMoving (i : Fin k) : Fin (n + 1) → WordIndex n k :=
  Fin.cases (w.pairLow i (Fin.last n)) (.moving i)

theorem pairHigh_succ (i : Fin k) (j : Fin n) : w.pairHigh i j.succ = .pairA i j :=
  Fin.cases_succ j

theorem pairLow_succ (i : Fin k) (j : Fin n) : w.pairLow i j.succ = .pairB i j :=
  Fin.cases_succ j

theorem switchMoving_succ (i : Fin k) (j : Fin n) : w.switchMoving i j.succ = .moving i j :=
  Fin.cases_succ j

theorem exchange_indices (i : Fin k) :
    w.boundaryHigh i.succ = w.switchMoving i (Fin.last n) ∧
    w.boundaryLow i.succ = w.pivot i := by
  rw [pivot, ← (w.group i).lastIdx_succ, w.switchMoving_succ, w.pairHigh_succ]
  exact ⟨Fin.cases_succ i, Fin.cases_succ i⟩

theorem boundary_ranks (j : Fin (k + 1)) :
    (w.boundaryHigh j).rank + 1 = offset n j.val ∧
    (w.boundaryLow j).rank < (w.boundaryHigh j).rank := by
  cases j using Fin.cases with
  | zero => simp [boundaryHigh, boundaryLow, rank, offset]
  | succ i =>
    have hl : (w.group i).lastIdx.val + 1 = n := congrArg Fin.val (w.group i).lastIdx_succ
    simp only [boundaryHigh, boundaryLow, Fin.cases_succ, rank, Fin.val_succ, offset_succ]
    omega

theorem pair_ranks (i : Fin k) (j : Fin (n + 1)) :
    (w.pairHigh i j).rank + 1 = offset n i.val + 2 * j.val ∧
    (w.pairLow i j).rank < (w.pairHigh i j).rank := by
  cases j using Fin.cases with
  | zero => exact w.boundary_ranks i.castSucc
  | succ j =>
    rw [w.pairHigh_succ, w.pairLow_succ, rank, rank, Fin.val_succ]
    omega

theorem pair_fresh (i : Fin k) (j : Fin n) :
    (w.pairLow i j.castSucc).rank < (w.pairHigh i j.castSucc).rank ∧
    (w.pairHigh i j.castSucc).rank < (pairB i j).rank ∧
    (pairB i j).rank < (pairA i j).rank := by
  have h := w.pair_ranks i j.castSucc
  rw [Fin.val_castSucc] at h
  exact ⟨h.2, h.1.le, by rw [rank, rank]; omega⟩

theorem switch_fresh (i : Fin k) (j : Fin n) :
    (w.pivot i).rank < (moving i j).rank ∧
    (w.switchMoving i j.castSucc).rank < (moving i j).rank := by
  have h := w.pair_ranks i (Fin.last n)
  rw [Fin.val_last] at h
  rw [pivot, rank]
  refine ⟨by omega, ?_⟩
  cases hj : j.castSucc using Fin.cases with
  | zero =>
    change (w.pairLow i (Fin.last n)).rank < _
    omega
  | succ l =>
    have hl : j.val = l.val + 1 := congrArg Fin.val hj
    rw [w.switchMoving_succ, rank]
    omega

def toOriginal (g : ℕ) (a : Pt) : Pt := if Even g then a else conjPt a

theorem toOriginal_zero (a : Pt) : toOriginal 0 a = a := by simp [toOriginal]

theorem toOriginal_exchange (g : ℕ) (a : Pt) :
    toOriginal (g + 1) (conjPt a) = toOriginal g a := by
  by_cases hg : Even g <;> simp [toOriginal, Nat.even_add_one, hg, conjPt_conjPt]

theorem toOriginal_x (g : ℕ) (a : Pt) : x (toOriginal g a) = x a := by
  unfold toOriginal
  split <;> rfl

theorem toOriginal_dist (g : ℕ) (a b : Pt) :
    dist (toOriginal g a) (toOriginal g b) = dist a b := by
  unfold toOriginal
  split
  · rfl
  · exact conjPt_dist a b

def point : WordIndex n k → Pt
  | .base => Fan.base
  | .fan j => w.fan.P j.val
  | .pairB i j => toOriginal i.val ((w.group i).state j.succ).B
  | .pairA i j => toOriginal i.val ((w.group i).state j.succ).A
  | .moving i j => toOriginal i.val (w.switchState i j.succ).B

def label : WordIndex n k → ℝ
  | .base => 0
  | .fan j => w.fan.label j.val
  | .pairB i j => ((w.group i).state j.succ).low
  | .pairA i j => ((w.group i).state j.succ).L
  | .moving i j => (w.switchState i j.succ).f

theorem boundary_data (j : Fin (k + 1)) :
    (w.point (w.boundaryHigh j) = toOriginal j.val (w.boundary j).A ∧
      w.label (w.boundaryHigh j) = (w.boundary j).L) ∧
    (w.point (w.boundaryLow j) = toOriginal j.val (w.boundary j).B ∧
      w.label (w.boundaryLow j) = (w.boundary j).low) := by
  cases j using Fin.cases with
  | zero =>
    rw [w.boundary_zero, Fin.val_zero, toOriginal_zero, toOriginal_zero]
    exact ⟨⟨rfl, w.fan.initial_data.1.symm⟩, ⟨rfl, w.fan.initial_data.2.1.symm⟩⟩
  | succ i =>
    obtain ⟨hA, hB, _, hL, hl⟩ := w.exchange i
    rw [Fin.val_succ, hA, hB, hL, hl, toOriginal_exchange, toOriginal_exchange]
    simp [boundaryHigh, boundaryLow, point, label, PairSchedule.lastIdx_succ, PairSchedule.finish]

theorem pair_data (i : Fin k) (j : Fin (n + 1)) :
    (w.point (w.pairHigh i j) = toOriginal i.val ((w.group i).state j).A ∧
      w.label (w.pairHigh i j) = ((w.group i).state j).L) ∧
    (w.point (w.pairLow i j) = toOriginal i.val ((w.group i).state j).B ∧
      w.label (w.pairLow i j) = ((w.group i).state j).low) := by
  cases j using Fin.cases with
  | zero =>
    rw [w.pair_zero]
    exact w.boundary_data i.castSucc
  | succ j =>
    rw [w.pairHigh_succ, w.pairLow_succ]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem pivot_data (i : Fin k) :
    w.point (w.pivot i) = toOriginal i.val (w.group i).finish.A ∧
    w.label (w.pivot i) = (w.group i).finish.L :=
  (w.pair_data i (Fin.last n)).1

theorem moving_data (i : Fin k) (j : Fin (n + 1)) :
    w.point (w.switchMoving i j) = toOriginal i.val (w.switchState i j).B ∧
    w.label (w.switchMoving i j) = (w.switchState i j).f := by
  cases j using Fin.cases with
  | zero =>
    rw [w.switch_zero, SwitchState.start_B]
    exact (w.pair_data i (Fin.last n)).2
  | succ j =>
    rw [w.switchMoving_succ]
    exact ⟨rfl, rfl⟩

def firstIndex (j : Fin (k + 1)) : WordIndex n k :=
  if Even j.val then w.boundaryHigh j else w.boundaryLow j

def secondIndex (j : Fin (k + 1)) : WordIndex n k :=
  if Even j.val then w.boundaryLow j else w.boundaryHigh j

theorem row_points (j : Fin (k + 1)) :
    w.point (w.firstIndex j) = w.firstPoint j ∧ w.point (w.secondIndex j) = w.secondPoint j := by
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := w.boundary_data j
  by_cases hj : Even j.val <;>
    simp [firstIndex, secondIndex, firstPoint, secondPoint, hj, ha, hb, toOriginal]

theorem row_exchange (i : Fin k) :
    w.firstIndex i.succ = (if Even i.val then w.pivot i else w.switchMoving i (Fin.last n)) ∧
    w.secondIndex i.succ = (if Even i.val then w.switchMoving i (Fin.last n) else w.pivot i) := by
  obtain ⟨ha, hb⟩ := w.exchange_indices i
  simp only [firstIndex, secondIndex, Fin.val_succ, Nat.even_add_one, ha, hb, ite_not, and_self]

def terminal : WordIndex n k := w.boundaryHigh (Fin.last k)

theorem terminal_eq : w.terminal = .moving w.lastGroup (w.group w.lastGroup).lastIdx := by
  rw [terminal, ← w.lastGroup_succ]
  exact Fin.cases_succ _

theorem terminal_rank : w.terminal.rank + 1 = Fintype.card (WordIndex n k) := by
  rw [card]
  exact (w.boundary_ranks (Fin.last k)).1

theorem terminal_row :
    w.terminal = if Even k then w.firstIndex (Fin.last k) else w.secondIndex (Fin.last k) := by
  simp only [terminal, firstIndex, secondIndex, Fin.val_last]
  split <;> rfl

theorem terminal_point : w.point w.terminal = toOriginal k w.finish.A :=
  (w.boundary_data (Fin.last k)).1.1

theorem terminal_label : w.label w.terminal = w.finish.L :=
  (w.boundary_data (Fin.last k)).1.2

theorem terminal_x : x (w.point w.terminal) = x w.finish.A := by
  rw [w.terminal_point, toOriginal_x]

end GroupWord
end DelaunayDirect.StripConstruction
