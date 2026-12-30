import DelaunayDirect.StripConstruction.WordIncidence
import DelaunayDirect.StripConstruction.InteriorSums

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real WordIndex
open scoped EuclideanGeometry

variable {n k : ℕ}

namespace GroupWord

variable {p : GroupProfile} (w : GroupWord p n k)
  {s : WordIndex n k × WordIndex n k} {v o q : WordIndex n k}

theorem toOriginal_angle (g : ℕ) (A B C : Pt) :
    ∠ (toOriginal g A) (toOriginal g B) (toOriginal g C) = ∠ A B C := by
  unfold toOriginal
  split
  · rfl
  · exact conjPt_angle ..

def oppositeSum (s : WordIndex n k × WordIndex n k) (v q : WordIndex n k) : ℝ :=
  ∠ (w.point s.1) (w.point v) (w.point s.2) + ∠ (w.point s.2) (w.point q) (w.point s.1)

theorem oppositeSum_swap (s : WordIndex n k × WordIndex n k) (v q : WordIndex n k) :
    w.oppositeSum s.swap q v = w.oppositeSum s v q := add_comm ..

theorem oppositeSum_orient (g : ℕ) (a b v q : WordIndex n k) :
    w.oppositeSum (orientSide g a b) v q =
      ∠ (w.point a) (w.point q) (w.point b) + ∠ (w.point b) (w.point v) (w.point a) := by
  rw [oppositeSum, add_comm]
  unfold orientSide
  split
  · exact congrArg₂ (· + ·) (EuclideanGeometry.angle_comm ..) (EuclideanGeometry.angle_comm ..)
  · rfl

theorem fan_outgoing_incident (j : Fin n) :
    w.Incident (.base, .fan j.succ) (.fan j.castSucc) := by
  have h := (Attachment.fan (w := w) j).new_incidents.1
  rwa [frame, orientSide_zero] at h

theorem pair_outgoing_incident (i : Fin k) (j : Fin n) :
    w.Incident (orientSide i.val (w.pairHigh i j.succ) (w.pairLow i j.succ)).swap
      (w.pairHigh i j.castSucc) := by
  rw [w.pairHigh_succ, w.pairLow_succ, orientSide_swap]
  exact (Attachment.pairA i j).new_incidents.1

theorem switch_outgoing_incident (i : Fin k) (j : Fin n) :
    w.Incident (orientSide i.val (w.pivot i) (w.switchMoving i j.succ)).swap
      (w.switchMoving i j.castSucc) := by
  rw [w.switchMoving_succ]
  exact (Attachment.moving i j).new_incidents.2

variable {w}

theorem InteriorSums.fan_tie (hs : w.InteriorSums) (j : Fin n)
    (hq : w.Incident (.base, .fan j.castSucc) q) :
    w.oppositeSum (.fan j.castSucc, .base) (.fan j.succ) q = π := by
  have hne : j.castSucc ≠ 0 := by
    intro he
    rw [he] at hq
    exact w.seam_incidence.2 ⟨q, hq⟩
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hne
  have hj : l.val + 1 = j.val := congrArg Fin.val hl
  rw [← hl] at hq ⊢
  rw [hq.unique (w.fan_outgoing_incident l), ← orientSide_zero, w.oppositeSum_orient]
  simp only [point, Fin.val_succ, Fin.val_castSucc, ← hj]
  exact hs.spoke l.val (by omega)

theorem InteriorSums.diagonal_tie (hs : w.InteriorSums) (i : Fin k) (j : Fin n)
    (hq : w.Incident (orientSide i.val (w.pairHigh i j.castSucc) (.pairB i j)).swap q) :
    w.oppositeSum (orientSide i.val (w.pairHigh i j.castSucc) (.pairB i j)) (.pairA i j) q =
      π := by
  rw [hq.unique (Attachment.pairB i j).new_incidents.2, w.oppositeSum_orient,
    (w.pair_data i j.castSucc).1.1, (w.pair_data i j.castSucc).2.1, point, point,
    toOriginal_angle, toOriginal_angle, EuclideanGeometry.angle_comm]
  exact hs.diagonal i j

variable (w)

theorem oppositeSum_pairs (i : Fin k) (j l : Fin n) (hjl : j.succ = l.castSucc)
    (hq : w.Incident (orientSide i.val (w.pairHigh i l.castSucc) (w.pairLow i l.castSucc)).swap q) :
    w.oppositeSum (orientSide i.val (w.pairHigh i l.castSucc) (w.pairLow i l.castSucc))
      (.pairB i l) q = (w.group i).joinSum j l := by
  rw [← hjl] at hq ⊢
  rw [hq.unique (w.pair_outgoing_incident i j), w.oppositeSum_orient,
    (w.pair_data i j.succ).1.1, (w.pair_data i j.succ).2.1,
    (w.pair_data i j.castSucc).1.1, point, toOriginal_angle, toOriginal_angle]
  rfl

theorem oppositeSum_fold (i : Fin k) (j l : Fin n) (hjl : j.succ = l.castSucc)
    (hq : w.Incident (orientSide i.val (w.pivot i) (w.switchMoving i l.castSucc)).swap q) :
    w.oppositeSum (orientSide i.val (w.pivot i) (w.switchMoving i l.castSucc))
      (.moving i l) q = w.foldSum i j l := by
  rw [← hjl] at hq ⊢
  rw [hq.unique (w.switch_outgoing_incident i j), w.oppositeSum_orient, (w.pivot_data i).1,
    (w.moving_data i j.succ).1, (w.moving_data i j.castSucc).1, point,
    toOriginal_angle, toOriginal_angle, EuclideanGeometry.angle_comm]
  rfl

theorem oppositeSum_fanPair
    (hq : w.Incident (orientSide 0 (.fan (Fin.last n)) .base).swap q) :
    w.oppositeSum (orientSide 0 (.fan (Fin.last n)) .base)
      (.pairB ⟨0, w.hk⟩ (w.group ⟨0, w.hk⟩).firstIdx) q = w.fanPairSum := by
  let j := (w.group ⟨0, w.hk⟩).lastIdx
  have hj : j.succ = Fin.last n := PairSchedule.lastIdx_succ _
  have hv : j.val + 1 = n := congrArg Fin.val hj
  have h := w.fan_outgoing_incident j
  rw [hj] at h
  rw [orientSide_zero] at hq
  rw [hq.unique h, w.oppositeSum_orient]
  simp only [point, Fin.val_castSucc, Fin.val_last, show j.val = n - 1 by omega, toOriginal_zero]
  rfl

theorem oppositeSum_pairSwitch (i : Fin k)
    (hq : w.Incident (orientSide i.val (w.pivot i) (w.switchMoving i 0)).swap q) :
    w.oppositeSum (orientSide i.val (w.pivot i) (w.switchMoving i 0))
      (.moving i (w.group i).firstIdx) q = w.pairSwitchSum i := by
  have h := w.pair_outgoing_incident i (w.group i).lastIdx
  rw [(w.group i).lastIdx_succ] at h
  rw [hq.unique h, w.oppositeSum_orient, (w.pivot_data i).1, (w.moving_data i 0).1,
    w.switch_zero, SwitchState.start_B, (w.pair_data i (w.group i).lastIdx.castSucc).1.1,
    point, toOriginal_angle, toOriginal_angle]
  rfl

theorem oppositeSum_switchPair (i j : Fin k) (hij : i.succ = j.castSucc)
    (hq : w.Incident
      (orientSide j.val (w.boundaryHigh j.castSucc) (w.boundaryLow j.castSucc)).swap q) :
    w.oppositeSum (orientSide j.val (w.boundaryHigh j.castSucc) (w.boundaryLow j.castSucc))
      (.pairB j (w.group j).firstIdx) q = w.switchPairSum i j := by
  have hv : i.val + 1 = j.val := congrArg Fin.val hij
  rw [← hij, ← hv] at hq ⊢
  rw [(w.exchange_indices i).1, (w.exchange_indices i).2, orientSide_exchange,
    ← (w.group i).lastIdx_succ] at hq
  rw [hq.unique (w.switch_outgoing_incident i (w.group i).lastIdx), w.oppositeSum_orient,
    (w.boundary_data i.succ).1.1, (w.boundary_data i.succ).2.1, Fin.val_succ,
    (w.moving_data i (w.group i).lastIdx.castSucc).1, ← toOriginal_exchange i.val,
    point, ← hv, toOriginal_angle, toOriginal_angle]
  rfl

variable {w}

theorem InteriorSums.pairB_lt (hs : w.InteriorSums) (i : Fin k) (l : Fin n)
    (hq : w.Incident (orientSide i.val (w.pairHigh i l.castSucc) (w.pairLow i l.castSucc)).swap q) :
    w.oppositeSum (orientSide i.val (w.pairHigh i l.castSucc) (w.pairLow i l.castSucc))
      (.pairB i l) q < π := by
  by_cases hl : l.castSucc = 0
  · obtain rfl : l = (w.group i).firstIdx := Fin.castSucc_injective _ hl
    by_cases hi : i.castSucc = 0
    · obtain rfl : i = ⟨0, w.hk⟩ := Fin.castSucc_injective _ hi
      exact (w.oppositeSum_fanPair hq).trans_lt hs.fanPair
    obtain ⟨g, hg⟩ := Fin.exists_succ_eq.mpr hi
    exact (w.oppositeSum_switchPair g i hg hq).trans_lt (hs.switchPair g i hg)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hl
  exact (w.oppositeSum_pairs i j l hj hq).trans_lt (hs.pairs i j l hj)

theorem InteriorSums.moving_lt (hs : w.InteriorSums) (i : Fin k) (l : Fin n)
    (hq : w.Incident (orientSide i.val (w.pivot i) (w.switchMoving i l.castSucc)).swap q) :
    w.oppositeSum (orientSide i.val (w.pivot i) (w.switchMoving i l.castSucc))
      (.moving i l) q < π := by
  by_cases hl : l.castSucc = 0
  · obtain rfl : l = (w.group i).firstIdx := Fin.castSucc_injective _ hl
    exact (w.oppositeSum_pairSwitch i hq).trans_lt (hs.pairSwitch i)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hl
  exact (w.oppositeSum_fold i j l hj hq).trans_lt (hs.folds i j l hj)

theorem JoinedSide.oppositeSum_le (h : w.JoinedSide s v q) (hs : w.InteriorSums) :
    w.oppositeSum s v q ≤ π := by
  have hq := h.incidents.2
  obtain ⟨a, b, ht, rfl⟩ := h.1
  cases ht with
  | fan j =>
    rw [frame, orientSide_zero] at hq ⊢
    exact (hs.fan_tie j hq).le
  | pairB i j => exact (hs.pairB_lt i j hq).le
  | pairA i j => exact (hs.diagonal_tie i j hq).le
  | moving i j => exact (hs.moving_lt i j hq).le

theorem InteriorSums.incident_angle_sum_le (hs : w.InteriorSums)
    (ho : w.Incident s o) (hq : w.Incident s.swap q) :
    ∠ (w.point s.1) (w.point o) (w.point s.2) +
      ∠ (w.point s.2) (w.point q) (w.point s.1) ≤ π := by
  change w.oppositeSum s o q ≤ π
  rcases (w.incident_both_iff s o q).mp ⟨ho, hq⟩ with h | h
  · exact h.oppositeSum_le hs
  · rw [← w.oppositeSum_swap]
    exact h.oppositeSum_le hs

theorem InteriorSums.reflected_angle_sum_le (hs : w.InteriorSums)
    (ho : w.Incident s o) (hq : w.Incident s.swap q) :
    ∠ (reflectPt (w.point s.2)) (reflectPt (w.point o)) (reflectPt (w.point s.1)) +
      ∠ (reflectPt (w.point s.1)) (reflectPt (w.point q)) (reflectPt (w.point s.2)) ≤ π := by
  rw [reflectPt_angle, reflectPt_angle, EuclideanGeometry.angle_comm (w.point s.2) (w.point o),
    EuclideanGeometry.angle_comm (w.point s.1) (w.point q)]
  exact hs.incident_angle_sum_le ho hq

theorem InteriorSums.seam_tie (hs : w.InteriorSums)
    (ho : w.Incident (.fan 0, .base) o) (hq : w.Incident (.fan 0, .base) q) :
    ∠ (w.point (.fan 0)) (w.point o) (w.point .base) +
      ∠ (w.point .base) (reflectPt (w.point q)) (w.point (.fan 0)) = π := by
  rw [ho.unique w.seam_incidence.1, hq.unique w.seam_incidence.1,
    EuclideanGeometry.angle_comm (w.point (.fan 0)), EuclideanGeometry.angle_comm (w.point .base)
      (reflectPt _)]
  exact hs.seam

end GroupWord
end DelaunayDirect.StripConstruction
