module

public import DelaunayChains.LabelExtension.PeriodMap
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

variable {κ : ℝ} {l : ℕ} {τ X : Pt} {D : Disk}

def periodDisk (τ : Pt) (hk : 0 < κ) (l : ℕ) (D : Disk) : Disk :=
  ⟨periodMap τ κ l D.center, κ ^ l * D.radius, mul_pos (pow_pos hk l) D.radius_pos⟩

@[simp] theorem periodDisk_zero (τ : Pt) (hk : 0 < κ) (D : Disk) :
    periodDisk τ hk 0 D = D := by
  simp [periodDisk]

theorem periodDisk_add (τ : Pt) (hk : 0 < κ) (m l : ℕ) (D : Disk) :
    periodDisk τ hk (m + l) D = periodDisk τ hk m (periodDisk τ hk l D) := by
  simp only [periodDisk, periodMap_add, pow_add, mul_assoc]

theorem periodDisk_power (τ : Pt) (hk : 0 < κ) (l : ℕ) (D : Disk) (X : Pt) :
    (periodDisk τ hk l D).power (periodMap τ κ l X) = (κ ^ l) ^ 2 * D.power X := by
  simp only [Disk.power, periodDisk, dist_periodMap hk.le, mul_pow, mul_sub]

theorem periodDisk_power_pos_iff (τ : Pt) (hk : 0 < κ) (l : ℕ) (D : Disk) (X : Pt) :
    0 < (periodDisk τ hk l D).power (periodMap τ κ l X) ↔ 0 < D.power X := by
  rw [periodDisk_power, mul_pos_iff_of_pos_left (pow_pos (pow_pos hk _) _)]

theorem mem_periodDisk_closedDisk_iff (τ : Pt) (hk : 0 < κ) (l : ℕ) (D : Disk) (X : Pt) :
    periodMap τ κ l X ∈ (periodDisk τ hk l D).closedDisk ↔ X ∈ D.closedDisk := by
  rw [← Disk.power_nonpos_iff, ← Disk.power_nonpos_iff, ← not_lt, ← not_lt,
    periodDisk_power_pos_iff]

theorem dist_tip_le_of_mem_periodDisk {hk : 0 < κ}
    (hX : X ∈ (periodDisk τ hk l D).closedDisk) :
    dist X τ ≤ κ ^ l * (dist D.center τ + D.radius) := by
  have hd := (Disk.mem_closedDisk ..).mp hX
  refine (dist_triangle X (periodMap τ κ l D.center) τ).trans ?_
  rw [dist_periodMap_tip hk.le, mul_add, add_comm (κ ^ l * dist D.center τ)]
  exact add_le_add_left hd _

theorem y_conjPt_pow (l : ℕ) (z : Pt) :
    y ((conjPt ^ l) z) = (-1 : ℝ) ^ l * y z := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, y_conjPt, ih,
      pow_succ', mul_assoc, neg_one_mul]

theorem periodMap_zero_y_sub (τ : Pt) (κ : ℝ) (l : ℕ) :
    y (periodMap τ κ l 0) - y τ = -((-1 : ℝ) ^ l) * κ ^ l * y τ := by
  change y τ + κ ^ l * y ((conjPt ^ l) (0 - τ)) - y τ = _
  rw [y_conjPt_pow, zero_sub]
  change y τ + κ ^ l * ((-1 : ℝ) ^ l * -y τ) - y τ = _
  ring

theorem PeriodScaleBounds.pow_lt (hk : PeriodScaleBounds κ) (hl : 1 ≤ l) :
    κ ^ l < 371 / 10000 :=
  (pow_le_pow_of_le_one hk.pos.le hk.lt_one.le hl).trans_lt (by rw [pow_one]; exact hk.upper)

end DelaunayChains.LabelExtension
