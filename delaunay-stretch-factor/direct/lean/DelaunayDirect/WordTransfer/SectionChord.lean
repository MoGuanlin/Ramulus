module

public import DelaunayDirect.WordTransfer.QueryFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer.QueryFrame

open Real

def sectionAngle (F : QueryFrame) (T : Triangle) : ℝ :=
  arccos (F.Y T.circumdisk.center / T.circumdisk.radius)

structure InOpenChord (F : QueryFrame) (T : Triangle) (P : Pt) : Prop where
  on_axis : F.Y P = 0
  inside : P ∈ T.circumdisk.openDisk

namespace InOpenChord

variable {F : QueryFrame} {T : Triangle} {P Q D : Pt}

theorem of_mem_region (hy : F.Y P = 0) (hp : P ∈ T.region) (hne : P ∉ T.vertices) :
    F.InOpenChord T P :=
  ⟨hy, mem_openDisk_of_mem_region hp hne⟩

theorem of_section {L R : Pt} (hl : L ∈ T.region) (hr : R ∈ T.region)
    (yl : F.Y L = 0) (yr : F.Y R = 0) (hx : F.X L < F.X R) :
    ∃ P, F.InOpenChord T P ∧ F.X L < F.X P ∧ F.X P < F.X R := by
  have hne : L ≠ R := fun h => hx.ne (congrArg F.X h)
  refine ⟨midpoint ℝ L R, ⟨?_, mem_openDisk_of_sbtw hl hr (sbtw_midpoint_of_ne ℝ hne)⟩, ?_⟩
  · simp [F.Y_midpoint, yl, yr]
  · rw [F.X_midpoint, left_lt_add_div_two, add_div_two_lt_right]
    exact ⟨hx, hx⟩

variable (h : F.InOpenChord T P)

include h

theorem abs_center_Y_lt : |F.Y T.circumdisk.center| < T.circumdisk.radius := by
  have hp := (T.circumdisk.mem_openDisk P).mp h.inside
  rw [← sq_lt_sq₀ dist_nonneg T.circumdisk.radius_pos.le, F.dist_sq, h.on_axis,
    zero_sub, neg_sq] at hp
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hp)
    T.circumdisk.radius_pos.le

theorem height_mem :
    F.Y T.circumdisk.center / T.circumdisk.radius ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos T.circumdisk.radius_pos,
    div_lt_one T.circumdisk.radius_pos]
  exact h.abs_center_Y_lt

theorem angle_mem : F.sectionAngle T ∈ Set.Ioo 0 π :=
  ⟨arccos_pos.mpr h.height_mem.2, arccos_lt_pi.mpr h.height_mem.1⟩

theorem cos_angle : cos (F.sectionAngle T) = F.Y T.circumdisk.center / T.circumdisk.radius :=
  cos_arccos h.height_mem.1.le h.height_mem.2.le

theorem halfChord_pos : 0 < T.circumdisk.radius * sin (F.sectionAngle T) :=
  mul_pos T.circumdisk.radius_pos (sin_pos_of_pos_of_lt_pi h.angle_mem.1 h.angle_mem.2)

theorem power_on_axis (hy : F.Y Q = 0) :
    T.circumdisk.power Q = (F.X Q - F.X T.circumdisk.center) ^ 2 -
      (T.circumdisk.radius * sin (F.sectionAngle T)) ^ 2 := by
  have hc : T.circumdisk.radius * cos (F.sectionAngle T) = F.Y T.circumdisk.center := by
    rw [h.cos_angle, mul_div_cancel₀ _ T.circumdisk.radius_pos.ne']
  rw [Disk.power, F.dist_sq, hy, zero_sub, neg_sq, ← hc, mul_pow, mul_pow, sin_sq]
  ring

theorem X_mem : F.X P ∈ Set.Ioo
    (F.X T.circumdisk.center - T.circumdisk.radius * sin (F.sectionAngle T))
    (F.X T.circumdisk.center + T.circumdisk.radius * sin (F.sectionAngle T)) := by
  have hp := (T.circumdisk.power_neg_iff P).mpr h.inside
  rw [h.power_on_axis h.on_axis, sub_neg] at hp
  obtain ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq' hp h.halfChord_pos.le
  constructor <;> linarith only [hlo, hhi]

theorem circle_iff (hy : F.Y Q = 0) :
    Q ∈ T.circumdisk.circle ↔
      F.X Q = F.X T.circumdisk.center - T.circumdisk.radius * sin (F.sectionAngle T) ∨
      F.X Q = F.X T.circumdisk.center + T.circumdisk.radius * sin (F.sectionAngle T) := by
  rw [← T.circumdisk.power_eq_zero_iff, h.power_on_axis hy, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg, or_comm, sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← sub_eq_add_neg]

theorem X_entry (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X D < F.X P) :
    F.X D = F.X T.circumdisk.center - T.circumdisk.radius * sin (F.sectionAngle T) :=
  ((h.circle_iff hy).mp (T.on_circle hd)).resolve_right (hx.trans h.X_mem.2).ne

theorem X_exit (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X P < F.X D) :
    F.X D = F.X T.circumdisk.center + T.circumdisk.radius * sin (F.sectionAngle T) :=
  ((h.circle_iff hy).mp (T.on_circle hd)).resolve_left (h.X_mem.1.trans hx).ne'

end InOpenChord

end DelaunayDirect.WordTransfer.QueryFrame
