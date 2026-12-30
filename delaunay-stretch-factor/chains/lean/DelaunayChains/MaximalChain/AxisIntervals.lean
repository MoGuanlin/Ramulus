module

public import DelaunayChains.MaximalChain.CapLocations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

def leftX : ℝ := x (axisLeft (C.disk i))
def rightX : ℝ := x (axisRight (C.disk i))
def gateX (j : Fin n) : ℝ := x (C.contact j.castSucc.succ)

theorem axis_ends_spec :
    (y (axisLeft (C.disk i)) = 0 ∧ leftX C i < x (C.disk i).center) ∧
    (y (axisRight (C.disk i)) = 0 ∧ x (C.disk i).center < rightX C i) := by
  obtain ⟨ha, hc⟩ := (C.disk i).arcHalfAngle_spec upper (axis_width C i)
  have hs := mul_pos (C.disk i).radius_pos (Real.sin_pos_of_mem_Ioo ha)
  simp only [leftX, rightX, axisLeft, axisRight, ← upper.height_eq_zero_iff,
    Disk.height_arcPoint, Real.cos_neg, hc, add_neg_cancel, Disk.x_arcPoint, Real.sin_neg,
    mul_neg, true_and]
  exact ⟨sub_lt_self _ hs, lt_add_of_pos_right _ hs⟩

theorem centerX_eq : x (C.disk i).center = (leftX C i + rightX C i) / 2 := by
  rw [leftX, rightX, axisLeft, axisRight, Disk.x_arcPoint, Disk.x_arcPoint, Real.sin_neg]
  ring

theorem radius_sq_eq :
    (C.disk i).radius ^ 2 = y (C.disk i).center ^ 2 + (rightX C i - leftX C i) ^ 2 / 4 := by
  have h := ((C.disk i).mem_circle _).mp (axisLeft_on _)
  rw [← h, dist_sq_coordinates, (axis_ends_spec C i).1.1, centerX_eq C i]
  unfold leftX
  ring

theorem power_coordinates (p : Pt) :
    (C.disk i).power p = (x p - leftX C i) * (x p - rightX C i) + y p ^ 2 -
      2 * y (C.disk i).center * y p := by
  rw [Disk.power, dist_sq_coordinates, centerX_eq C i, radius_sq_eq C i]
  ring

theorem axis_power {p : Pt} (hp : y p = 0) :
    (C.disk i).power p = (x p - leftX C i) * (x p - rightX C i) := by
  simp [power_coordinates C i, hp]

theorem axis_terminals :
    axisLeft (C.disk 0) = C.pos .source ∧ axisRight (C.disk (Fin.last n)) = C.pos .sink := by
  obtain ⟨h₀, hₙ⟩ := terminal_caps C
  obtain ⟨hl, hl', -⟩ := circular_order C 0
  obtain ⟨-, -, -, hr, hr', -⟩ := circular_order C (Fin.last n)
  rw [h₀] at hl
  rw [← hₙ] at hr'
  rw [axisLeft, hl'.antisymm hl, entry_point, axisRight, hr'.antisymm hr, exit_point,
    Fin.castSucc_zero, tag_zero, Fin.succ_last, tag_last]
  exact ⟨rfl, rfl⟩

variable (j : Fin n)

theorem gate_on_incident (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    C.pos (.gate j s) ∈ (C.disk i).circle := by
  rcases hi with rfl | rfl
  · exact (C.gate_on j s).1
  · exact (C.gate_on j s).2

theorem gate_contact_interior (hi : i = j.castSucc ∨ i = j.succ) :
    C.contact j.castSucc.succ ∈ (C.disk i).openDisk := by
  have hne : C.pos (.gate j upper) ≠ C.pos (.gate j lower) :=
    fun e => ((C.straddle j).2.trans (C.straddle j).1).ne' (congrArg y e)
  exact openSegment_subset_ball_of_ne
    (Metric.sphere_subset_closedBall (gate_on_incident C i j hi upper))
    (Metric.sphere_subset_closedBall (gate_on_incident C i j hi lower)) hne (C.contact_mem j)

theorem gateX_between (hi : i = j.castSucc ∨ i = j.succ) :
    leftX C i < gateX C j ∧ gateX C j < rightX C i := by
  obtain ⟨⟨-, hl⟩, -, hr⟩ := (C.disk i).axis_ends upper (axis_width C i)
    (C.axis _) (gate_contact_interior C i j hi)
  exact ⟨hl, hr⟩

theorem next_power_signs :
    0 < (C.disk j.succ).power (axisLeft (C.disk j.castSucc)) ∧
    (C.disk j.succ).power (axisRight (C.disk j.castSucc)) < 0 := by
  obtain ⟨⟨yl, -⟩, yr, -⟩ := axis_ends_spec C j.castSucc
  obtain ⟨xl, xr⟩ := gateX_between C _ j (Or.inl rfl)
  have step := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
  have hl := (gateSide_axis C j yl).trans_lt (mul_neg_of_pos_of_neg step (sub_neg.mpr xl))
  have hr := (mul_pos step (sub_pos.mpr xr)).trans_eq (gateSide_axis C j yr).symm
  rw [gateSide, Disk.powerDiff_apply, ((C.disk _).power_eq_zero_iff _).mpr (axisLeft_on _),
    zero_sub, neg_lt_zero] at hl
  rw [gateSide, Disk.powerDiff_apply, ((C.disk _).power_eq_zero_iff _).mpr (axisRight_on _),
    zero_sub, neg_pos] at hr
  exact ⟨hl, hr⟩

theorem axis_strictMono : StrictMono (leftX C) ∧ StrictMono (rightX C) := by
  rw [Fin.strictMono_iff_lt_succ, Fin.strictMono_iff_lt_succ, ← forall_and]
  intro k
  obtain ⟨⟨yl, -⟩, yr, -⟩ := axis_ends_spec C k.castSucc
  obtain ⟨hl, hr⟩ := next_power_signs C k
  rw [axis_power C _ yl] at hl
  rw [axis_power C _ yr] at hr
  obtain ⟨ha, hb⟩ := gateX_between C _ k (Or.inl rfl)
  obtain ⟨hc, hd⟩ := gateX_between C _ k (Or.inr rfl)
  exact ⟨sub_neg.mp (neg_of_mul_pos_left hl (sub_nonpos.mpr (ha.trans hd).le)),
    sub_neg.mp (neg_of_mul_neg_right hr (sub_nonneg.mpr (hc.trans hb).le))⟩

theorem axis_bounds :
    x (C.pos .source) ≤ leftX C i ∧ leftX C i < rightX C i ∧ rightX C i ≤ x (C.pos .sink) := by
  obtain ⟨hl, hr⟩ := axis_strictMono C
  obtain ⟨⟨-, h₁⟩, -, h₂⟩ := axis_ends_spec C i
  rw [← (axis_terminals C).1, ← (axis_terminals C).2]
  exact ⟨hl.monotone (Fin.zero_le i), h₁.trans h₂, hr.monotone (Fin.le_last i)⟩

theorem centerX_between :
    x (C.pos .source) < x (C.disk i).center ∧ x (C.disk i).center < x (C.pos .sink) := by
  obtain ⟨hl, -, hr⟩ := axis_bounds C i
  obtain ⟨⟨-, h₁⟩, -, h₂⟩ := axis_ends_spec C i
  exact ⟨hl.trans_lt h₁, h₂.trans_le hr⟩

theorem axis_width_le : rightX C i - leftX C i ≤ C.L := by
  rw [C.L_eq]
  exact sub_le_sub (axis_bounds C i).2.2 (axis_bounds C i).1

open NormedSpace
open scoped InnerProductSpace

private theorem power_along_line (O : Disk) (c u : Pt) (hu : ‖u‖ = 1) (d : ℝ) :
    O.power (d • u + c) = d ^ 2 + 2 * ⟪u, c - O.center⟫_ℝ * d + O.power c := by
  rw [Disk.power, Disk.power, dist_eq_norm, dist_eq_norm, add_sub_assoc, norm_add_sq_real,
    real_inner_smul_left, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private theorem chord_product {O : Disk} {a b c : Pt} (ha : a ∈ O.circle) (hb : b ∈ O.circle)
    (hc : c ∈ O.openDisk) (hs : c ∈ segment ℝ a b) :
    dist a c * dist b c = -O.power c := by
  have ne {p : Pt} (hp : p ∈ O.circle) : p ≠ c := by
    rintro rfl
    exact ((O.power_neg_iff _).mpr hc).ne ((O.power_eq_zero_iff _).mpr hp)
  rw [segment_symm] at hs
  have hd := (sameRay_of_mem_segment hs).normalize_eq
    (sub_ne_zero.mpr (ne hb).symm) (sub_ne_zero.mpr (ne ha))
  have ea : dist a c • normalize (a - c) + c = a := by
    rw [dist_eq_norm, norm_smul_normalize, sub_add_cancel]
  have eb : (-dist b c) • normalize (a - c) + c = b := by
    rw [← hd, dist_eq_norm', neg_smul, norm_smul_normalize, neg_sub, sub_add_cancel]
  have hq := power_along_line O c _ (norm_normalize (sub_ne_zero.mpr (ne ha)))
  have h₁ := hq (dist a c)
  have h₂ := hq (-dist b c)
  rw [ea, (O.power_eq_zero_iff _).mpr ha] at h₁
  rw [eb, (O.power_eq_zero_iff _).mpr hb] at h₂
  apply mul_left_cancel₀ (add_pos (dist_pos.mpr (ne ha)) (dist_pos.mpr (ne hb))).ne'
  linear_combination -dist b c * h₁ - dist a c * h₂

def gateDist (s : Side) : ℝ := dist (C.pos (.gate j s)) (C.contact j.castSucc.succ)

theorem gateDist_pos (s : Side) : 0 < gateDist C j s := by
  apply dist_pos.mpr
  intro e
  have hy := (congrArg y e).trans (C.axis _)
  cases s
  · exact (C.straddle j).1.ne' hy
  · exact (C.straddle j).2.ne hy

theorem gate_product (hi : i = j.castSucc ∨ i = j.succ) :
    gateDist C j upper * gateDist C j lower =
      (gateX C j - leftX C i) * (rightX C i - gateX C j) := by
  have hs := C.contact_mem_G j.castSucc.succ
  rw [DiskChain.G, tag_gate, tag_gate] at hs
  rw [gateDist, gateDist, chord_product (gate_on_incident C i j hi upper)
    (gate_on_incident C i j hi lower) (gate_contact_interior C i j hi) hs,
    axis_power C i (C.axis _), gateX, ← mul_neg, neg_sub]

theorem gate_product_le_width (hi : i = j.castSucc ∨ i = j.succ) :
    gateDist C j upper * gateDist C j lower ≤ (rightX C i - leftX C i) ^ 2 / 4 := by
  rw [gate_product C i j hi]
  linarith only [sq_nonneg ((gateX C j - leftX C i) - (rightX C i - gateX C j))]

theorem gate_product_le : gateDist C j upper * gateDist C j lower ≤ C.L ^ 2 / 4 := by
  refine (gate_product_le_width C _ j (Or.inl rfl)).trans ?_
  have hw := sub_nonneg.mpr (axis_bounds C j.castSucc).2.1.le
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ hw C.L_pos.le).mpr (axis_width_le C _))
    (by norm_num)

theorem exists_gateDist_le_half : ∃ s, gateDist C j s ≤ C.L / 2 := by
  by_contra! h
  have h₁ := mul_lt_mul_of_pos_right (h upper) (half_pos C.L_pos)
  have h₂ := mul_lt_mul_of_pos_left (h lower) (gateDist_pos C j upper)
  linarith only [h₁.trans h₂, gate_product_le C j]

end DelaunayChains.MaximalChain
