module

public import DelaunayChains.ChainReduction.LadderComparison
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains
open Ladder Side EuclideanGeometry
open scoped Real

namespace Disk

variable (O : Disk) {u v : Pt}

theorem half_centralAngle_mem (u v : Pt) :
    ∠ u O.center v / 2 ∈ Set.Icc 0 (π / 2) :=
  ⟨div_nonneg (angle_nonneg ..) zero_le_two,
    div_le_div_of_nonneg_right (angle_le_pi ..) zero_le_two⟩

theorem chord_eq_two_mul_sin (hu : u ∈ O.circle) (hv : v ∈ O.circle) :
    dist u v = 2 * O.radius * Real.sin (∠ u O.center v / 2) := by
  obtain ⟨hl, hr⟩ := O.half_centralAngle_mem u v
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hl (hr.trans (half_le_self Real.pi_pos.le))
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_pos zero_lt_two O.radius_pos).le hs)).mp
  rw [sq (dist u v), law_cos, (O.mem_circle _).mp hu, (O.mem_circle _).mp hv,
    mul_pow, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

theorem centralAngle_pos (hu : u ∈ O.circle) (hv : v ∈ O.circle) (hne : u ≠ v) :
    0 < ∠ u O.center v := by
  refine (angle_nonneg ..).lt_of_ne fun he => hne (dist_eq_zero.mp ?_)
  rw [O.chord_eq_two_mul_sin hu hv, ← he]
  simp

theorem minorArc_le (hu : u ∈ O.circle) (hv : v ∈ O.circle) :
    O.radius * ∠ u O.center v ≤ π / 2 * dist u v := by
  obtain ⟨hl, hr⟩ := O.half_centralAngle_mem u v
  have h := Real.mul_le_sin hl hr
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ two_ne_zero, div_le_iff₀' Real.pi_pos] at h
  rw [O.chord_eq_two_mul_sin hu hv]
  refine (mul_le_mul_of_nonneg_left h O.radius_pos.le).trans_eq ?_
  ring

theorem minorArc_eq_iff (hu : u ∈ O.circle) (hv : v ∈ O.circle) (hne : u ≠ v) :
    O.radius * ∠ u O.center v = π / 2 * dist u v ↔ ∠ u O.center v = π := by
  rw [O.chord_eq_two_mul_sin hu hv]
  constructor
  · intro he
    refine (angle_le_pi ..).eq_of_not_lt fun hlt => ?_
    have h := Real.mul_lt_sin (half_pos (O.centralAngle_pos hu hv hne))
      (div_lt_div_of_pos_right hlt zero_lt_two)
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ two_ne_zero, div_lt_iff₀' Real.pi_pos] at h
    exact (mul_lt_mul_of_pos_left h O.radius_pos).ne (he.trans (by ring))
  · intro he
    rw [he, Real.sin_pi_div_two]
    ring

theorem center_between_of_horizontal_chord (hu : u ∈ O.circle) (hv : v ∈ O.circle)
    (hy : y u = y v) (hx : x u < x v) : x u < x O.center ∧ x O.center < x v := by
  have hd := ((O.mem_circle _).mp hu).trans ((O.mem_circle _).mp hv).symm
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_coordinates, dist_sq_coordinates, hy,
    add_left_inj, sq_eq_sq_iff_eq_or_eq_neg] at hd
  have he := hd.resolve_left (sub_left_inj.ne.mpr hx.ne)
  constructor <;> linarith only [he, hx]

theorem arcPos_axis_chord (s : Side) (hu : u ∈ O.circle) (hv : v ∈ O.circle)
    (yu : y u = 0) (yv : y v = 0) (hx : x u < x v) :
    O.arcPos s u = -O.arcHalfAngle s ∧ O.arcPos s v = O.arcHalfAngle s := by
  obtain ⟨hl, hr⟩ := O.center_between_of_horizontal_chord hu hv (yu.trans yv.symm) hx
  exact ⟨O.arcPos_left s hu yu hl, O.arcPos_right s hv yv hr⟩

theorem arcHalfAngle_add : O.arcHalfAngle upper + O.arcHalfAngle lower = π := by
  rw [arcHalfAngle, arcHalfAngle, height, height, neg_neg, neg_div, Real.arccos_neg,
    sub_add_cancel]

theorem arcHalfAngle_eq_pi_div_two_iff (s : Side) :
    O.arcHalfAngle s = π / 2 ↔ y O.center = 0 := by
  rw [arcHalfAngle, Real.arccos_eq_pi_div_two, div_eq_zero_iff,
    or_iff_left O.radius_pos.ne', neg_eq_zero, height_eq_zero_iff]

end Disk

namespace DiskChain

@[simp] theorem source_axis {n : ℕ} (A : DiskChain n) : y (A.pos .source) = 0 := by
  rw [← A.start, A.axis]

@[simp] theorem sink_axis {n : ℕ} (A : DiskChain n) : y (A.pos .sink) = 0 := by
  rw [← A.finish, A.axis]

variable (A : DiskChain 0)

theorem arcPos_one (s : Side) :
    (A.disk 0).arcPos s (A.pos .source) = -(A.disk 0).arcHalfAngle s ∧
    (A.disk 0).arcPos s (A.pos .sink) = (A.disk 0).arcHalfAngle s :=
  (A.disk 0).arcPos_axis_chord s A.source_on A.sink_on A.source_axis A.sink_axis A.x_lt

theorem rail_one (s : Side) :
    A.rail 0 s = 2 * (A.disk 0).radius * (A.disk 0).arcHalfAngle s := by
  change (A.disk 0).radius * ((A.disk 0).arcPos s (A.pos .sink) -
    (A.disk 0).arcPos s (A.pos .source)) = _
  rw [(A.arcPos_one s).1, (A.arcPos_one s).2]
  ring

theorem L_one (s : Side) :
    A.L = 2 * (A.disk 0).radius * Real.sin ((A.disk 0).arcHalfAngle s) := by
  have hx (p : Pt) (hp : p ∈ (A.disk 0).circle) :
      x p = x (A.disk 0).center + (A.disk 0).radius * Real.sin ((A.disk 0).arcPos s p) :=
    (congrArg x ((A.disk 0).arcPoint_arcPos s hp)).symm
  rw [A.L_eq, hx _ A.source_on, hx _ A.sink_on, (A.arcPos_one s).1, (A.arcPos_one s).2,
    Real.sin_neg]
  ring

theorem half_angle_one :
    ∠ (A.pos .source) (A.disk 0).center (A.pos .sink) / 2 =
      min ((A.disk 0).arcHalfAngle upper) ((A.disk 0).arcHalfAngle lower) := by
  let a := (A.disk 0).arcHalfAngle upper
  let b := (A.disk 0).arcHalfAngle lower
  have hs : a + b = π := (A.disk 0).arcHalfAngle_add
  have hmin : min a b ≤ π / 2 := by linarith only [hs, min_le_left a b, min_le_right a b]
  have hnonneg : 0 ≤ min a b := le_min (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  have hneg := neg_nonpos.mpr Real.pi_div_two_pos.le
  obtain ⟨hl, hr⟩ := (A.disk 0).half_centralAngle_mem (A.pos .source) (A.pos .sink)
  apply Real.injOn_sin ⟨hneg.trans hl, hr⟩ ⟨hneg.trans hnonneg, hmin⟩
  apply mul_left_cancel₀ (mul_pos zero_lt_two (A.disk 0).radius_pos).ne'
  rw [← (A.disk 0).chord_eq_two_mul_sin A.source_on A.sink_on]
  rcases min_choice a b with he | he
  · rw [he]
    exact A.L_one upper
  · rw [he]
    exact A.L_one lower

theorem P_one_eq_angle :
    A.P = (A.disk 0).radius * ∠ (A.pos .source) (A.disk 0).center (A.pos .sink) := by
  rw [A.P_one, A.rail_one, A.rail_one, ← mul_min_of_nonneg _ _
    (mul_pos zero_lt_two (A.disk 0).radius_pos).le, ← A.half_angle_one]
  ring

theorem angle_one_eq_pi_iff :
    ∠ (A.pos .source) (A.disk 0).center (A.pos .sink) = π ↔ y (A.disk 0).center = 0 := by
  rw [← div_left_inj₀ (two_ne_zero : (2 : ℝ) ≠ 0), A.half_angle_one]
  constructor
  · intro he
    apply ((A.disk 0).arcHalfAngle_eq_pi_div_two_iff upper).mp
    have h := le_min_iff.mp he.ge
    linarith only [h.1, h.2, (A.disk 0).arcHalfAngle_add]
  · intro hy
    rw [((A.disk 0).arcHalfAngle_eq_pi_div_two_iff upper).mpr hy,
      ((A.disk 0).arcHalfAngle_eq_pi_div_two_iff lower).mpr hy, min_self]

theorem P_one_le : A.P ≤ π / 2 * A.L := by
  rw [A.P_one_eq_angle]
  exact (A.disk 0).minorArc_le A.source_on A.sink_on

theorem P_one_eq_iff : A.P = π / 2 * A.L ↔ y (A.disk 0).center = 0 := by
  rw [A.P_one_eq_angle, L, (A.disk 0).minorArc_eq_iff A.source_on A.sink_on
    (dist_pos.mp A.L_pos), A.angle_one_eq_pi_iff]

def ofAxisChord (O : Disk) {u v : Pt} (hu : u ∈ O.circle) (hv : v ∈ O.circle)
    (yu : y u = 0) (yv : y v = 0) (hx : x u < x v) : DiskChain 0 where
  disk _ := O
  pos
    | .source => u
    | .gate j _ => Fin.elim0 j
    | .sink => v
  contact := ![u, v]
  start := rfl
  finish := rfl
  axis := Fin.forall_fin_two.mpr ⟨yu, yv⟩
  source_on := hu
  sink_on := hv
  crossing j := Fin.elim0 j
  straddle j := Fin.elim0 j
  contact_mem j := Fin.elim0 j
  centers := Fin.strictMono_iff_lt_succ.mpr fun j => Fin.elim0 j
  contacts := Fin.strictMono_iff_lt_succ.mpr (Fin.forall_fin_one.mpr hx)
  ordered := by
    refine Fin.forall_fin_one.mpr fun s => ?_
    change O.arcPos s u ≤ O.arcPos s v
    obtain ⟨hl, hr⟩ := O.arcPos_axis_chord s hu hv yu yv hx
    rw [hl, hr]
    exact neg_le_self (Real.arccos_nonneg _)

def unitDiameter : DiskChain 0 :=
  ofAxisChord ⟨0, 1, zero_lt_one⟩ (u := !₂[-1, 0]) (v := !₂[1, 0])
    (by rw [← Disk.power_eq_zero_iff, Disk.power, dist_sq_coordinates]; simp [x, y])
    (by rw [← Disk.power_eq_zero_iff, Disk.power, dist_sq_coordinates]; simp [x, y])
    rfl rfl (by norm_num [x])

@[simp] theorem unitDiameter_L : unitDiameter.L = 2 := by
  rw [L_eq]
  change (1 : ℝ) - -1 = 2
  norm_num

@[simp] theorem unitDiameter_P : unitDiameter.P = π := by
  rw [unitDiameter.P_one_eq_iff.mpr rfl, unitDiameter_L, div_mul_cancel₀ _ two_ne_zero]

end DiskChain

variable {U : ℝ}

theorem one_disk_level_iff : (∀ A : DiskChain 0, A.P ≤ U * A.L) ↔ π / 2 ≤ U := by
  constructor
  · intro h
    rw [div_le_iff₀ zero_lt_two]
    simpa using h DiskChain.unitDiameter
  · exact fun h A => A.P_one_le.trans (mul_le_mul_of_nonneg_right h A.L_pos.le)

theorem ChainInequality.pi_div_two_le (hU : ChainInequality U) : π / 2 ≤ U :=
  one_disk_level_iff.mp (hU 0)

theorem ChainInequality.one_lt (hU : ChainInequality U) : 1 < U := by
  have h : 1 < π / 2 := by simpa using Real.sin_lt Real.pi_div_two_pos
  exact h.trans_le hU.pi_div_two_le

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {u v : S}

theorem d_D_lt_of_adj (hU : ChainInequality U) (he : D.graph.Adj u v) :
    d_D D u v < U * dist u v := by
  rw [d_D_of_adj D u v he]
  exact lt_mul_of_one_lt_left (dist_pos.mpr he.ne) hU.one_lt

theorem d_D_le_of_aligned (hU : ChainInequality U)
    (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) :
    d_D D u v ≤ U * dist u v := by
  by_cases he : D.graph.Adj u v
  · exact (D.d_D_lt_of_adj hU he).le
  · exact D.d_D_le_of_aligned_nonadj hU hu hv hx hs he

end DelaunayTriangulation
end DelaunayChains
