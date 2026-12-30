module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySides
public import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap EuclideanGeometry TerminalRefinement

namespace Separator

variable (d : Separator) {X Y : ℂ}

theorem mem_line_iff_sideDet_eq_zero : X ∈ line[ℝ, d.L, d.U] ↔ sideDet d.L d.U X = 0 := by
  refine ⟨sideDet_eq_zero_of_mem_line, fun h => ?_⟩
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨(X.im - d.L.im) / (d.U.im - d.L.im), ?_⟩
  have hn := d.height_pos.ne'
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im] at h
  apply Complex.ext <;>
    simp only [lineMap_apply_module', Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul]
  · field_simp
    linarith only [h]
  · rw [div_mul_cancel₀ _ hn, sub_add_cancel]

theorem sOppSide_of_sideDet (hx : 0 < sideDet d.L d.U X) (hy : sideDet d.L d.U Y < 0) :
    line[ℝ, d.L, d.U].SOppSide X Y := by
  refine ⟨AffineSubspace.wOppSide_iff_exists_wbtw.mpr ?_,
    d.mem_line_iff_sideDet_eq_zero.not.mpr hx.ne', d.mem_line_iff_sideDet_eq_zero.not.mpr hy.ne⟩
  have hp := sub_pos.mpr (hy.trans hx)
  let t := sideDet d.L d.U X / (sideDet d.L d.U X - sideDet d.L d.U Y)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hx hp).le, (div_le_one hp).mpr (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hy.le))⟩
  refine ⟨lineMap X Y t, d.mem_line_iff_sideDet_eq_zero.mpr ?_,
    mem_segment_iff_wbtw.mp (lineMap_mem_segment ℝ X Y ht)⟩
  rw [sideDet_lineMap]
  dsimp only [t]
  field_simp
  ring

end Separator

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem dist_vertex_center (i : C.Vertex) : dist (C.vertex i) C.center = C.radius :=
  Metric.mem_sphere.mp (circleMap_mem_sphere _ C.radius_pos.le _)

theorem hull_subset_closedBall : C.hull ⊆ Metric.closedBall C.center C.radius := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨k, rfl⟩
  exact Metric.mem_closedBall.mpr (C.dist_vertex_center k).le

theorem side_endpoints_ne (i : C.Vertex) : C.vertex i ≠ C.vertex (i + 1) := by
  rw [← dist_pos, vertex, vertex, C.ordered.dist_eq_chord _ C.radius_pos]
  exact chord_pos C.radius_pos (C.ordered.gap_mem _)

theorem mem_side_of_mem_line (i : C.Vertex) {X : ℂ} (hx : X ∈ C.hull)
    (hl : X ∈ line[ℝ, C.vertex i, C.vertex (i + 1)]) :
    X ∈ segment ℝ (C.vertex i) (C.vertex (i + 1)) := by
  have hc : Collinear ℝ ({C.vertex i, X, C.vertex (i + 1)} : Set ℂ) := by
    rw [insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hl
  exact (hc.wbtw_of_dist_eq_of_dist_le (C.dist_vertex_center i)
    (Metric.mem_closedBall.mp (C.hull_subset_closedBall hx)) (C.dist_vertex_center _)
    (C.side_endpoints_ne i)).mem_segment

theorem rotate_gap (i : C.Vertex) :
    circleMap 0 1 (gap C.θ i) * (C.vertex i - C.center) = C.vertex (i + 1) - C.center := by
  rw [vertex, vertex, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul,
    one_mul, gap, sub_add_cancel]
  split
  · subst i
    rw [periodic_circleMap, Fin.last_add_one]
  · rfl

theorem rotate_complement_gap (i : C.Vertex) :
    circleMap 0 1 (2 * π - gap C.θ i) * (C.vertex (i + 1) - C.center) =
      C.vertex i - C.center := by
  rw [← C.rotate_gap, ← mul_assoc, circleMap_zero_mul, one_mul, sub_add_cancel,
    ← zero_add (2 * π), periodic_circleMap]
  simp [circleMap_zero]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

theorem exit_endpoints :
    (D.cell j.castSucc).vertex (D.cell j.castSucc).exit = (D.separator j).L ∧
    (D.cell j.castSucc).vertex ((D.cell j.castSucc).exit + 1) = (D.separator j).U := by
  obtain ⟨hl, hu⟩ := D.vertexMap_exit_endpoints j
  simpa only [D.develop_vertexMap, D.develop_joinLower, D.develop_joinUpper] using
    And.intro (congrArg D.develop hl) (congrArg D.develop hu)

theorem entry_endpoints :
    (D.cell j.succ).vertex (D.cell j.succ).entry = (D.separator j).U ∧
    (D.cell j.succ).vertex ((D.cell j.succ).entry + 1) = (D.separator j).L := by
  obtain ⟨hu, hl⟩ := D.vertexMap_entry_endpoints j
  simpa only [D.develop_vertexMap, D.develop_joinLower, D.develop_joinUpper] using
    And.intro (congrArg D.develop hu) (congrArg D.develop hl)

variable {X Y : ℂ}

theorem sideDet_nonneg_of_mem_exit_cell (hx : X ∈ (D.cell j.castSucc).hull) :
    0 ≤ sideDet (D.separator j).L (D.separator j).U X := by
  rw [← (D.exit_endpoints j).1, ← (D.exit_endpoints j).2]
  exact (D.cell j.castSucc).ordered.sideDet_nonneg _ (D.cell j.castSucc).radius_pos _ hx

theorem sideDet_nonpos_of_mem_entry_cell (hy : Y ∈ (D.cell j.succ).hull) :
    sideDet (D.separator j).L (D.separator j).U Y ≤ 0 := by
  rw [← neg_nonneg, ← sideDet_swap, ← (D.entry_endpoints j).1, ← (D.entry_endpoints j).2]
  exact (D.cell j.succ).ordered.sideDet_nonneg _ (D.cell j.succ).radius_pos _ hy

theorem wOppSide_hulls (hx : X ∈ (D.cell j.castSucc).hull) (hy : Y ∈ (D.cell j.succ).hull) :
    line[ℝ, (D.separator j).L, (D.separator j).U].WOppSide X Y := by
  rcases (D.sideDet_nonneg_of_mem_exit_cell j hx).eq_or_lt with he | hp
  · exact AffineSubspace.wOppSide_of_left_mem _
      ((D.separator j).mem_line_iff_sideDet_eq_zero.mpr he.symm)
  rcases (D.sideDet_nonpos_of_mem_entry_cell j hy).eq_or_lt with he | hn
  · exact AffineSubspace.wOppSide_of_right_mem _
      ((D.separator j).mem_line_iff_sideDet_eq_zero.mpr he)
  exact ((D.separator j).sOppSide_of_sideDet hp hn).wOppSide

def exitAngle : ℝ := oppositeAngle (D.cell j.castSucc).θ (D.cell j.castSucc).exit

def entryAngle : ℝ := oppositeAngle (D.cell j.succ).θ (D.cell j.succ).entry

theorem exitAngle_mem : D.exitAngle j ∈ Ioo 0 π :=
  (D.cell j.castSucc).ordered.oppositeAngle_mem _

theorem entryAngle_mem : D.entryAngle j ∈ Ioo 0 π :=
  (D.cell j.succ).ordered.oppositeAngle_mem _

def StrictlyLegal : Prop := ∀ j, D.exitAngle j + D.entryAngle j < π

theorem strictlyLegal_singleton (D : AuxiliaryDevelopment 0) : D.StrictlyLegal :=
  fun j => Fin.elim0 j

private theorem rotations_eq_iff {L U c c' z z' : ℂ} (hne : L ≠ U)
    (hz : z * (L - c) = U - c) (hz' : z' * (L - c') = U - c') :
    z = z' ↔ c = c' := by
  have h : (z - 1) * (L - c) = U - L := by
    rw [sub_mul, one_mul, hz, sub_sub_sub_cancel_right]
  have h' : (z' - 1) * (L - c') = U - L := by
    rw [sub_mul, one_mul, hz', sub_sub_sub_cancel_right]
  have hn := h.trans_ne (sub_ne_zero.mpr hne.symm)
  have he := h.trans h'.symm
  constructor
  · rintro rfl
    exact sub_right_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul hn) he)
  · rintro rfl
    exact sub_left_inj.mp (mul_right_cancel₀ (right_ne_zero_of_mul hn) he)

theorem tie_iff_center_eq :
    D.exitAngle j + D.entryAngle j = π ↔ (D.cell j.castSucc).center = (D.cell j.succ).center := by
  have he := (D.cell j.castSucc).rotate_gap (D.cell j.castSucc).exit
  have hi := (D.cell j.succ).rotate_complement_gap (D.cell j.succ).entry
  rw [(D.exit_endpoints j).1, (D.exit_endpoints j).2] at he
  rw [(D.entry_endpoints j).1, (D.entry_endpoints j).2] at hi
  rw [← rotations_eq_iff (D.separator j).ne he hi, exitAngle, entryAngle,
    oppositeAngle, oppositeAngle]
  have hg := (D.cell j.castSucc).ordered.gap_mem (D.cell j.castSucc).exit
  have hh := (D.cell j.succ).ordered.gap_mem (D.cell j.succ).entry
  constructor
  · intro h
    exact congrArg (circleMap 0 1) (by linarith only [h])
  · intro h
    have heq := eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith only [hg.1, hh.1], by linarith only [hg.2, hh.2]⟩) h
    linarith only [heq]

theorem same_circle_of_tie (h : D.exitAngle j + D.entryAngle j = π) :
    (D.cell j.castSucc).center = (D.cell j.succ).center ∧
    (D.cell j.castSucc).radius = (D.cell j.succ).radius := by
  have hc := (D.tie_iff_center_eq j).mp h
  refine ⟨hc, ?_⟩
  rw [← (D.cell j.castSucc).dist_vertex_center (D.cell j.castSucc).exit,
    ← (D.cell j.succ).dist_vertex_center ((D.cell j.succ).entry + 1),
    (D.exit_endpoints j).1, (D.entry_endpoints j).2, hc]

end AuxiliaryDevelopment

structure AuxiliaryTest (n : ℕ) extends AuxiliaryDevelopment n where
  strictlyLegal : toAuxiliaryDevelopment.StrictlyLegal

namespace AuxiliaryTest

def singleton (D : AuxiliaryDevelopment 0) : AuxiliaryTest 0 :=
  ⟨D, D.strictlyLegal_singleton⟩

variable {n : ℕ} (T : AuxiliaryTest n)

def distance : ℝ := T.boundary.terminalDistance T.develop

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice
