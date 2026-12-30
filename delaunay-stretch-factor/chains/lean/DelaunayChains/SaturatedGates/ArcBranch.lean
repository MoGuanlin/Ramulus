module

public import DelaunayChains.ChainReduction.RailOrder

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n)

theorem contact_mem_closedDisk {k : Fin (n + 2)} {O : Disk}
    (h : ∀ s, C.pos (tag k s) ∈ O.circle) : C.contact k ∈ O.closedDisk :=
  (convex_closedBall O.center O.radius).segment_subset
    (Metric.sphere_subset_closedBall (h upper)) (Metric.sphere_subset_closedBall (h lower))
    (C.contact_mem_G k)

theorem axis_width (i : Fin (n + 1)) : |y (C.disk i).center| < (C.disk i).radius := by
  have hne := (C.contacts i.castSucc_lt_succ).ne
  have hseg := openSegment_subset_ball_of_ne
    (contact_mem_closedDisk C (C.entrance_on i)) (contact_mem_closedDisk C (C.exit_on i))
    (fun he => hne (congrArg x he))
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (C.contact i.castSucc) (C.contact i.succ)
  have hd := Metric.mem_ball.mp (hseg hm)
  have hy : y (midpoint ℝ (C.contact i.castSucc) (C.contact i.succ)) = 0 := by
    rw [midpoint_eq_smul_add]
    change (⅟2 : ℝ) * (y (C.contact i.castSucc) + y (C.contact i.succ)) = 0
    rw [C.axis, C.axis, add_zero, mul_zero]
  rw [← sq_lt_sq₀ dist_nonneg (C.disk i).radius_pos.le, dist_sq_coordinates,
    hy, zero_sub, neg_sq] at hd
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd)
    (C.disk i).radius_pos.le

theorem tag_height_nonneg (k : Fin (n + 2)) (s : Side) :
    0 ≤ s.height (C.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero =>
    rw [tag_zero, ← C.start]
    exact ((s.height_eq_zero_iff _).mpr (C.axis _)).ge
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, ← C.finish]
      exact ((s.height_eq_zero_iff _).mpr (C.axis _)).ge
    | cast j =>
      rw [tag_gate]
      cases s
      · exact (C.straddle j).1.le
      · exact neg_nonneg.mpr (C.straddle j).2.le

theorem radial_mem_slitPlane {O : Disk} {s : Side} {p : Pt}
    (hw : |y O.center| < O.radius) (hp : p ∈ O.circle) (hy : 0 ≤ s.height p) :
    O.radial s p ∈ Complex.slitPlane := by
  have h := (O.arcPos_mem_iff s hw hp).mpr hy
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨(h.2.trans_lt (O.arcHalfAngle_spec s hw).1.2).ne,
    norm_ne_zero_iff.mp ?_⟩
  rw [O.norm_radial s p hp]
  exact O.radius_pos.ne'

theorem entrance_mem_slitPlane (i : Fin (n + 1)) (s : Side) :
    (C.disk i).radial s (C.pos (tag i.castSucc s)) ∈ Complex.slitPlane :=
  radial_mem_slitPlane (axis_width C i) (C.entrance_on i s) (tag_height_nonneg C _ s)

theorem exit_mem_slitPlane (i : Fin (n + 1)) (s : Side) :
    (C.disk i).radial s (C.pos (tag i.succ s)) ∈ Complex.slitPlane :=
  radial_mem_slitPlane (axis_width C i) (C.exit_on i s) (tag_height_nonneg C _ s)

end DelaunayChains.SaturatedGates
