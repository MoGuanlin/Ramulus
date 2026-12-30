import DelaunayChains.FigureMesh.FigureArcs
import DelaunayChains.MeshLimit.SigmaCover

noncomputable section

namespace DelaunayChains.FigureMesh

open Set LimitFigure
open LimitFigure.RunTemplates (stationary stationary_periodEndpointChecks)
open MeshLimit (SigmaPieces)

variable {N : LimitFigureBounds} (p : RunTemplates N)

private def armPoint (left : Bool) (s : ℂ × ℝ) : Pt := toPt (onArm left s.1)

private theorem central_points :
    armPoint false '' (centralFan N).sites = (fanArc p none).points ∪ {fanApex p none} := by
  rw [UnitFan.sites, image_insert_eq, image_image, union_singleton]
  rfl

private theorem main_points (left : Bool) :
    armPoint left '' p.MSites =
      (shortArc p (left, none)).points ∪ (longArc p (left, none)).points := by
  rw [RunTemplates.MSites, PlanarRun.sites, image_union, image_image, image_image]
  rfl

private theorem level_points (left : Bool) (l : ℕ) :
    armPoint left '' p.levelSites l =
      ((fanArc p (some (left, l))).points ∪ {fanApex p (some (left, l))}) ∪
      ((shortArc p (left, some l)).points ∪ (longArc p (left, some l)).points) := by
  rw [RunTemplates.levelSites, image_image, RunTemplates.periodSites, image_union,
    UnitFan.sites, image_insert_eq, image_image, RunTemplates.USites, PlanarRun.sites,
    image_union, image_image, image_image, union_singleton]
  rfl

private theorem arm_points (left : Bool) :
    armPoint left '' p.armSites =
      (⋃ i, (shortArc p (left, i)).points ∪ (longArc p (left, i)).points) ∪
      (⋃ l, (fanArc p (some (left, l))).points ∪ {fanApex p (some (left, l))}) ∪
      {armPoint left (p.T, p.L)} := by
  rw [RunTemplates.armSites, image_union, main_points, RunTemplates.periodsWithTip,
    image_insert_eq, image_iUnion, ← union_singleton, iUnion_option]
  simp_rw [level_points]
  rw [iUnion_union_distrib]
  ac_rfl

private theorem iUnion_arms {ι : Type} (f : Bool × ι → Set Pt) :
    (⋃ i, f i) = (⋃ i, f (true, i)) ∪ (⋃ i, f (false, i)) := by
  rw [iUnion_prod']
  exact iSup_bool_eq

theorem sigma_eq_runs_fans :
    p.Sigma = (⋃ i, (shortArc p i).points ∪ (longArc p i).points) ∪
      (⋃ j, (fanArc p j).points ∪ {fanApex p j}) ∪ {toPt (pointStar p.T), toPt p.T} := by
  rw [RunTemplates.Sigma, RunTemplates.figureSites, image_union, image_union, image_image]
  change armPoint false '' (centralFan N).sites ∪
    (armPoint false '' p.armSites ∪ armPoint true '' p.armSites) = _
  rw [iUnion_option, iUnion_arms, iUnion_arms, central_points p, arm_points, arm_points,
    insert_eq, show toPt (pointStar p.T) = armPoint true (p.T, p.L) from rfl,
    show toPt p.T = armPoint false (p.T, p.L) from rfl]
  ac_rfl

def sigmaPieces (N : LimitFigureBounds) :
    SigmaPieces (figureContract N).Sigma (figureContract N).F_label :=
  let q := stationary N
  let hinj := (stationary_periodEndpointChecks N).injOn_fst_figureSites
  SigmaPieces.ofRunsAndFans (shortArc q) (longArc q) (fanArc q) (fanApex q)
    (toPt (pointStar q.T)) (toPt q.T) (sigma_eq_runs_fans q)
    (shortArc_bound q hinj) (longArc_bound q hinj) (fanArc_bound q hinj)

end DelaunayChains.FigureMesh
