import DelaunayChains.FigureMesh.RunMatch
import DelaunayChains.LabelExtension.FigureLabels

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension Set
open LimitFigure.RunTemplates (stationary)

variable (N : LimitFigureBounds)

local notation "τ" => UnitPeriod.tip (period N)
local notation "κ" => UnitPeriod.scale (period N)

theorem periodMap_eq (l : ℕ) (z : ℂ) :
    periodMap τ κ l (toPt z) = toPt ((stationary N).S l z) := by
  rw [← (period N).iterate_placement]
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, periodOrigin_eq, periodScale_eq, conjPt_toPt,
      RunTemplates.S_succ, map_add, toPt_real_mul]

theorem place_eq (l : ℕ) (z : ℂ) :
    (mainRun N).place (periodMap τ κ l (toPt z)) = toPt ((stationary N).place l z) := by
  rw [MainRun.place, mainOrigin_eq, mainScale_eq, periodMap_eq, RunTemplates.place, map_add,
    toPt_real_mul]

theorem tip_eq : (mainRun N).place τ = (figureContract N).T_tip := by
  change _ = toPt (stationary N).T
  rw [MainRun.place, mainOrigin_eq, mainScale_eq, periodTip_eq, RunTemplates.T, map_add,
    toPt_real_mul]

theorem tipStar_eq : starPt ((mainRun N).place τ) = (figureContract N).T_tip_star := by
  rw [tip_eq]
  exact starPt_toPt (stationary N).T

theorem tip_x_eq : x ((mainRun N).place τ) = (figureContract N).T_x :=
  congrArg x (tip_eq N)

theorem periodTipLabel_eq : (period N).tipLabel (outgoingLabel N) κ = (stationary N).Linf := by
  have hg := outgoing_match N (s := (period N).U.g) (right_mem_Icc.mpr (stationary N).order.2.le)
  rw [UnitPeriod.tipLabel, UnitPeriod.increment, hg.shortLabel, periodScale_eq]
  rfl

theorem tipLabel_eq :
    (mainRun N).tipLabel (P := period N) (mainLabel N) (outgoingLabel N) κ =
      (figureContract N).L_tip := by
  have hg := mainRun_match N (s := (mainRun N).run.g)
    (right_mem_Icc.mpr (FirstTrajectory.times N).1.le)
  rw [MainRun.tipLabel, hg.shortLabel, mainScale_eq, periodTipLabel_eq]
  rfl

private def position (b : ℂ × ℝ) : Pt := toPt b.1

theorem central_apex : Central.apex = toPt Qf := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  change 0 = Qf.re ∧ -1 = Qf.im
  simp [Qf]

private theorem central_sites : Central.sites N = position '' (centralFan N).sites := by
  rw [Central.sites, Central.arc, UnitFan.sites, image_insert_eq, image_image, central_apex]
  exact congrArg (insert (toPt Qf)) (image_congr fun s _ => (toPt_tangent (-s)).symm)

private theorem main_sites : (mainRun N).run.sites = position '' (stationary N).MSites := by
  rw [PositiveRun.sites_eq_union, RunTemplates.MSites, PlanarRun.sites, image_union,
    image_image, image_image]
  exact congrArg₂ Set.union (image_congr fun _ hs => (mainRun_match N hs).short)
    (image_congr fun _ hs => (mainRun_match N hs).long)

private theorem period_sites : (period N).sites = position '' (stationary N).periodSites := by
  rw [UnitPeriod.sites, ← insert_union, RunTemplates.periodSites, image_union]
  refine congrArg₂ Set.union ?_ ?_
  · rw [Switch.arc, UnitFan.sites, image_insert_eq, image_image, switch_apex]
    exact congrArg (insert (toPt (stationary N).E)) (image_congr fun s _ => (toPt_unitDir s).symm)
  · simp only [PositiveRun.sites_eq_union, RunTemplates.USites, PlanarRun.sites,
      image_union, image_image]
    refine congrArg₂ Set.union (image_congr fun s hs => ?_) (image_congr fun s hs => ?_)
    · rw [(outgoing_match N hs).short, conjPt_toPt]
      rfl
    · rw [(outgoing_match N hs).long, conjPt_toPt]
      rfl

private theorem arm_sites :
    (mainRun N).arm (period N) τ κ = position '' (stationary N).armSites := by
  rw [MainRun.arm, RunTemplates.armSites, image_union, main_sites, UnitPeriod.forwardSites,
    RunTemplates.periodsWithTip, image_insert_eq, image_insert_eq, tip_eq, image_iUnion,
    image_iUnion, period_sites]
  refine congrArg (Set.union _) (congrArg (insert (figureContract N).T_tip) ?_)
  apply iUnion_congr
  intro l
  simp only [RunTemplates.levelSites, image_image]
  exact image_congr fun b _ => place_eq N l b.1

theorem sites_eq : (mainRun N).sites (period N) τ κ = (figureContract N).Sigma := by
  change _ = position '' (stationary N).figureSites
  rw [MainRun.sites, union_assoc, RunTemplates.figureSites, image_union, image_union,
    central_sites, arm_sites, image_image, image_image]
  exact congrArg (Set.union _) (congrArg (Set.union _) (image_congr fun b _ => starPt_toPt b.1))

variable {b : ℂ × ℝ}

theorem period_label (hb : b ∈ (stationary N).periodSites) :
    ((periodTests N).label (outgoingLabel N)).val (toPt b.1) = b.2 := by
  have fan := (periodTests N).label_fan (outgoingLabel N)
  rcases hb with (rfl | ⟨θ, hθ, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have h := (fan (mem_insert ..)).trans (Switch.label_apex N _)
    rw [switch_apex] at h
    exact h
  · have ha : normal θ ∈ Switch.arc N := mem_image_of_mem _ hθ
    have h := (fan (mem_insert_of_mem _ ha)).trans (Switch.label_point N _ hθ)
    rw [← toPt_unitDir] at h
    exact h
  · have h := (periodTests N).label_site (outgoingLabel N) .short hs
    rw [(outgoing_match N hs).short, conjPt_toPt] at h
    exact h.trans (outgoing_match N hs).shortLabel
  · have h := (periodTests N).label_site (outgoingLabel N) .long hs
    rw [(outgoing_match N hs).long, conjPt_toPt] at h
    exact h.trans (outgoing_match N hs).longLabel

variable (ho : PlacementBounds (mainRun N).origin (mainRun N).scale)

local notation "Φ" => PieceLabel.val (MainRun.label (mainRun N) (mainLabel N) (outgoingLabel N)
  (periodTests N) (periodScaleBounds N) (UnitPeriod.joins (period N)) ho)

private theorem label_arm (hb : b ∈ (stationary N).armSites) : Φ (toPt b.1) = b.2 := by
  rcases (stationary N).mem_armSites_iff.mp hb with
    (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | rfl | ⟨l, c, hc, rfl⟩
  · have h := (mainRun N).label_main (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho .short hs
    rw [(mainRun_match N hs).short] at h
    exact h.trans (mainRun_match N hs).shortLabel
  · have h := (mainRun N).label_main (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho .long hs
    rw [(mainRun_match N hs).long] at h
    exact h.trans (mainRun_match N hs).longLabel
  · have h := (mainRun N).label_tip (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho
    rw [tip_eq, tipLabel_eq] at h
    exact h
  · have hz : toPt c.1 ∈ (period N).sites := by
      rw [period_sites]
      exact mem_image_of_mem position hc
    have h := (mainRun N).label_level (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho l hz
    rw [place_eq] at h
    refine h.trans ?_
    rw [tipLabel_eq, periodTipLabel_eq, period_label N hc, mainScale_eq, periodScale_eq]
    exact ((stationary N).placeLabel_eq l c.2).symm

theorem label_pair (hb : b ∈ (stationary N).figureSites) : Φ (toPt b.1) = b.2 := by
  have central := (mainRun N).label_central (mainLabel N) (outgoingLabel N) (periodTests N)
    (periodScaleBounds N) (period N).joins ho
  rcases hb with (rfl | ⟨s, hs, rfl⟩) | ha | ⟨c, hc, rfl⟩
  · have h := (central (mem_insert ..)).trans (Central.label_apex N)
    rw [central_apex] at h
    exact h
  · have ha : Central.point s ∈ Central.arc N := mem_image_of_mem _ hs
    have h := (central (mem_insert_of_mem _ ha)).trans (Central.label_point N hs)
    rw [Central.point, ← toPt_tangent] at h
    exact h
  · exact label_arm N ho ha
  · have hx : toPt c.1 ∈ (mainRun N).arm (period N) τ κ := by
      rw [arm_sites]
      exact mem_image_of_mem position hc
    have h := (mainRun N).label_star_arm (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho hx
    rw [starPt_toPt, label_arm N ho hc] at h
    exact h

theorem label_eqOn :
    EqOn Φ (figureContract N).F_label ((mainRun N).sites (period N) τ κ) := by
  intro z hz
  rw [sites_eq] at hz
  have h := label_pair N ho ((stationary N).F_mem_figureSites hz)
  change Φ z = (stationary N).F z
  simpa only [toPt.apply_symm_apply] using h

theorem boundaryLabel_eq :
    (mainRun N).boundaryLabel (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho = (figureContract N).F_label := by
  funext z
  by_cases hz : z ∈ (mainRun N).sites (period N) τ κ
  · exact ((mainRun N).boundaryLabel_sites (mainLabel N) (outgoingLabel N) (periodTests N)
      (periodScaleBounds N) (period N).joins ho hz).trans (label_eqOn N ho hz)
  · rw [MainRun.boundaryLabel, indicator_of_notMem hz]
    rw [sites_eq] at hz
    exact ((stationary N).F_eq_zero_of_notMem hz).symm

end DelaunayChains.FigureMesh
