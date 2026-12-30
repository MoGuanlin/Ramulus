import DelaunayChains.LabelExtension.RunPower
import DelaunayChains.LabelExtension.AnchoredRuns
import DelaunayChains.LabelExtension.PeriodBounds
import DelaunayChains.LabelExtension.IncomingFrame
import DelaunayChains.LabelExtension.FutureSwitch
import DelaunayChains.LabelExtension.FutureProjection
import DelaunayChains.LabelExtension.IncomingPower
import DelaunayChains.LabelExtension.OutgoingClearance
import DelaunayChains.LabelExtension.LaterDisks
import DelaunayChains.LabelExtension.LaterArc
import DelaunayChains.LabelExtension.CentralDisk
import DelaunayChains.LabelExtension.CentralClearance
import DelaunayChains.LabelExtension.FigureContacts
import DelaunayChains.LabelExtension.FigureJoins
import DelaunayChains.LabelExtension.FiniteLabels
import DelaunayChains.LabelExtension.PeriodLabels
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.RunLabelSpeed
import DelaunayChains.LabelExtension.LevelSites
import DelaunayChains.LabelExtension.LabelBounds
import DelaunayChains.LabelExtension.LevelComparison
import DelaunayChains.LabelExtension.ProductBisection
import DelaunayChains.LabelExtension.ProductTasks
import DelaunayChains.LabelExtension.ProductLeafData
import DelaunayChains.LabelExtension.ProductReplay
import DelaunayChains.LabelExtension.ProductRequests
import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.BoundaryProducts
import DelaunayChains.LabelExtension.RunRescaling
import DelaunayChains.LabelExtension.FirstTrajectory
import DelaunayChains.LabelExtension.PeriodPlacement
import DelaunayChains.LabelExtension.OutgoingPeriod
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.RunTangents
import DelaunayChains.LabelExtension.CurveMotion
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BallBounds
import DelaunayChains.LabelExtension.ProductBalls
import DelaunayChains.LabelExtension.ProjectionBounds
import DelaunayChains.LabelExtension.ProductProjection
import DelaunayChains.LabelExtension.ProductCover
import DelaunayChains.LabelExtension.ProductMargins
import DelaunayChains.LabelExtension.ProductLeaves
import DelaunayChains.LabelExtension.MollifiedExtension
import DelaunayChains.LabelExtension.FrameData
import DelaunayChains.LabelExtension.FigureBounds
import DelaunayChains.LabelExtension.OpenChord
import DelaunayChains.LabelExtension.GeneratingChords
import DelaunayChains.LabelExtension.LocalSweep
import DelaunayChains.LabelExtension.PieceSweeps
import DelaunayChains.LabelExtension.SweepTransport
import DelaunayChains.LabelExtension.SweptOpen
import DelaunayChains.LabelExtension.ClosedSweep
import DelaunayChains.LabelExtension.SweptFrontier
import DelaunayChains.LabelExtension.SweptDisks
import DelaunayChains.LabelExtension.SweptBox
import DelaunayChains.LabelExtension.PriorityCover
import DelaunayChains.LabelExtension.FixedCover

namespace DelaunayChains.LabelExtension.MainRun

open Real Set
open scoped Gradient

variable {N : LimitFigureBounds} (M : MainRun N) {P : UnitPeriod N} {τ d : Pt} {κ : ℝ}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
  (ho : PlacementBounds M.origin M.scale)
  (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))
  (bounds : ∀ p, ProductBounds (M.productRows F G τ κ p))
include h hk hj ho

theorem K_inter_axis : M.K P τ hk.pos ∩ {z | x z = 0} = Qb ∩ axialRays := by
  ext z
  constructor
  · rintro ⟨⟨hq, hn⟩, hx⟩
    exact ⟨hq, hx, le_of_not_gt fun hy => hn ((mem_sweptRegion_iff_of_axis h hk ho hj hx).mpr hy)⟩
  · rintro ⟨hq, hx, hy⟩
    exact ⟨⟨hq, fun hg => hy.not_gt ((mem_sweptRegion_iff_of_axis h hk ho hj hx).mp hg)⟩, hx⟩

theorem zeroData_eq :
    zeroData Qb (M.sweptRegion P τ hk.pos) = frontier Qb ∪ (Qb ∩ axialRays) :=
  congrArg (frontier Qb ∪ ·) (M.K_inter_axis h hk hj ho)

section

variable {M} {D : Disk} {C : Set Pt} {a b : Pt}

theorem Generator.disjoint_K (hg : M.Generator P τ hk.pos D C) :
    Disjoint D.openDisk (M.K P τ hk.pos) :=
  disjoint_sdiff_right.mono_left (hg.openDisk_subset_sweptRegion h hk ho hj)

include F G he in
theorem Chord.emptyChord_K (hc : M.Chord P τ hk.pos D a b) :
    EmptyChord (M.K P τ hk.pos) D a b := by
  obtain ⟨C, hg, _⟩ := hc.description
  have hs := M.sites_subset_K F G h hk hj ho he
  have hd := hc.emptyChord h hk ho hj
  exact ⟨hd.ne, ⟨hs hd.left_mem.1, hd.left_mem.2⟩, ⟨hs hd.right_mem.1, hd.right_mem.2⟩,
    hg.disjoint_K h hk hj ho⟩

end

section BoundaryData

include he bounds

local notation "Ψ" => boundaryLabel M F G h hk hj ho

theorem lipschitzOnWith_framed_halves :
    LipschitzOnWith K₀ Ψ ((M.rightSites P τ κ ∪ axialRays) ∪ frontier Qb) ∧
    LipschitzOnWith K₀ Ψ (((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays) ∪ frontier Qb) := by
  have add_frame {S : Set Pt} (hs : S ⊆ M.sites P τ κ)
      (hl : LipschitzOnWith K₀ Ψ (S ∪ axialRays)) :=
    lipschitzOnWith_union_frame (hs.trans (M.sites_subset_box F G h hk hj ho he))
      (fun X hX => by
        rw [M.boundaryLabel_sites F G h hk hj ho (hs hX)]
        exact M.label_abs_lt_three F G h hk hj ho he (hs hX))
      (M.boundaryLabel_rays F G h hk hj ho) (M.boundaryLabel_frame F G h hk hj ho he) hl
  obtain ⟨hr, hl⟩ := M.lipschitzOnWith_halves F G h hk hj ho he bounds
  exact ⟨add_frame inter_subset_left hr, add_frame inter_subset_left hl⟩

theorem exists_extension_of_frontier {U : Set Pt} (hf : frontier U = M.sites P τ κ)
    (ha : (Qb \ U) ∩ {X | x X = 0} ⊆ axialRays) :
    ∃ Fe : Pt → ℝ, ContinuousOn Fe (Qb \ U) ∧
      EqOn Fe (M.label F G h hk hj ho).val (M.sites P τ κ) ∧
      EqOn Fe 0 (zeroData Qb U) ∧ ContDiffOn ℝ 1 Fe (openParts Qb U) ∧
      ∀ X ∈ openParts Qb U, ‖∇ Fe X‖ < √2 := by
  obtain ⟨hr, hl⟩ := M.lipschitzOnWith_framed_halves F G h hk hj ho he bounds
  obtain ⟨Fe, hc, hs, hz, hd, hg⟩ := exists_mollified_extension_of_frame hf ha
    (M.boundaryLabel_rays F G h hk hj ho) (M.boundaryLabel_frame F G h hk hj ho he) hr hl
  exact ⟨Fe, hc, hs.trans (M.boundaryLabel_sites F G h hk hj ho), hz, hd, hg⟩

end BoundaryData

local notation "Ω" => openParts Qb (M.sweptRegion P τ hk.pos)

structure Extension (Fe : Pt → ℝ) : Prop where
  continuousOn : ContinuousOn Fe (M.K P τ hk.pos)
  eqOn_sites : EqOn Fe (M.label F G h hk hj ho).val (M.sites P τ κ)
  zero_frame : EqOn Fe 0 (frontier Qb)
  zero_rays : EqOn Fe 0 (Qb ∩ axialRays)
  contDiffOn : ContDiffOn ℝ 1 Fe Ω
  gradient_lt : ∀ z ∈ Ω, ‖∇ Fe z‖ < √2

include he bounds in
theorem exists_extension : ∃ Fe, M.Extension F G h hk hj ho Fe := by
  have ha : M.K P τ hk.pos ∩ {z | x z = 0} ⊆ axialRays := by
    rw [M.K_inter_axis h hk hj ho]
    exact inter_subset_right
  obtain ⟨Fe, hc, hs, hz, hd, hg⟩ := M.exists_extension_of_frontier F G h hk hj ho he bounds
    (M.frontier_sweptRegion h hk ho hj) ha
  rw [M.zeroData_eq h hk hj ho] at hz
  exact ⟨Fe, hc, hs, hz.mono subset_union_left, hz.mono subset_union_right, hd, hg⟩

section

variable {M F G h hk hj ho} {Fe : Pt → ℝ}

theorem Extension.tips (hf : M.Extension F G h hk hj ho Fe) :
    Fe (M.place τ) - Fe (starPt (M.place τ)) = 2 * M.tipLabel F G κ := by
  have ht := M.tip_mem_sites P τ κ
  rw [hf.eqOn_sites ht, hf.eqOn_sites (M.star_mem_sites ht), M.label_tips]

include he in
theorem Extension.exists_orderedCover (hf : M.Extension F G h hk hj ho Fe) :
    ∃ B, OrientedSquare.OrderedCover Fe Ω B :=
  OrientedSquare.exists_orderedCover (isOpen_openParts _ _)
    (M.openParts_nonempty F G h hk hj ho he) hf.contDiffOn hf.gradient_lt

end

include he bounds in
theorem exists_extension_and_cover :
    ∃ (Fe : Pt → ℝ) (B : ℕ → OrientedSquare),
      M.Extension F G h hk hj ho Fe ∧ OrientedSquare.OrderedCover Fe Ω B := by
  obtain ⟨Fe, hf⟩ := M.exists_extension F G h hk hj ho he bounds
  obtain ⟨B, hb⟩ := hf.exists_orderedCover he
  exact ⟨Fe, B, hf, hb⟩

theorem openParts_eq :
    Ω = M.K P τ hk.pos \ (M.sites P τ κ ∪ (frontier Qb ∪ (Qb ∩ axialRays))) := by
  rw [← M.zeroData_eq h hk hj ho, openParts, M.closure_sweptRegion h hk ho hj]
  ext z
  constructor
  · rintro ⟨⟨hi, hn⟩, hx⟩
    refine ⟨⟨interior_subset hi, fun hg => hn (Or.inl hg)⟩, ?_⟩
    rintro (hs | hf | ha)
    · exact hn (Or.inr hs)
    · exact hf.2 hi
    · exact hx ha.2
  · rintro ⟨hz, hn⟩
    have hi : z ∈ interior Qb := by
      by_contra hni
      exact hn (Or.inr (Or.inl ⟨subset_closure hz.1, hni⟩))
    exact ⟨⟨hi, fun hg => hg.elim hz.2 (fun hs => hn (Or.inl hs))⟩,
      fun hx => hn (Or.inr (Or.inr ⟨hz, hx⟩))⟩

include F G he in
theorem K_eq_union_closure_patch {Fe : Pt → ℝ} {B : ℕ → OrientedSquare}
    (hb : OrientedSquare.OrderedCover Fe Ω B) :
    M.K P τ hk.pos = (M.sites P τ κ ∪ (frontier Qb ∪ (Qb ∩ axialRays))) ∪
      ⋃ i, closure (OrientedSquare.patch B i) := by
  have ha : Qb ∩ axialRays ⊆ M.K P τ hk.pos := by
    rw [← M.K_inter_axis h hk hj ho]
    exact inter_subset_left
  rw [hb.iUnion_closure_patch, M.openParts_eq h hk hj ho]
  exact (union_sdiff_cancel (union_subset (M.sites_subset_K F G h hk hj ho he)
    (union_subset (M.frame_subset_K F G h hk hj ho he) ha))).symm

end DelaunayChains.LabelExtension.MainRun
