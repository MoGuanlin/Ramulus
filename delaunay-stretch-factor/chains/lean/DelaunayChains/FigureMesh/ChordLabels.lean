import DelaunayChains.FigureMesh.MeshChords

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension
open LimitFigure.RunTemplates (stationary stationary_periodEndpointChecks)

theorem starPt_eq_mapPt (a : Pt) : starPt a = mapPt pointStar a := by
  rw [mapPt, ← starPt_toPt, toPt.apply_symm_apply]

variable {N : LimitFigureBounds} {D : Disk} {a b : Pt}

theorem calibrated_chord (h : GeneratingChord N D a b) :
    ∃ D', (stationary N).GeneratingChord D' a b := by
  induction h with
  | central hs =>
    rw [central_apex, Central.point, ← toPt_tangent]
    exact ⟨_, .central hs⟩
  | main hs =>
    rw [(mainRun_match N hs).short, (mainRun_match N hs).long]
    exact ⟨_, .initial hs⟩
  | switch l hθ =>
    rw [MainRun.levelMap, MainRun.levelMap, switch_apex, ← toPt_unitDir, place_eq, place_eq]
    exact ⟨_, .switch l hθ⟩
  | outgoing l hs =>
    rw [MainRun.levelMap, MainRun.levelMap, (outgoing_match N hs).short,
      (outgoing_match N hs).long, conjPt_toPt, conjPt_toPt, place_eq, place_eq]
    exact ⟨_, .periodic l hs⟩
  | star _ ih =>
    obtain ⟨D', h'⟩ := ih
    rw [starPt_eq_mapPt, starPt_eq_mapPt]
    exact ⟨_, h'.reflected⟩

theorem generating_label_le (h : GeneratingChord N D a b) :
    |(figureContract N).F_label a - (figureContract N).F_label b| ≤ dist a b := by
  obtain ⟨_, hc⟩ := calibrated_chord h
  exact (stationary_periodEndpointChecks N).F_label_chord hc

theorem CoveredExtension.edgeLabels (E : CoveredExtension N) (c : ProductChecks N) :
    MeshLimit.EdgeLabels (E.chordSweep c) (figureContract N).F_label E.Fe where
  chord_le e he := by
    obtain ⟨_, hc⟩ := (E.mem_chordSweep_pairs_iff c).mp he
    exact generating_label_le hc
  agrees := E.agrees
  frame_zero := E.frame_zero

end DelaunayChains.FigureMesh
