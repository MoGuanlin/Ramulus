import DelaunayChains.FigureMesh.FigureMatch
import DelaunayChains.FigureMesh.NumericAux
import DelaunayChains.FigureMesh.Extension
import DelaunayChains.FigureMesh.MeshFrame
import DelaunayChains.FigureMesh.MeshSquare
import DelaunayChains.FigureMesh.MeshCover
import DelaunayChains.FigureMesh.ChordPieces
import DelaunayChains.FigureMesh.MeshChords
import DelaunayChains.FigureMesh.ChordLabels
import DelaunayChains.FigureMesh.FigureArcs
import DelaunayChains.FigureMesh.SigmaPieces
import DelaunayChains.MeshLimit.MeshLower

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure

def CoveredExtension.meshLabels {N : LimitFigureBounds} (E : CoveredExtension N)
    (c : ProductChecks N) :
    MeshLimit.MeshLabels (E.chordSweep c) (figureContract N).F_label E.Fe where
  toEdgeLabels := E.edgeLabels c
  pieces := sigmaPieces N
  continuous := E.continuousOn
  axis_zero := E.axis_zero
  directions := E.directionalBounds

def meshContract (N : LimitFigureBounds) (c : ProductChecks N) :
    Interfaces.MeshContract N (figureContract N) :=
  let E := Classical.choice (exists_extension_and_cover N c)
  MeshLimit.chordMeshContract (figureContract N) (E.chordDisks c) (E.meshLabels c) rfl rfl rfl

end DelaunayChains.FigureMesh
