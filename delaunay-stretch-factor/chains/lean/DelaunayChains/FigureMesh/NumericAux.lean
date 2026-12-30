import DelaunayChains.FigureMesh.RunMatch
import DelaunayChains.LabelExtension.ProductLeaves

namespace DelaunayChains.FigureMesh

open LimitFigure.RunTemplates (stationary)
open LabelExtension

structure ProductChecks (N : LimitFigureBounds) : Prop where
  short_lo : -76 / 1000 < ((stationary N).M.A (stationary N).g).im
  long_hi : ((stationary N).M.Y (stationary N).g).im < -817 / 1000
  origin_x_lo : 509 / 1000 < (stationary N).O.re
  origin_y_hi : (stationary N).O.im < -321 / 1000
  scale_hi : (stationary N).R < 592 / 1000
  bounds : ∀ p : BoundaryProduct, ProductBounds
    ((mainRun N).productRows (P := period N) (mainLabel N) (outgoingLabel N)
      (period N).tip (period N).scale p)

end DelaunayChains.FigureMesh
