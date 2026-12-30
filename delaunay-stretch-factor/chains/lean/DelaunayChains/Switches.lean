import DelaunayChains.Switches.Criterion
import DelaunayChains.Switches.SlideMonotone

namespace DelaunayChains.Switches

open Interfaces

noncomputable def switchContract (S : ShootingBounds) (B : BoxBounds S) :
    SwitchContract S B where
  criterion _ := criterionOfOneSign B (one_sign B)

theorem switchContract_H {S : ShootingBounds} (B : BoxBounds S)
    (P : PotentialContract S B) :
    ((switchContract S B).criterion P).H = potential B := rfl

end DelaunayChains.Switches
