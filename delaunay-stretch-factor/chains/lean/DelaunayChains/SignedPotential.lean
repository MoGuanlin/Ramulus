import DelaunayChains.SignedPotential.Pencil
import DelaunayChains.SignedPotential.Ends

namespace DelaunayChains.SignedPotential

noncomputable def potentialContract (S : ShootingBounds) (B : BoxBounds S) :
    Interfaces.PotentialContract S B where
  H := H B
  ends_in := ends_in B
  ends_out := ends_out B
  one_sign := one_sign B
  pencil := pencil B

end DelaunayChains.SignedPotential
