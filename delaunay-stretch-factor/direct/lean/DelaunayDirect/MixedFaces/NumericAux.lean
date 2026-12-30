import DelaunayDirect.MediumAngles.NumericAux

namespace DelaunayDirect.MixedFaces

open MediumAngles

structure MixedSignCert {M : MatchingRootBounds} (P : ProfileBounds M) : Prop where
  cut : CutSign P
  clamps : ClampsSign P

end DelaunayDirect.MixedFaces
