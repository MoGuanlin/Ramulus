import DelaunayDirect.Interfaces
import DelaunayDirect.EndRegions.ImmediateSupport
import DelaunayDirect.EndRegions.ProfileQueryClip
import DelaunayDirect.EndRegions.StripCrossing
import DelaunayDirect.EndRegions.StripExterior
import DelaunayDirect.EndRegions.Saturation
import DelaunayDirect.EndRegions.CenteredGain
import DelaunayDirect.EndRegions.FrozenBends
import DelaunayDirect.EndRegions.FrozenSupport
import DelaunayDirect.EndRegions.FrozenSecant
import DelaunayDirect.EndRegions.FaceCoordinates
import DelaunayDirect.EndRegions.StoppingComparison
import DelaunayDirect.EndRegions.ReplacementPrice
import DelaunayDirect.EndRegions.ClosedFace
import DelaunayDirect.EndRegions.EndPrice
import DelaunayDirect.EndRegions.EndFace
import DelaunayDirect.EndRegions.EndTrial
import DelaunayDirect.EndRegions.TableMinimum
import DelaunayDirect.EndRegions.TableInitial
import DelaunayDirect.EndRegions.TableArm
import DelaunayDirect.EndRegions.TableImages
import DelaunayDirect.EndRegions.CutRawBound
import DelaunayDirect.EndRegions.CutFace
import DelaunayDirect.EndRegions.CutTrialStrict
import DelaunayDirect.EndRegions.EndComparison

namespace DelaunayDirect.EndRegions

noncomputable def endPriceContractOfNumeric (M : MatchingRootBounds) (P : ProfileBounds M)
    (cert : EndRegionBounds M P) : Interfaces.EndPriceContract M P where
  K_end := Kend P
  entry_val _ hs := Kend_pi P hs.2.2.1
  exit_val _ hs := Kend_zero P hs.2.2.1
  end_face_mono _ _ _ _ hs hr hf hα :=
    cert.Kend_face_fixed_alpha (.of_physical hf) hs hr hα
  end_trial_mono _ _ _ _ _ _ hs hr ht :=
    cert.Iend_trial (.of_physical ht) hs hr

end DelaunayDirect.EndRegions
