import DelaunayChains.SaturatedGates.GateSaturation
import DelaunayChains.SignedCriterion

namespace DelaunayChains.SaturatedGates

theorem criterionContract : Interfaces.CriterionContract where
  sufficiency := fun caps {_U} hU crit =>
    SignedCriterion.sufficiency_of_saturation caps
      (fun _N _n _C hn hP _hbal _hgate _hrail => isSigned_of_maximal caps hn hP)
      hU crit

end DelaunayChains.SaturatedGates
