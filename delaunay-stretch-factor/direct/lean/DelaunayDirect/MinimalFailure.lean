import DelaunayDirect.Interfaces
import DelaunayDirect.MinimalFailure.ApexReduction
import DelaunayDirect.MinimalFailure.ScaledWords
import DelaunayDirect.MinimalFailure.Rescaling
import DelaunayDirect.MinimalFailure.CompactWords
import DelaunayDirect.MinimalFailure.ZeroWidth
import DelaunayDirect.MinimalFailure.NormalizedExcess
import DelaunayDirect.MinimalFailure.Projection
import DelaunayDirect.MinimalFailure.Rotation
import DelaunayDirect.MinimalFailure.Heights
import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.DirectionDerivatives
import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.SuffixPrices
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceMoments
import DelaunayDirect.MinimalFailure.FaceDifferential
import DelaunayDirect.MinimalFailure.TightGuard
import DelaunayDirect.MinimalFailure.FaceInterpolation
import DelaunayDirect.MinimalFailure.TightResidual
import DelaunayDirect.MinimalFailure.JumpPropagation
import DelaunayDirect.MinimalFailure.JumpPolar
import DelaunayDirect.MinimalFailure.JumpReconstruction
import DelaunayDirect.MinimalFailure.JumpGroups
import DelaunayDirect.MinimalFailure.JumpLabels
import DelaunayDirect.MinimalFailure.JumpFeasibility
import DelaunayDirect.MinimalFailure.JumpResiduals
import DelaunayDirect.MinimalFailure.JumpSupport
import DelaunayDirect.MinimalFailure.JumpRank
import DelaunayDirect.MinimalFailure.OneSidedTest
import DelaunayDirect.MinimalFailure.SlackHeight
import DelaunayDirect.MinimalFailure.TrialVariation
import DelaunayDirect.MinimalFailure.TrialDirections
import DelaunayDirect.MinimalFailure.TrialDerivatives
import DelaunayDirect.MinimalFailure.SaturatedTrial
import DelaunayDirect.MinimalFailure.AngleEquations
import DelaunayDirect.MinimalFailure.TightAngleEquations
import DelaunayDirect.MinimalFailure.RecordPropagation
import DelaunayDirect.MinimalFailure.MinimumRecord
import DelaunayDirect.MinimalFailure.RecordConverse
import DelaunayDirect.MinimalFailure.FaceBudget

namespace DelaunayDirect.MinimalFailure

theorem minimalFailureContract : Interfaces.MinimalFailureContract where
  zero_residual_min_failure := by
    intro V hV _ W hf
    obtain ⟨p, d, h, least⟩ := minimum_record hV W hf
    exact ⟨h.word, h.face_count.trans_le (least.2 ⟨W, hf, rfl⟩), h.word_alternating,
      h.failure, h.strict_moves⟩

end DelaunayDirect.MinimalFailure
