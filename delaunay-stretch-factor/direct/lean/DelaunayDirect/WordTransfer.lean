import DelaunayDirect.WordTransfer.FanRoot
import DelaunayDirect.WordTransfer.MatchSystem
import DelaunayDirect.WordTransfer.MatchIsolation
import DelaunayDirect.WordTransfer.ReducedAndCap
import DelaunayDirect.WordTransfer.CapFaceDerivative
import DelaunayDirect.WordTransfer.CapStability
import DelaunayDirect.WordTransfer.Supremum
import DelaunayDirect.WordTransfer.SectionEdges
import DelaunayDirect.WordTransfer.QueryFrame
import DelaunayDirect.WordTransfer.SideParameters
import DelaunayDirect.WordTransfer.SideState
import DelaunayDirect.WordTransfer.VertexIncidence
import DelaunayDirect.WordTransfer.SharedSide
import DelaunayDirect.WordTransfer.InteriorEdge
import DelaunayDirect.WordTransfer.SectionFace
import DelaunayDirect.WordTransfer.SectionComparison
import DelaunayDirect.WordTransfer.SectionCover
import DelaunayDirect.WordTransfer.SectionAssembly
import DelaunayDirect.WordTransfer.FinalBounds

namespace DelaunayDirect.WordTransfer

open DirectModel Interfaces

variable {C : ℝ}

theorem upper_bound_of_two_sign_price (hmin : MinimalFailureContract) (hsat : SaturationContract)
    (hcap : ∀ W : PhysWord, W.PassesAt U0_cap)
    (hlo : C_lo15 < C) (hhi : C < C_hi15) (K : TwoSignPrice C) :
    DelaunayUpperBound C := by
  obtain ⟨hl, hu⟩ := test_range_of_enclosure hlo hhi
  have hC : 1 < C := lt_trans (by norm_num : (1 : ℝ) < 159 / 100) hl
  exact direct_upper_bound hC (all_pass_of_reduction hmin hsat hcap hl.le hu.le K)

theorem exact_stretch_of_two_sign_price (hmin : MinimalFailureContract) (hsat : SaturationContract)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Cap.FaceBounds H) (ht : Cap.TrialMono H)
    (hlo : C_lo15 < C) (hhi : C < C_hi15) (K : TwoSignPrice C) (lower : DelaunayGPWitnesses C) :
    C_D = C ∧ C_D_gp = C ∧ C_lo15 < C_D ∧ C_D < C_hi15 := by
  have upper := upper_bound_of_two_sign_price hmin hsat (cap_U0_of_trial_mono hf ht) hlo hhi K
  exact exact_stretch_of_bounds upper lower hlo hhi

def transferContract : TransferContract where
  cap_U0 := cap_U0
  reduced_passes := @reduced_passes
  direct_upper_bound := @direct_upper_bound

end DelaunayDirect.WordTransfer
