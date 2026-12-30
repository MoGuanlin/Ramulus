import DelaunayChains.Switches.Ends
import DelaunayChains.Switches.SwitchCentralContact

namespace DelaunayChains.Switches

open ODEModel Interfaces

theorem half_pi_lt_level (S : ShootingBounds) : L_pi2 < S.C := by
  refine lt_trans ?_ S.hC_lo
  unfold L_pi2 C_lo18
  linarith only [Real.pi_lt_d2]

noncomputable def criterionOfOneSign {S : ShootingBounds} (B : BoxBounds S)
    (slide : ∀ σ γ ψ, MonotoneOn (potential B σ γ ψ) {θ | SignedDomain σ γ ψ θ}) :
    SignedPotentialCriterion S.C where
  H := potential B
  ends_in σ γ _ h := ends_in_of_monotone B h (slide σ γ γ)
  ends_out σ γ _ h := ends_out_of_monotone B h (slide σ γ (-γ))
  one_sign σ γ ψ _ _ h₁ h₂ h := slide σ γ ψ h₁ h₂ h
  change_sign := change_sign B
  pencil := pencil B

end DelaunayChains.Switches
