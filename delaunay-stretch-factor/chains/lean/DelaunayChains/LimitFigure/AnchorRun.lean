import DelaunayChains.LimitFigure.ProfileContinuity
import DelaunayChains.LimitFigure.RunTemplates

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

variable (fig : LimitFigureBounds) {C : ℝ}

def anchorRun (c : ℝ) : PlanarRun :=
  planarFlow (-fig.H) (fig.tFam c) fig.H (P fig.H) (2 * fig.H)

theorem anchorRun_initial (c : ℝ) :
    (anchorRun fig c).h (-fig.H) = fig.H ∧ (anchorRun fig c).A (-fig.H) = P fig.H ∧
      (anchorRun fig c).FA (-fig.H) = 2 * fig.H :=
  planarFlow_initial _ _ _ _ _

theorem isPlanarRun_anchorRun (hC : C ∈ boxI) :
    IsPlanarRun C (-fig.H) (g0_center + 1 / 10 ^ 6) (anchorRun fig C) :=
  matched_planarFlow fig hC Subset.rfl fig.hH_root.1 _ _

theorem profileStrip_control {H : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ profileStrip H) :
    p.2.2 ∈ Ioo (0 : ℝ) 1 :=
  IsControl.mem_Ioo (C := p.1) (x := p.2.1) ⟨hp.1.2.2, hp.2⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem M_eq_anchorRun : p.M = anchorRun fig p.C := rfl

end RunTemplates

end

end DelaunayChains.LimitFigure
