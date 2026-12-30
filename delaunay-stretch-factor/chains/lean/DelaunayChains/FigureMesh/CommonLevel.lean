import DelaunayChains.LimitFigure.MismatchSensitivity
import DelaunayChains.ExactValue.RootIdentification

namespace DelaunayChains.FigureMesh

open ODEModel

variable (S : ShootingBounds) (N : LimitFigureBounds)

theorem shooting_iff_anchored {C g q t₀ : ℝ} :
    (∃ T, IsShootingRoot S.H S.wfun C g q t₀ T) ↔
      IsAnchoredRoot N.H N.wfun N.tFam C g q ∧ N.tFam C g = t₀ := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := S.hunique C g q t₀ T hT
    exact ⟨ExactValue.shooting_isAnchored S N, ExactValue.profile_at_shooting_angle S N⟩
  · rintro ⟨hA, ht⟩
    obtain ⟨hc, hg, hq⟩ := N.hrootA_unique C g q hA
    obtain ⟨hC, hG, hQ⟩ := (ExactValue.rootContract S N).roots_agree
    rw [← ht, hc, hg, hq, ← hC, ← hG, ← hQ, ExactValue.profile_at_shooting_angle S N]
    exact ⟨S.T, S.hroot⟩

theorem anchored_maximum {C : ℝ} {y : ℝ × ℝ} (hC : C ∈ boxI) (hy : y ∈ boxB) :
    LimitFigure.N N C y ≤ S.C ∧
      (LimitFigure.N N C y = S.C ↔ C = S.C ∧ y = (S.g_star, S.q_star)) := by
  obtain ⟨hc, hg, hq⟩ := (ExactValue.rootContract S N).roots_agree
  rw [hc, hg, hq]
  exact LimitFigure.N_maximum N hC hy

theorem isGreatest_objective :
    IsGreatest (Function.uncurry (LimitFigure.N N) '' (boxI ×ˢ boxB)) S.C := by
  obtain ⟨hC, hy⟩ := boxX_proj_mem_boxIB S.hroot.1
  refine ⟨⟨(S.C, S.g_star, S.q_star), ⟨hC, hy⟩, ?_⟩, ?_⟩
  · exact (anchored_maximum S N hC hy).2.mpr ⟨rfl, rfl⟩
  · rintro _ ⟨⟨C, y⟩, ⟨hc, hb⟩, rfl⟩
    exact (anchored_maximum S N hc hb).1

end DelaunayChains.FigureMesh
