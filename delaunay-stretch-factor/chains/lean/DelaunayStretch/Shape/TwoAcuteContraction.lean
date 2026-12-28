module

public import DelaunayStretch.Shape.AcuteWedgeCurvature
public import DelaunayStretch.UpperBound.Projections.WingSelection

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Real Side SignedCircleCosts

variable {n m : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))}
  {i : Fin (n + 1)} {j : Fin n} {a b φ ψ ρ k : ℝ}

def HasPositiveOutwardVariation (C : DiskChain n) (l : Fin (n + 2))
    (marks : Finset (Fin (n + 1))) (k : ℝ) : Prop :=
  ∃ (V : C.OutwardVariation l) (M : C.Motion ℝ),
    V.RealizedBy M marks ∧ V.Smooth ∧ V.PositiveAtStationary k

theorem Eligible.hasPositiveOutwardVariation (he : C.Eligible i)
    (hb : C.Admissible m marks) (hc : C.HasPureLabels) (hk : 0 < k) :
    C.HasPositiveOutwardVariation i.castSucc marks k :=
  ⟨_, _, he.outwardMark_realizedBy hb hc, he.smooth_outwardMark,
    he.positiveAtStationary_outwardMark hk⟩

theorem IsStump.hasPositiveOutwardVariation (hs : C.IsStump i) (hi : i ≠ 0)
    (hb : C.Admissible m marks) (hc : C.HasPureLabels) (hk : 0 < k)
    (ha : C.thetaIn i < π / 2) (ht : k ≤ cos (C.phiIn i)) :
    C.HasPositiveOutwardVariation i.castSucc marks k := by
  by_cases hm : i ∈ marks
  · exact (hb.eligible i hm).hasPositiveOutwardVariation hb hc hk
  refine ⟨_, _, hs.outwardStump_realizedBy hi hb hm hc, C.smooth_outwardStump hi,
    C.positiveAtStationary_outwardStump hi ha hk ?_⟩
  rw [(C.diskGates i).entrance.normal_eq_of_width_pos (C.h_entrance_pos hi)]
  exact ht

theorem IsWedge.hasPositiveOutwardVariation (hw : C.IsWedge i)
    (hb : C.Admissible m marks) (hc : C.HasPureLabels) (ha : C.thetaIn i < π / 2)
    (hy : 2 * C.h i.castSucc / 3 ≤ C.h i.succ) (k : ℝ) :
    C.HasPositiveOutwardVariation i.castSucc marks k := by
  obtain ⟨V, M, hr, hs, hp⟩ := hw.exists_realized_outwardVariation_of_acute hb hc ha hy
  exact ⟨V, M, hr, hs, hp k⟩

theorem Admissible.contracting_wedge_of_no_positive_variation (hb : C.Admissible m marks)
    (hc : C.HasPureLabels) (hi : i ≠ 0)
    (g : GateAt C i.castSucc (C.disk i) a φ) (ha : a < π / 2)
    (hρ : 0 < ρ) (ht : 1 / ρ ≤ cos φ)
    (hn : ¬ C.HasPositiveOutwardVariation i.castSucc marks ρ⁻¹) :
    C.IsWedge i ∧ C.h i.succ < 2 * C.h i.castSucc / 3 := by
  obtain ⟨rfl, rfl⟩ := g.unique (C.diskGates i).entrance
  have hw : C.IsWedge i := by
    refine (C.isStump_or_isWedge i).resolve_left fun hs => hn ?_
    exact hs.hasPositiveOutwardVariation hi hb hc (inv_pos.mpr hρ) ha
      (by rwa [← one_div])
  exact ⟨hw, lt_of_not_ge fun hy => hn (hw.hasPositiveOutwardVariation hb hc ha hy _)⟩

theorem Admissible.left_contracting_wedge_of_no_positive_variation (hb : C.Admissible m marks)
    (hc : C.HasPureLabels) (hi : i ≠ Fin.last n)
    (g : GateAt C i.succ (C.disk i) b φ) (ha : π - b < π / 2)
    (hρ : 0 < ρ) (ht : 1 / ρ ≤ cos φ)
    (hn : ¬ (C.symmetry .reverse).HasPositiveOutwardVariation i.succ.rev
      (Symmetry.reverse.mapMarks marks) ρ⁻¹) :
    C.IsWedge i ∧ C.h i.castSucc < 2 * C.h i.succ / 3 := by
  have hi' : i.rev ≠ 0 := by rwa [Fin.rev_ne_iff, Fin.rev_zero]
  have g' : GateAt (C.symmetry .reverse) i.rev.castSucc
      ((C.symmetry .reverse).disk i.rev) (π - b) φ := by
    simpa only [Fin.rev_succ, C.symmetry_disk, Symmetry.reverse_index, Fin.rev_rev] using
      g.reverse
  rw [Fin.rev_succ] at hn
  obtain ⟨hw, hy⟩ := (hb.symmetry .reverse).contracting_wedge_of_no_positive_variation
    (hc.symmetry .reverse) hi' g' ha hρ ht hn
  refine ⟨(C.isWedge_symmetry_iff .reverse i).mp hw, ?_⟩
  simpa only [C.symmetry_h, Symmetry.reverse_index, Fin.rev_succ, Fin.rev_castSucc,
    Fin.rev_rev] using hy

theorem IsWedge.zero_rail_or (hw : C.IsWedge i) :
    C.rail i upper = 0 ∨ C.rail i lower = 0 := by
  obtain ⟨s, hz⟩ := hw
  cases s
  · exact .inl hz
  · exact .inr hz

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem no_positive_variation_in_one_view (l : Fin (n + 2)) :
    ¬ (C.symmetry .reverse).HasPositiveOutwardVariation l.rev
        (Symmetry.reverse.mapMarks marks) (B_m m)⁻¹ ∨
      ¬ C.HasPositiveOutwardVariation l marks (B_m m)⁻¹ := by
  rw [← not_and_or]
  rintro ⟨⟨A, L, hl, ha, hp⟩, ⟨B, R, hr, hb, hq⟩⟩
  exact h.not_jointlyAdmissible_of_positive ha hb hp hq
    (hl.jointlyAdmissible hr h.admissible)

theorem two_acute_contracting_wedge
    (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
    (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ)
    (hl : π - b < π / 2) (hr : a < π / 2) :
    C.IsWedge j.castSucc ∧ C.h j.castSucc.castSucc < 2 * C.h j.castSucc.succ / 3 ∨
    C.IsWedge j.succ ∧ C.h j.succ.succ < 2 * C.h j.castSucc.succ / 3 := by
  have ht := h.one_div_le_cos gl gr hl hr
  have hρ := B_m_pos h.one_le_budget
  rcases h.no_positive_variation_in_one_view j.castSucc.succ with hn | hn
  · rw [← gr.normalAngle_eq, gl.normalAngle_eq] at ht
    exact .inl (h.admissible.left_contracting_wedge_of_no_positive_variation h.pure_labels
      j.castSucc_ne_last gl hl hρ ht hn)
  · right
    rw [← Fin.castSucc_succ] at gr hn ⊢
    exact h.admissible.contracting_wedge_of_no_positive_variation h.pure_labels
      j.succ_ne_zero gr hr hρ ht hn

theorem two_acute_contraction_unconditional : UpperClosure.TwoAcuteContraction C := by
  intro j b a φ gl gr hl hr
  exact (h.two_acute_contracting_wedge gl gr hl hr).imp
    (fun t => ⟨t.1.zero_rail_or, t.2⟩) (fun t => ⟨t.1.zero_rail_or, t.2⟩)

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
