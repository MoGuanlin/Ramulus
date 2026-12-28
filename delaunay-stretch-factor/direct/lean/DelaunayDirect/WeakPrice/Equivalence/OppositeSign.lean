module

public import DelaunayDirect.WeakPrice.Equivalence.EqualSignBoundary
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

namespace SaturatedPrice

open Real Set

variable {P V σ μ τ e a b r s : ℝ} {w : ℝ → ℝ → ℝ}

theorem Δ_sub (σ μ τ e a b : ℝ) :
    Δ σ τ e b - Δ σ μ e a = Δ μ τ a b :=
  sub_sub_sub_cancel_right _ _ _

theorem dist_chordMark (φ ψ e b r s : ℝ) :
    dist (chordMark φ e r) (chordMark ψ b s) = markDistance (ψ - φ) e b r s := by
  calc
    _ = ‖Complex.exp (φ * Complex.I) * (chordMark φ e r - chordMark ψ b s)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, dist_eq_norm]
    _ = _ := by
      rw [mul_sub, exp_mul_chordMark_self, exp_mul_chordMark, markDistance, neg_sub]

theorem AdmissiblePair.exists_markDistance_add (p : AdmissiblePair σ μ e a)
    (q : AdmissiblePair μ τ a b) (he : 0 < e) (hb : b < π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo (-1 : ℝ) 1,
      markDistance (Δ σ μ e a) e a r t + markDistance (Δ μ τ a b) a b t s =
        markDistance (Δ σ τ e b) e b r s := by
  have h₁ : |Δ σ μ e a - 0| ≤ a - e := by rw [sub_zero]; exact p.gap
  have h₂ : |Δ σ τ e b - Δ σ μ e a| ≤ b - a := by rw [Δ_sub]; exact q.gap
  obtain ⟨t, ht, hseg⟩ := exists_middle_chordMark he p.lt q.lt hb h₁ h₂ hr hs
  refine ⟨t, ht, ?_⟩
  have h := dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ _ _ hseg)
  simpa only [dist_chordMark, sub_zero, Δ_sub] using h

theorem PairComparison.trans_interior (h₁ : PairComparison V w σ μ e a)
    (h₂ : PairComparison V w μ τ a b) (p : AdmissiblePair σ μ e a)
    (q : AdmissiblePair μ τ a b) (he : 0 < e) (hb : b < π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s := by
  obtain ⟨t, ht, hadd⟩ := p.exists_markDistance_add q he hb hr hs
  have ht' := Ioo_subset_Icc_self ht
  have h := add_le_add (h₁ r (Ioo_subset_Icc_self hr) t ht')
    (h₂ t ht' s (Ioo_subset_Icc_self hs))
  rwa [sub_add_sub_cancel, ← mul_add, hadd] at h

theorem lt_match_iff (he : e ∈ Icc 0 π) (hb : b ∈ Icc 0 π) :
    e < ProfileMatch.e b ↔ sin e + sin b < b - e := by
  rw [← ContactSide.outgoing.strictMonoOn_coord_pi.lt_iff_lt he (ProfileMatch.e_spec hb).1,
    (ProfileMatch.e_spec hb).2]
  simp only [ContactSide.coord, ContactSide.sign, one_mul, neg_one_mul, sub_neg_eq_add]
  constructor <;> intro h <;> linarith only [h]

theorem existsUnique_match_between (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e) :
    ∃! a ∈ Ioo e b, b - sin b = a + sin a := by
  have hb' : b ∈ Ioo 0 π := ⟨he.trans heb, hb⟩
  have hb'' := Ioo_subset_Icc_self hb'
  have hea := (lt_match_iff ⟨he.le, (heb.trans hb).le⟩ hb'').mpr hg
  refine ⟨ProfileMatch.e b, ⟨⟨hea, ProfileMatch.e_lt hb'⟩, (ProfileMatch.match_eq hb'').symm⟩, ?_⟩
  rintro a ⟨ha, hm⟩
  have ha' : a ∈ Icc 0 π := ⟨(he.trans ha.1).le, (ha.2.trans hb).le⟩
  exact ((ProfileMatch.e_eq_iff ha' hb'').mpr hm.symm).symm

theorem Candidate.neg_pos_interior (hw : Candidate V w) (hD : Differential V w)
    (hC : Corner V w) (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w (-1) e r - J w 1 b s ≤ V * markDistance (Δ (-1) 1 e b) e b r s := by
  obtain ⟨a, ⟨⟨hea, hab⟩, hm⟩, _⟩ := existsUnique_match_between he heb hb hg
  have ha : a ∈ Ioo 0 π := ⟨he.trans hea, hab.trans hb⟩
  have p := (AdmissiblePair.pos_pos he.le hea ha.2.le).neg
  have q := AdmissiblePair.matched ha ⟨hab, hb⟩ hm
  have h₁ := (hw.pos_pos_of_differential hD he.le hea ha.2.le).neg
  have h₂ := hC.matched ha ⟨hab, hb⟩ hm
  exact h₁.trans_interior h₂ p q he hb hr hs

theorem Candidate.neg_pos_of_lt (hw : Candidate V w) (hD : Differential V w)
    (hC : Corner V w) (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e) : PairComparison V w (-1) 1 e b :=
  hw.pairComparison_of_interior ⟨he, heb.trans hb⟩ ⟨he.trans heb, hb⟩
    ((abs_neg _).trans abs_one) abs_one
    (fun _ _ hr hs => hw.neg_pos_interior hD hC he heb hb hg hr hs)

theorem Candidate.localComparison_iff (hw : Candidate V w) :
    LocalComparison V w ↔ Differential V w ∧ Corner V w := by
  refine ⟨fun h => (h.passes hw).2, ?_⟩
  rintro ⟨hD, hC⟩
  exact localComparison_iff_corner.mpr
    ⟨hC, hw.differential_iff_pos_pos.mp hD, fun _ _ => hw.neg_pos_of_lt hD hC⟩

theorem Passes.localComparison (h : Passes V w) : LocalComparison V w :=
  h.1.localComparison_iff.mpr h.2

end SaturatedPrice

end DelaunayDirect
