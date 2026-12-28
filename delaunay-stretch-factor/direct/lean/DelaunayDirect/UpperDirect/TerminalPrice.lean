module

public import DelaunayDirect.UpperDirect.ExactClosure
public import DelaunayDirect.UpperDirect.TerminalCyclicExtrema
public import DelaunayDirect.UpperDirect.TerminalReading

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

variable {A : Set ℝ} {S : Finset Point}

namespace TerminalRefinement

def HasTriangleReadings (A : Set ℝ) : Prop :=
  ∀ P ∈ A, ∃ f, ReadingLaws f ∧ TriangleComparison P (readSide f)

def HasPentagonReadings (A : Set ℝ) : Prop :=
  ∀ P ∈ A, ∃ f, ReadingLaws f ∧ TriangleComparison P (readSide f) ∧
    PentagonComparison P (readSide f)

theorem HasTriangleReadings.pentagons_of_fans (ht : HasTriangleReadings A)
    (hfan : HasPentagonFans) : HasPentagonReadings A := by
  intro P hP
  obtain ⟨f, hf, hc⟩ := ht P hP
  exact ⟨f, hf, hc, hc.pentagonComparison_of_fans hf.orientationIndependent hfan⟩

theorem HasTriangleReadings.pentagons (ht : HasTriangleReadings A) : HasPentagonReadings A :=
  ht.pentagons_of_fans hasPentagonFans

namespace HasTriangleReadings

variable (hr : HasTriangleReadings A) (hne : A.Nonempty) (h₁ : ∀ P ∈ A, 1 ≤ P)
include hr hne h₁

theorem C_D_le_sInf : C_D ≤ sInf A := by
  refine le_csInf hne fun P hP => ?_
  obtain ⟨f, hf, hc⟩ := hr P hP
  exact hf.C_D_le hc (h₁ P hP)

theorem bddAbove_stretchSet (K : Finset Point → Prop) : BddAbove (stretchSet K) := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨f, hf, hc⟩ := hr P hP
  exact hf.bddAbove_stretchSet hc (h₁ P hP) K

end HasTriangleReadings

namespace HasPentagonReadings

variable (hr : HasPentagonReadings A) (hne : A.Nonempty)
include hr hne

section Gain

variable {D : LegalDelaunay S} {X Q : S}

theorem d_D_add_triangleGain_le_sInf {e : FirstExit D X Q} {n : ℕ}
    (s : Subdivision e n) (hXQ : X ≠ Q) :
    d_D D X Q + triangleGain X e.A e.B ≤ sInf A * dist X Q := by
  have hd := dist_pos.mpr hXQ
  refine (div_le_iff₀ hd).mp (le_csInf hne fun P hP => ?_)
  obtain ⟨f, hf, hc, hp⟩ := hr P hP
  have hrest := s.remainingEstimate hf.endpointExact hf.orientationIndependent
    hf.angularMonotone hc (admissible_d_D D X)
  exact (div_le_iff₀ hd).mpr (hp.d_D_add_triangleGain_le hf.endpointExact e hrest)

theorem exists_firstExit_gain (h : Consecutive X Q) (hmiss : ¬ D.graph.Adj X Q) :
    ∃ e : FirstExit D X Q, 0 < triangleGain X e.A e.B ∧
      d_D D X Q + triangleGain X e.A e.B ≤ sInf A * dist X Q := by
  obtain ⟨e, n, ⟨s⟩⟩ := D.hasSubdivisions X Q h hmiss
  exact ⟨e, e.gain_pos, hr.d_D_add_triangleGain_le_sInf hne s h.1⟩

theorem d_D_lt_sInf_of_consecutive_nonedge (h : Consecutive X Q) (hmiss : ¬ D.graph.Adj X Q) :
    d_D D X Q < sInf A * dist X Q := by
  obtain ⟨e, hpos, hgain⟩ := hr.exists_firstExit_gain hne h hmiss
  exact (lt_add_of_pos_right _ hpos).trans_le hgain

end Gain

variable {U : ℝ} (hU : 1 < U) (hprice : sInf A ≤ U)
include hU hprice

theorem d_D_lt (D : LegalDelaunay S) : ∀ p q : S, p ≠ q → d_D D p q < U * dist p q := by
  refine (D.d_D_lt_iff_consecutive_nonedge hU).mpr fun X Q h hmiss => ?_
  exact (hr.d_D_lt_sInf_of_consecutive_nonedge hne h hmiss).trans_le
    (mul_le_mul_of_nonneg_right hprice dist_nonneg)

theorem stretchSet_subset_Ico (K : Finset Point → Prop) : stretchSet K ⊆ Ico 1 U := by
  intro r hr'
  refine ⟨one_le_of_mem_stretchSet hr', ?_⟩
  obtain ⟨S, D, p, q, _, hpq, rfl⟩ := hr'
  exact (div_lt_iff₀ (dist_pos.mpr hpq)).mpr (hr.d_D_lt hne hU hprice D p q hpq)

theorem notMem_stretchSet (K : Finset Point → Prop) : U ∉ stretchSet K :=
  fun hu => (hr.stretchSet_subset_Ico hne hU hprice K hu).2.false

end HasPentagonReadings

end TerminalRefinement

end DelaunayDirect
