module

public import DelaunayStretch.LowerBound.GateLabels
public import DelaunayStretch.LowerBound.TruncatedRays

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Calibration Side

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {z w : Pt} {i : Fin 5}

def excursionSet : Set Pt := railsAndGates C n ∪ ⋃ i, truncatedRay C hn i

theorem mem_excursionSet_iff :
    z ∈ excursionSet C hn ↔ z ∈ railsAndGates C n ∨ ∃ i, z ∈ truncatedRay C hn i := by
  rw [excursionSet, mem_union, mem_iUnion]

theorem isCompact_excursionSet : IsCompact (excursionSet C hn) :=
  (isCompact_railsAndGates C n).union (isCompact_iUnion (isCompact_truncatedRay C hn))

theorem railsAndGates_subset_diskUnion (n : ℕ) :
    railsAndGates C n ⊆ (twoWingChain C n).diskUnion := by
  let Q := twoWingChain C n
  rw [railsAndGates_eq_iUnion_frontier]
  exact iUnion_subset fun j => (Q.isClosed_powerCell j).frontier_subset.trans
    (Q.powerCell_subset_diskUnion j)

theorem railsAndGates_subset_excursionSet : railsAndGates C n ⊆ excursionSet C hn :=
  subset_union_left

theorem railCurve_subset_excursionSet : railCurve C n ⊆ excursionSet C hn :=
  subset_union_left.trans (railsAndGates_subset_excursionSet C hn)

theorem truncatedRay_subset_excursionSet (i : Fin 5) :
    truncatedRay C hn i ⊆ excursionSet C hn :=
  (subset_iUnion _ i).trans subset_union_right

def excursionBase (z : Pt) : Pt := by
  classical
  exact if h : ∃ i, z ∈ truncatedRay C hn i then supportPoint C hn h.choose else z

theorem excursionBase_spec (hz : z ∈ excursionSet C hn) :
    excursionBase C hn z ∈ railsAndGates C n ∧ IsRayBase C hn (excursionBase C hn z) z := by
  rw [excursionBase]
  split
  next h =>
    exact ⟨Or.inl (supportPoint_mem_railCurve C hn h.choose),
      .of_mem_supportRay (truncatedRay_subset_supportRay C hn h.choose h.choose_spec)⟩
  next h =>
    have hg := ((mem_excursionSet_iff C hn).mp hz).resolve_right h
    exact ⟨hg, .fixed (railsAndGates_subset_diskUnion C n hg)⟩

theorem excursionBase_eq_self (hz : z ∈ railsAndGates C n) : excursionBase C hn z = z :=
  (excursionBase_spec C hn (Or.inl hz)).2.unique (.fixed (railsAndGates_subset_diskUnion C n hz))

theorem excursionBase_eq_supportPoint (hz : z ∈ truncatedRay C hn i) :
    excursionBase C hn z = supportPoint C hn i :=
  (excursionBase_spec C hn (truncatedRay_subset_excursionSet C hn i hz)).2.unique
    (.of_mem_supportRay (truncatedRay_subset_supportRay C hn i hz))

theorem dist_excursionBase_le (hz : z ∈ excursionSet C hn) (hw : w ∈ excursionSet C hn) :
    dist (excursionBase C hn z) (excursionBase C hn w) ≤ dist z w :=
  (excursionBase_spec C hn hz).2.dist_le (excursionBase_spec C hn hw).2

def excursionLabel : Pt → ℝ := ladderLabel C n ∘ excursionBase C hn

theorem excursionLabel_eq_ladderLabel (hz : z ∈ railsAndGates C n) :
    excursionLabel C hn z = ladderLabel C n z :=
  congrArg (ladderLabel C n) (excursionBase_eq_self C hn hz)

theorem excursionLabel_eq_railLabel (hz : z ∈ railCurve C n) :
    excursionLabel C hn z = railLabel C n z :=
  (excursionLabel_eq_ladderLabel C hn (Or.inl hz)).trans (ladderLabel_eq_railLabel C hn hz)

theorem excursionLabel_of_mem_truncatedRay (hz : z ∈ truncatedRay C hn i) :
    excursionLabel C hn z = railLabel C n (supportPoint C hn i) := by
  rw [excursionLabel, Function.comp_apply, excursionBase_eq_supportPoint C hn hz,
    ladderLabel_eq_railLabel C hn (supportPoint_mem_railCurve C hn i)]

theorem excursionLabel_leftTerminal : excursionLabel C hn (leftTerminal R n) = 0 :=
  (excursionLabel_eq_railLabel C hn (pos_tag_mem_railCurve C 0 upper)).trans
    (railLabel_leftTerminal C hn)

theorem excursionLabel_rightTerminal :
    excursionLabel C hn (rightTerminal R n) = (twoWingChain C n).P :=
  (excursionLabel_eq_railLabel C hn (Or.inl (Or.inr (rightTerminal_mem_rightRail C n upper)))).trans
    (railLabel_rightTerminal C hn)

theorem abs_excursionLabel_sub_eq_dist {a : Fin (wingCount R n + wingCount R n + 2)}
    (hz : z ∈ (twoWingChain C n).G a) (hw : w ∈ (twoWingChain C n).G a) :
    |excursionLabel C hn z - excursionLabel C hn w| = dist z w := by
  rw [excursionLabel_eq_ladderLabel C hn (Or.inr (mem_iUnion.mpr ⟨a, hz⟩)),
    excursionLabel_eq_ladderLabel C hn (Or.inr (mem_iUnion.mpr ⟨a, hw⟩))]
  exact abs_ladderLabel_sub_eq_dist C hn hz hw

def excursionPortion (i : Fin 5) : Set Pt :=
  excursionSet C hn ∩ excursionBase C hn ⁻¹' railPortion C hn i

theorem mem_excursionPortion_iff_of_mem_truncatedRay (hz : z ∈ truncatedRay C hn i) (j : Fin 5) :
    z ∈ excursionPortion C hn j ↔ i = j ∨ i = j + 1 := by
  rw [excursionPortion, mem_inter_iff, and_iff_right (truncatedRay_subset_excursionSet C hn i hz),
    mem_preimage, excursionBase_eq_supportPoint C hn hz, supportPoint_mem_railPortion_iff]

theorem excursionPortion_eq (i : Fin 5) :
    excursionPortion C hn i =
      railPortion C hn i ∪ truncatedRay C hn i ∪ truncatedRay C hn (i + 1) := by
  apply Subset.antisymm
  · intro z hz
    rcases (mem_excursionSet_iff C hn).mp hz.1 with hg | ⟨j, hj⟩
    · have hp : excursionBase C hn z ∈ railPortion C hn i := hz.2
      rw [excursionBase_eq_self C hn hg] at hp
      exact Or.inl (Or.inl hp)
    · rcases (mem_excursionPortion_iff_of_mem_truncatedRay C hn hj i).mp hz with rfl | rfl
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
  · rintro z ((hp | hi) | hj)
    · have hg := railPortion_subset C hn i hp
      refine ⟨railCurve_subset_excursionSet C hn hg, ?_⟩
      rwa [mem_preimage, excursionBase_eq_self C hn (Or.inl hg)]
    · exact (mem_excursionPortion_iff_of_mem_truncatedRay C hn hi i).mpr (Or.inl rfl)
    · exact (mem_excursionPortion_iff_of_mem_truncatedRay C hn hj i).mpr (Or.inr rfl)

theorem excursionLabel_chord_of_common_portion {hn : 0 < n} (h : 2 ≤ n)
    (hz : z ∈ excursionSet C hn) (hw : w ∈ excursionSet C hn)
    (hz' : excursionBase C hn z ∈ railPortion C hn i)
    (hw' : excursionBase C hn w ∈ railPortion C hn i) :
    railK * |excursionLabel C hn z - excursionLabel C hn w| ≤ dist z w := by
  rw [excursionLabel, Function.comp_apply, Function.comp_apply,
    ladderLabel_eq_railLabel C hn (railPortion_subset C hn i hz'),
    ladderLabel_eq_railLabel C hn (railPortion_subset C hn i hw')]
  exact (railPortion_chordBound C h i hz' hw').trans (dist_excursionBase_le C hn hz hw)

theorem excursionPortion_chord {hn : 0 < n} (h : 2 ≤ n)
    (hz : z ∈ excursionPortion C hn i) (hw : w ∈ excursionPortion C hn i) :
    railK * |excursionLabel C hn z - excursionLabel C hn w| ≤ dist z w :=
  excursionLabel_chord_of_common_portion C h hz.1 hw.1 hz.2 hw.2

end DelaunayStretch.LowerBound.TwoWingChain
