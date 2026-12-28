module

public import DelaunayStretch.LowerBound.RailExteriorIndex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter Calibration
open scoped Topology

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {s : Set Pt} {i : Fin 5} {z w : Pt}

theorem exists_relativeIndex_ne_zero_of_isConnected (hs : IsConnected s)
    (hbox : s ⊆ pathBox R \ excursionSet C hn) (hout : s ⊆ (twoWingChain C n).diskUnionᶜ) :
    ∃ i, ∀ p ∈ s, relativeIndex C hn p i ≠ 0 := by
  obtain ⟨p, hp⟩ := hs.nonempty
  have hsum := sum_relativeIndex_of_notMem_diskUnion C hn (hbox hp).1 (hbox hp).2 (hout hp)
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hsum.trans_ne (neg_ne_zero.mpr one_ne_zero))
  refine ⟨i, fun q hq => ?_⟩
  rw [relativeIndex_eq_of_isPreconnected C hn hs.isPreconnected hbox hq hp]
  exact hi

theorem closure_inter_excursionSet_subset_of_relativeIndex_ne_zero
    (hbox : s ⊆ pathBox R) (hi : ∀ p ∈ s, relativeIndex C hn p i ≠ 0) :
    closure s ∩ excursionSet C hn ⊆ excursionPortion C hn i := by
  rintro z ⟨hz, hf⟩
  have hb := closure_minimal hbox (isClosed_pathBox R) hz
  obtain ⟨p, hp, hzero⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
    (eventually_relativeIndex_apply_eq_zero C hn hf hb)).exists
  exact of_not_not fun h => hi p hp (hzero i h)

theorem exists_excursionPortion_of_isConnected (hs : IsConnected s)
    (hbox : s ⊆ pathBox R \ excursionSet C hn) (hout : s ⊆ (twoWingChain C n).diskUnionᶜ) :
    ∃ i, closure s ∩ excursionSet C hn ⊆ excursionPortion C hn i := by
  obtain ⟨i, hi⟩ := exists_relativeIndex_ne_zero_of_isConnected C hn hs hbox hout
  exact ⟨i, closure_inter_excursionSet_subset_of_relativeIndex_ne_zero C hn
    (hbox.trans sdiff_subset) hi⟩

variable {f : ℝ → Pt} {a b : ℝ}

theorem exists_excursionPortion_of_exterior_excursion (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hbox : MapsTo f (Ioo a b) (pathBox R \ excursionSet C hn))
    (hout : MapsTo f (Ioo a b) (twoWingChain C n).diskUnionᶜ)
    (ha : f a ∈ excursionSet C hn) (hb : f b ∈ excursionSet C hn) :
    ∃ i, f a ∈ excursionPortion C hn i ∧ f b ∈ excursionPortion C hn i := by
  have hs := (isConnected_Ioo hab).image f (hf.mono Ioo_subset_Icc_self)
  obtain ⟨i, hi⟩ := exists_excursionPortion_of_isConnected C hn hs
    hbox.image_subset hout.image_subset
  have hc : f '' Icc a b ⊆ closure (f '' Ioo a b) := by
    rw [← closure_Ioo hab.ne] at hf ⊢
    exact hf.image_closure
  exact ⟨i, hi ⟨hc (mem_image_of_mem f (left_mem_Icc.mpr hab.le)), ha⟩,
    hi ⟨hc (mem_image_of_mem f (right_mem_Icc.mpr hab.le)), hb⟩⟩

theorem exterior_excursion_chord {hn : 0 < n} (h : 2 ≤ n) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hbox : MapsTo f (Ioo a b) (pathBox R \ excursionSet C hn))
    (hout : MapsTo f (Ioo a b) (twoWingChain C n).diskUnionᶜ)
    (ha : f a ∈ excursionSet C hn) (hb : f b ∈ excursionSet C hn) :
    railK * |excursionLabel C hn (f a) - excursionLabel C hn (f b)| ≤ dist (f a) (f b) := by
  obtain ⟨i, h₁, h₂⟩ := exists_excursionPortion_of_exterior_excursion C hn hab hf hbox hout ha hb
  exact excursionPortion_chord C h h₁ h₂

end DelaunayStretch.LowerBound.TwoWingChain
