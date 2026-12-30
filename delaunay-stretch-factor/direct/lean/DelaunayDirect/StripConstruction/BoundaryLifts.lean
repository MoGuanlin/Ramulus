import DelaunayDirect.StripConstruction.BoundaryRowRanges
import DelaunayDirect.StripConstruction.BoundaryWeights
import DelaunayDirect.StripConstruction.InteriorSums
import DelaunayDirect.StripConstruction.PositiveBoundary

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open Real Set Filter DirectModel

variable {p : GroupProfile} {n k : ℕ} {i j : ℤ}

theorem slot_lt_of_ediv_eq (w : GroupWord p n k) (hij : i < j)
    (he : i / w.circuit.length = j / w.circuit.length) : w.slot i < w.slot j := by
  have hm : i % w.circuit.length < j % w.circuit.length := by
    rwa [Int.emod_def, Int.emod_def, he, sub_lt_sub_iff_right]
  have hi := Int.emod_nonneg i (Int.natCast_ne_zero.mpr w.circuit_length_pos.ne')
  exact (Int.toNat_lt_toNat (hi.trans_lt hm)).mpr hm

namespace ArgumentBounds

variable {w : GroupWord p n k} (h : w.ArgumentBounds)

include h

theorem clockwise_rise_same_period (hij : i < j)
    (he : i / w.circuit.length = j / w.circuit.length) :
    (w.clockwise j).w - (w.clockwise i).w ≤ 148 / 100 := by
  simp only [clockwise, BoundaryEntry.translate, he, sub_sub_sub_cancel_right]
  exact h.circuit_rise.rel_get_of_lt (w.slot_lt_of_ediv_eq hij he)

theorem clockwise_lt_of_period_lt (hq : i / w.circuit.length < j / w.circuit.length) :
    (w.clockwise j).w < (w.clockwise i).w := by
  have hd : (↑(i / w.circuit.length) : ℝ) + 1 ≤ ↑(j / w.circuit.length) := by
    exact_mod_cast Int.add_one_le_of_lt hq
  have ht := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2 * π by positivity)
  have hi := h.circuit_range (w.circuit.get_mem (w.slot i))
  have hj := h.circuit_range (w.circuit.get_mem (w.slot j))
  simp only [clockwise, BoundaryEntry.translate]
  linarith only [hi.1, hj.2, ht]

theorem clockwise_rise (hij : i < j) :
    (w.clockwise j).w - (w.clockwise i).w ≤ 148 / 100 := by
  have hN := Int.natCast_pos.mpr w.circuit_length_pos
  rcases (Int.ediv_le_ediv hN hij.le).eq_or_lt with he | hq
  · exact h.clockwise_rise_same_period hij he
  · exact (sub_neg.mpr (h.clockwise_lt_of_period_lt hq)).le.trans (by norm_num)

theorem clockwise_weighted_rise (hω : ∀ a : ℤ, (w.clockwise a).ω ∈ Ioo 0 (4 / 100))
    (hij : i < j) :
    (w.clockwise j).w - (w.clockwise i).w + (w.clockwise i).ω + (w.clockwise j).ω < π / 2 := by
  linarith only [h.clockwise_rise hij, (hω i).2, (hω j).2, pi_gt_d2]

theorem clockwiseLifts (hω : ∀ a : ℤ, (w.clockwise a).ω ∈ Ioo 0 (4 / 100)) :
    w.ClockwiseLifts :=
  ⟨w.clockwise_period, fun i => ⟨(hω i).1, (hω i).2.trans (by linarith only [pi_gt_three])⟩,
    fun _ _ hij _ => h.clockwise_weighted_rise hω hij⟩

end ArgumentBounds

theorem eventually_clockwiseLifts {a : ℝ} (ha : IsCosineRoot a) (hs : p.SumBounds)
    (he : p.LiftEndpoints a) (hR : R_b p.b < 295 / 10000) :
    ∀ᶠ m : ℕ in atTop, GroupSchedule p m ∧ ∀ (l : ℕ) (u : GroupWord p m l), u.ClockwiseLifts := by
  filter_upwards [eventually_argumentBounds ha hs he, eventually_weightBounds hR] with m ha' hω
  exact ⟨ha'.1, fun l u => (ha'.2 l u).clockwiseLifts (hω l u)⟩

variable (M : MatchingRootBounds) (h : MatchAngleBounds M) (hs : (GroupProfile.ofMatch M).SumBounds)

include h hs

theorem eventually_clockwiseLifts_ofMatch :
    ∀ᶠ m : ℕ in atTop, GroupSchedule (GroupProfile.ofMatch M) m ∧
      ∀ (l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l), u.ClockwiseLifts :=
  eventually_clockwiseLifts M.ha0_root hs (GroupProfile.ofMatch_liftEndpoints M h) h.R.2

theorem eventually_ratio_and_lifts_ofMatch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, 0 < l ∧ ∀ᶠ m : ℕ in atTop,
      ∃ u : GroupWord (GroupProfile.ofMatch M) m l,
        u.InteriorSums ∧ u.ClockwiseLifts ∧
        9 / 10 < x u.finish.A ∧ M.C_circ - ε < u.finish.L / x u.finish.A := by
  filter_upwards [eventually_ratio_and_interiorSums_ofMatch M h hε] with l hl
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2, eventually_clockwiseLifts_ofMatch M h hs] with m hr hw
  obtain ⟨u, hi, hx⟩ := hr
  exact ⟨u, hi, hw.2 l u, hx⟩

theorem exists_word_ofMatch {ε : ℝ} (hε : 0 < ε) :
    ∃ (m l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l),
      u.InteriorSums ∧ u.ClockwiseLifts ∧
      9 / 10 < x u.finish.A ∧ M.C_circ - ε < u.finish.L / x u.finish.A := by
  obtain ⟨l, _, hl⟩ := (eventually_ratio_and_lifts_ofMatch M h hs hε).exists
  obtain ⟨m, hm⟩ := hl.exists
  exact ⟨m, l, hm⟩

theorem exists_positive_word_ofMatch {ε : ℝ} (hε : 0 < ε) :
    ∃ (m l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l),
      u.InteriorSums ∧ u.ClockwiseLifts ∧ u.HasPositiveBoundary ∧
      9 / 10 < x u.finish.A ∧ M.C_circ - ε < u.finish.L / x u.finish.A := by
  obtain ⟨m, l, u, hi, hw, hr⟩ := exists_word_ofMatch M h hs hε
  exact ⟨m, l, u, hi, hw, hw.positiveBoundary, hr⟩

end DelaunayDirect.StripConstruction.GroupWord
