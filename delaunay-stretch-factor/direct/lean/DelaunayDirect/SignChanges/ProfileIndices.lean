import DelaunayDirect.SignChanges.ProfileGrid
import DelaunayDirect.SignChanges.ProfileRounding

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Set ExitInterval

noncomputable section

def stepIndex (d : ℝ) : ℕ := ((units d).tdiv step).toNat

def firstIndex (X : ExitInterval) := stepIndex (X.sub tBox).lo
def lastIndex (X : ExitInterval) := stepIndex (X.sub tBox).hi

theorem indices_raw (l h : ℤ) :
    (firstIndex (raw l h) : ℤ) = max 0 ((l - 14631618052679).tdiv step) ∧
    (lastIndex (raw l h) : ℤ) = max 0 ((h - 14631618052676).tdiv step) := by
  rw [firstIndex, lastIndex, tBox_raw, sub_raw]
  simp only [raw, stepIndex, units_grid, Int.toNat_eq_max, max_comm, and_self]

theorem stepIndex_floor (d : ℝ) : stepIndex d = ⌊d * 8192⌋₊ := by
  have hs : 0 ≤ step := by decide
  rcases le_total 0 d with hd | hd
  · have hu : 0 ≤ units d := Int.floor_nonneg.mpr (by positivity)
    have he : d * 2 ^ 44 / (step : ℝ) = d * 8192 := by norm_num [step]; ring
    rw [stepIndex, Int.tdiv_eq_ediv_of_nonneg hu, units, ← Int.floor_div_cast_of_nonneg hs,
      Int.floor_toNat, he]
  · have hu : units d ≤ 0 := by
      simpa only [units, Int.floor_zero] using
        Int.floor_mono (mul_nonpos_of_nonpos_of_nonneg hd (by positivity : (0 : ℝ) ≤ 2 ^ 44))
    have hq := Int.neg_nonpos_of_nonneg (Int.tdiv_nonneg (Int.neg_nonneg.mpr hu) hs)
    rw [Int.neg_tdiv, neg_neg] at hq
    rw [stepIndex, Int.toNat_of_nonpos hq,
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hd (by norm_num))]

theorem stepIndex_mono : Monotone stepIndex := by
  intro d e h
  rw [stepIndex_floor, stepIndex_floor]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (by norm_num))

variable {a x d : ℝ} {n : ℕ} {X : ExitInterval}

theorem stepIndex_lt_iff (hn : n ≠ 0) :
    stepIndex d < n ↔ d < (n : ℝ) / 8192 := by
  rw [stepIndex_floor, Nat.floor_lt' hn, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8192)]

theorem index_lt_iff (hn : n ≠ 0) : index a x < n ↔ x < knot a n := by
  rw [index, ← stepIndex_floor, stepIndex_lt_iff hn, sub_lt_iff_lt_add', knot]

theorem index_knot (a : ℝ) (n : ℕ) : index a (knot a n) = n := by
  rw [index, knot, add_sub_cancel_left, div_mul_cancel₀ _ (by norm_num), Nat.floor_natCast]

theorem index_step (a x : ℝ) :
    max (r0_of a) x ∈ Ico (knot a (index a x)) (knot a (index a x + 1)) := by
  have ht := (knot_zero a).symm.trans_lt ((knot_strictMono a) (Nat.succ_pos (index a x)))
  refine ⟨?_, max_lt ht ((index_lt_iff (Nat.succ_ne_zero _)).mp (Nat.lt_succ_self _))⟩
  by_cases h : index a x = 0
  · rw [h, knot_zero]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    exact le_of_not_gt fun hx => (lt_irrefl _) ((index_lt_iff h).mpr hx)

theorem tBox_width : tBox.hi - tBox.lo = grid 3 ∧ grid 3 < grid step := by
  rw [tBox_raw]
  exact ⟨(grid_sub _ _).symm, ProfileSearch.grid_strictMono (by decide)⟩

theorem firstIndex_le_lastIndex (ho : X.lo ≤ X.hi) : firstIndex X ≤ lastIndex X := by
  have ht : tBox.lo ≤ tBox.hi := by
    rw [tBox_raw]
    exact ProfileSearch.grid_strictMono.monotone (by decide)
  exact stepIndex_mono (sub_le_sub ho ht)

theorem query_indices (ho : X.lo ≤ X.hi) (hr : X.hi ≤ rBox.hi) :
    firstIndex X ≤ lastIndex X ∧ lastIndex X < cells := by
  have hu := hr.trans_lt checks.2.2.2.1
  rw [coord, displacement] at hu
  exact ⟨firstIndex_le_lastIndex ho,
    (stepIndex_lt_iff (by decide : cells ≠ 0)).mpr (sub_lt_iff_lt_add'.mpr hu)⟩

theorem index_mem (ha : IsCosineRoot a) (hx : x ∈ X.carrier) :
    index a x ∈ Icc (firstIndex X) (lastIndex X) := by
  have hd := mem_sub hx (mem_tBox ha)
  rw [index, ← stepIndex_floor]
  exact ⟨stepIndex_mono hd.1, stepIndex_mono hd.2⟩

theorem endpoint_span (x : ℝ) :
    firstIndex (point x) ≤ lastIndex (point x) ∧
    lastIndex (point x) - firstIndex (point x) ≤ 1 := by
  have hw : x - tBox.lo - (x - tBox.hi) < 1 / 8192 := by
    rw [sub_sub_sub_cancel_left, tBox_width.1, ← grid_step]
    exact tBox_width.2
  refine ⟨firstIndex_le_lastIndex le_rfl, Nat.sub_le_iff_le_add'.mpr ?_⟩
  change stepIndex (x - tBox.lo) ≤ stepIndex (x - tBox.hi) + 1
  rw [stepIndex_floor, stepIndex_floor]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt' (Nat.succ_ne_zero _), Nat.cast_succ, Nat.cast_add_one]
  linarith only [hw, Nat.lt_floor_add_one ((x - tBox.hi) * 8192)]

theorem endpoint_indices (hx : x ∈ X.carrier) :
    firstIndex (point x) ∈ Icc (firstIndex X) (lastIndex X) ∧
    lastIndex (point x) ∈ Icc (firstIndex X) (lastIndex X) := by
  have hl : firstIndex X ≤ firstIndex (point x) := stepIndex_mono (sub_le_sub hx.1 le_rfl)
  have hu : lastIndex (point x) ≤ lastIndex X := stepIndex_mono (sub_le_sub hx.2 le_rfl)
  have h := (endpoint_span x).1
  exact ⟨⟨hl, h.trans hu⟩, ⟨hl.trans h, hu⟩⟩

theorem endpoint_choice (ha : IsCosineRoot a) (x : ℝ) :
    index a x = firstIndex (point x) ∨ index a x = lastIndex (point x) := by
  obtain ⟨hl, hu⟩ := index_mem ha (mem_point x)
  have hw := (endpoint_span x).2
  omega

theorem endpoint_below (ha : IsCosineRoot a) (hx : x ≤ r0_of a) :
    firstIndex (point x) = 0 ∧ lastIndex (point x) = 0 := by
  have hu : lastIndex (point x) < 1 := by
    apply (stepIndex_lt_iff Nat.one_ne_zero).mpr
    rw [Nat.cast_one, ← grid_step]
    exact (sub_le_sub (hx.trans (mem_tBox ha).2) le_rfl).trans_lt
      (tBox_width.1.trans_lt tBox_width.2)
  exact ⟨Nat.lt_one_iff.mp ((endpoint_span x).1.trans_lt hu), Nat.lt_one_iff.mp hu⟩

end

end DelaunayDirect.SignChanges.ProfileGrid
