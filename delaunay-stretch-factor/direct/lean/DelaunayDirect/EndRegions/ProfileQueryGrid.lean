import DelaunayDirect.EndRegions.ProfileGrid
import DelaunayDirect.EndRegions.ProfileMeshArithmetic

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set

variable {a r : ℝ} {n k : ℕ}

lemma profileCellIndex_mono (n : ℕ) : Monotone (profileCellIndex n) :=
  fun _ _ h => min_le_min le_rfl (Nat.floor_mono h)

lemma profileCellIndex_eq_int (hn : 0 < n) (x : ℝ) :
    (profileCellIndex n x : ℤ) = max 0 (min ((n : ℤ) - 1) ⌊x⌋) := by
  rw [profileCellIndex, ← Int.floor_toNat]
  omega

structure ProfileQuery where
  time : ProfileInterval
  scaled : ProfileInterval
  mid : ℝ

namespace ProfileQuery

variable (q : ProfileQuery)

def Covers (a : ℝ) : Prop :=
  q.scaled.fst ≤ (q.time.fst - r0_of a) * 1024 ∧
    (q.time.snd - r0_of a) * 1024 ≤ q.scaled.snd

theorem covers_of_interval {R₀ : ProfileInterval} (ha : r0_of a ∈ R₀)
    (hy : ProfileInterval.mul (q.time - R₀) (NonemptyInterval.pure 1024) ≤ q.scaled) :
    q.Covers a := by
  have h {s : ℝ} (hs : s ∈ q.time) : (s - r0_of a) * 1024 ∈ q.scaled :=
    ProfileInterval.widen hy (ProfileInterval.mem_mul (NonemptyInterval.sub_mem_sub _ _ hs ha)
      (NonemptyInterval.mem_pure_self _))
  exact ⟨(h (s := q.time.fst) ⟨le_rfl, q.time.fst_le_snd⟩).1,
    (h (s := q.time.snd) ⟨q.time.fst_le_snd, le_rfl⟩).2⟩

def first (n : ℕ) := profileCellIndex n q.scaled.fst

def last (n : ℕ) := profileCellIndex n q.scaled.snd

lemma first_le_last (n : ℕ) : q.first n ≤ q.last n :=
  profileCellIndex_mono n q.scaled.fst_le_snd

lemma last_lt (hn : 0 < n) : q.last n < n := profileCellIndex_lt hn _

lemma index_mem {q : ProfileQuery} (hy : q.Covers a) (hr : r ∈ q.time) (n : ℕ) :
    profileCellIndex n ((r - r0_of a) * 1024) ∈ Icc (q.first n) (q.last n) :=
  ⟨profileCellIndex_mono n (hy.1.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub hr.1 le_rfl) (by norm_num))),
   profileCellIndex_mono n ((mul_le_mul_of_nonneg_right (sub_le_sub hr.2 le_rfl)
    (by norm_num)).trans hy.2)⟩

def smoothPart (a : ℝ) (n : ℕ) : Set ℝ :=
  (q.time : Set ℝ) ∩ Icc (r0_of a) (profileTime a n)

def span (a : ℝ) (n : ℕ) := Icc (profileTime a (q.first n)) (profileTime a (q.last n + 1))

lemma cell_subset_span (hk : k ∈ Icc (q.first n) (q.last n)) :
    profileCell (profileTime a k) ⊆ q.span a n := by
  rw [profileCell_eq]
  exact Icc_subset_Icc ((profileTime_strictMono a).monotone hk.1)
    ((profileTime_strictMono a).monotone (Nat.succ_le_succ hk.2))

lemma span_subset (hn : 0 < n) : q.span a n ⊆ Icc (r0_of a) (profileTime a n) :=
  Icc_subset_Icc (r0_le_profileTime _ _) ((profileTime_strictMono a).monotone (q.last_lt hn))

theorem mem_span_iff : r ∈ q.span a n ↔
    ∃ k ∈ Icc (q.first n) (q.last n), r ∈ profileCell (profileTime a k) := by
  refine ⟨fun hr => ?_, fun ⟨_, hk, ht⟩ => q.cell_subset_span hk ht⟩
  have hm : r ∈ Icc (r0_of a) (profileTime a (q.last n + 1)) :=
    ⟨(r0_le_profileTime _ _).trans hr.1, hr.2⟩
  have hx : (q.first n : ℝ) ≤ (r - r0_of a) * 1024 := by
    linarith only [show r0_of a + (q.first n : ℝ) / 1024 ≤ r from hr.1]
  have hl := profileCellIndex_mono (q.last n + 1) hx
  rw [profileCellIndex, Nat.floor_natCast, Nat.add_sub_cancel, min_eq_right (q.first_le_last n)]
    at hl
  have hp := Nat.succ_pos (q.last n)
  exact ⟨_, ⟨hl, Nat.le_of_lt_succ (profileCellIndex_lt hp _)⟩, profileCellIndex_mem hp hm⟩

theorem smoothPart_subset {q : ProfileQuery} (hy : q.Covers a) (hn : 0 < n) :
    q.smoothPart a n ⊆ q.span a n :=
  fun _ hr => q.cell_subset_span (index_mem hy hr.1 n) (profileCellIndex_mem hn hr.2)

def centerRow (n : ℕ) := max (q.first n) (min (q.last n) ⌊q.mid⌋₊)

def offset (n : ℕ) : ℝ := min (max (q.mid - q.centerRow n) 0) 1 * (1 / 1024)

def center (a : ℝ) (n : ℕ) := profileTime a (q.centerRow n) + q.offset n

lemma centerRow_eq_int (n : ℕ) :
    (q.centerRow n : ℤ) = max (q.first n : ℤ) (min (q.last n : ℤ) ⌊q.mid⌋) := by
  rw [centerRow, ← Int.floor_toNat]
  omega

lemma centerRow_mem (n : ℕ) : q.centerRow n ∈ Icc (q.first n) (q.last n) :=
  ⟨le_max_left _ _, max_le (q.first_le_last n) (min_le_left _ _)⟩

lemma centerRow_lt (hn : 0 < n) : q.centerRow n < n :=
  (q.centerRow_mem n).2.trans_lt (q.last_lt hn)

lemma offset_mem (n : ℕ) : q.offset n ∈ Icc (0 : ℝ) (1 / 1024) := by
  have h : 0 ≤ (1 : ℝ) / 1024 := by norm_num
  exact ⟨mul_nonneg (le_min (le_max_right _ _) zero_le_one) h,
    mul_le_of_le_one_left h (min_le_right _ _)⟩

lemma center_mem_cell (a : ℝ) (n : ℕ) :
    q.center a n ∈ profileCell (profileTime a (q.centerRow n)) :=
  ⟨le_add_of_nonneg_right (q.offset_mem n).1, add_le_add le_rfl (q.offset_mem n).2⟩

lemma center_mem_span (a : ℝ) (n : ℕ) : q.center a n ∈ q.span a n :=
  q.cell_subset_span (q.centerRow_mem n) (q.center_mem_cell a n)

theorem segment_subset {q : ProfileQuery} (hy : q.Covers a) (hn : 0 < n)
    (hr : r ∈ q.smoothPart a n) : uIcc (q.center a n) r ⊆ q.span a n :=
  uIcc_subset_Icc (q.center_mem_span a n) (smoothPart_subset hy hn hr)

end ProfileQuery
end DelaunayDirect.EndRegions
