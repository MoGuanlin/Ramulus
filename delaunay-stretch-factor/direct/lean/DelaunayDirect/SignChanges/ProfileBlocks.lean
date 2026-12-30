import DelaunayDirect.SignChanges.ProfileTaylor

namespace DelaunayDirect.SignChanges

open Set ExitInterval

noncomputable section

namespace ProfileRanges.Prof

def combine (A B : Prof) : Prof :=
  ⟨A.v.hull B.v, A.p.hull B.p, A.q.hull B.q, A.b.hull B.b, A.bp.hull B.bp⟩

theorem combine_comm (A B : Prof) : A.combine B = B.combine A := by
  simp only [combine, hull, min_comm, max_comm]

theorem combine_self (A : Prof) : A.combine A = A := by
  simp [combine, hull]

variable {A B : Prof} {M : MatchingRootBounds} {P : ProfileBounds M}
  {x : ℝ} {angles angles' : Prop}

theorem Contains.combine_left (h : A.Contains P x angles) (B : Prof) :
    (A.combine B).Contains P x angles := by
  have left {I J : ExitInterval} {y : ℝ} (hy : y ∈ I.carrier) : y ∈ (I.hull J).carrier :=
    ⟨(min_le_left _ _).trans hy.1, hy.2.trans (le_max_left _ _)⟩
  exact ⟨left h.value, left h.slope, left h.curvature,
    fun ha => left (h.beta ha), fun ha => left (h.betaRate ha)⟩

theorem Contains.combine_right (h : B.Contains P x angles) (A : Prof) :
    (A.combine B).Contains P x angles := by
  rw [combine_comm]
  exact h.combine_left A

theorem Contains.of_imp (h : A.Contains P x angles) (ha : angles' → angles) :
    A.Contains P x angles' :=
  ⟨h.value, h.slope, h.curvature, h.beta ∘ ha, h.betaRate ∘ ha⟩

end ProfileRanges.Prof

namespace ProfileGrid

open ProfileRanges

def blocks : ℕ → ℕ → Prof
  | 0, i => cellAt i
  | k + 1, i => (blocks k i).combine (blocks k (i + 2 ^ k))

def Built (k i : ℕ) : Prop := k < 14 ∧ i + 2 ^ k ≤ cells

def blockIndices (k i : ℕ) := Ico i (i + 2 ^ k)

variable {i j k n : ℕ}

theorem built_zero : Built 0 i ↔ i < cells := by
  simp [Built]

theorem Built.children (hb : Built (k + 1) i) :
    Built k i ∧ Built k (i + 2 ^ k) := by
  unfold Built at hb ⊢
  rw [pow_succ] at hb
  omega

theorem blockIndices_zero (i : ℕ) : blockIndices 0 i = {i} := by
  ext n
  simp only [blockIndices, pow_zero, mem_Ico, mem_singleton_iff]
  omega

theorem blockIndices_succ (k i : ℕ) :
    blockIndices (k + 1) i = blockIndices k i ∪ blockIndices k (i + 2 ^ k) := by
  ext n
  simp only [blockIndices, pow_succ, mem_Ico, mem_union]
  omega

def blockLevel (i j : ℕ) := (j + 1 - i).log2
def rightStart (i j : ℕ) := j + 1 - 2 ^ blockLevel i j

def blockRange (i j : ℕ) :=
  let k := blockLevel i j
  (blocks k i).combine (blocks k (rightStart i j))

theorem blockLevel_bounds (hij : i ≤ j) :
    2 ^ blockLevel i j ≤ j + 1 - i ∧ j + 1 - i < 2 ^ (blockLevel i j + 1) :=
  (Nat.log2_eq_iff (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hij)).ne').mp rfl

theorem blockLevel_lt (hij : i ≤ j) (hj : j < cells) : blockLevel i j < 14 := by
  apply (Nat.log2_lt (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hij)).ne').mpr
  exact (Nat.sub_le _ _).trans_lt ((Nat.succ_le_of_lt hj).trans_lt (by decide))

theorem blocks_built (hij : i ≤ j) (hj : j < cells) :
    Built (blockLevel i j) i ∧ Built (blockLevel i j) (rightStart i j) := by
  have hk := blockLevel_lt hij hj
  have hf := (blockLevel_bounds hij).1
  unfold Built rightStart
  omega

theorem block_cover (hij : i ≤ j) :
    blockIndices (blockLevel i j) i ∪ blockIndices (blockLevel i j) (rightStart i j) =
      Icc i j := by
  obtain ⟨hf, hu⟩ := blockLevel_bounds hij
  rw [pow_succ] at hu
  ext n
  simp only [blockIndices, rightStart, mem_union, mem_Ico, mem_Icc]
  omega

theorem blockRange_pow (h : j + 1 - i = 2 ^ k) : blockRange i j = blocks k i := by
  have hk : blockLevel i j = k := by rw [blockLevel, h, Nat.log2_two_pow]
  have hr : rightStart i j = i := by
    rw [rightStart, hk]
    have hp : 0 < 2 ^ k := by positivity
    omega
  simp only [blockRange, hk, hr, Prof.combine_self]

theorem blockRange_singleton (i : ℕ) : blockRange i i = cellAt i := by
  rw [blockRange_pow (k := 0) (by simp), blocks]

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

theorem mem_blocks (hs : Steps) (hb : Built k i) (hn : n ∈ blockIndices k i)
    (hx : x ∈ Icc (knot M.a0 n) (knot M.a0 (n + 1))) :
    (blocks k i).Contains P x (AngleOn (coord n)) := by
  induction k generalizing i with
  | zero =>
    rw [blockIndices_zero, mem_singleton_iff] at hn
    subst n
    exact mem_cellAt P hs (built_zero.mp hb) hx
  | succ k ih =>
    rw [blocks]
    rw [blockIndices_succ, mem_union] at hn
    rcases hn with hl | hr
    · exact (ih hb.children.1 hl).combine_left _
    · exact (ih hb.children.2 hr).combine_right _

theorem mem_blockRange (hs : Steps) (hj : j < cells) (hn : n ∈ Icc i j)
    (hx : x ∈ Icc (knot M.a0 n) (knot M.a0 (n + 1))) :
    (blockRange i j).Contains P x (AngleOn (coord n)) := by
  have hij := hn.1.trans hn.2
  obtain ⟨hl, hr⟩ := blocks_built hij hj
  rw [← block_cover hij, mem_union] at hn
  rcases hn with h | h
  · exact (mem_blocks P hs hl h hx).combine_left _
  · exact (mem_blocks P hs hr h hx).combine_right _

theorem exists_step_between {a : ℝ} (hij : i ≤ j)
    (hx : x ∈ Icc (knot a i) (knot a (j + 1))) :
    ∃ n ∈ Icc i j, x ∈ Icc (knot a n) (knot a (n + 1)) := by
  have hm := (knot_strictMono a).monotone
  have ht := (knot_zero a).symm.le.trans ((hm (Nat.zero_le i)).trans hx.1)
  obtain ⟨n, hn, h⟩ := exists_step (Nat.succ_pos j) ⟨ht, hx.2⟩
  refine ⟨max i n, ⟨le_max_left _ _, max_le hij (Nat.le_of_lt_succ hn)⟩, ?_,
    h.2.trans (hm (Nat.succ_le_succ (le_max_right _ _)))⟩
  rw [hm.map_max]
  exact max_le hx.1 h.1

theorem mem_blockRange_closed (hs : Steps) (hij : i ≤ j) (hj : j < cells)
    (hx : x ∈ Icc (knot M.a0 i) (knot M.a0 (j + 1))) :
    (blockRange i j).Contains P x (x ≤ 106 / 100) := by
  obtain ⟨n, hn, h⟩ := exists_step_between hij hx
  exact (mem_blockRange P hs hj hn h).of_imp (angleOn_of_step M.ha0_root h)

end ProfileGrid

end

end DelaunayDirect.SignChanges
