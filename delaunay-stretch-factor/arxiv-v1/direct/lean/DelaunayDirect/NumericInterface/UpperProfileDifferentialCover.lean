module

public import DelaunayDirect.NumericInterface.UpperProfileDifferential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect

open Real Set

namespace ProfileGrid

noncomputable section

def cut (l h : ℝ) (i k : ℕ) : ℝ := l + (h - l) * (i / (2 : ℝ) ^ k)

def cell (l h : ℝ) (i k : ℕ) : Set ℝ := Icc (cut l h i k) (cut l h (i + 1) k)

def center (l h : ℝ) (i k : ℕ) : ℝ :=
  l + (h - l) * ((2 * i + 1) / (2 * (2 : ℝ) ^ k))

def radius (l h : ℝ) (k : ℕ) : ℝ := (h - l) / (2 * 2 ^ k)

variable {l h x : ℝ} {i k : ℕ}

theorem cell_root (l h : ℝ) : cell l h 0 0 = Icc l h := by
  simp [cell, cut]

theorem cut_last (l h : ℝ) (k : ℕ) : cut l h (2 ^ k) k = h := by
  simp [cut]

theorem radius_nonneg (hlh : l ≤ h) (k : ℕ) : 0 ≤ radius l h k :=
  div_nonneg (sub_nonneg.mpr hlh) (by positivity)

theorem cell_eq (l h : ℝ) (i k : ℕ) :
    cell l h i k = Icc (center l h i k - radius l h k) (center l h i k + radius l h k) := by
  simp only [cell, cut, center, radius, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

theorem center_mem (hlh : l ≤ h) (i k : ℕ) : center l h i k ∈ cell l h i k := by
  rw [cell_eq]
  exact ⟨sub_le_self _ (radius_nonneg hlh k), le_add_of_nonneg_right (radius_nonneg hlh k)⟩

theorem abs_sub_center_le (hx : x ∈ cell l h i k) :
    |x - center l h i k| ≤ radius l h k := by
  rw [cell_eq, mem_Icc] at hx
  rw [abs_le]
  constructor <;> linarith only [hx]

theorem cell_split (hlh : l ≤ h) (i k : ℕ) :
    cell l h (2 * i) (k + 1) ∪ cell l h (2 * i + 1) (k + 1) = cell l h i k := by
  have lo : cut l h (2 * i) (k + 1) = cut l h i k := by
    push_cast [cut, pow_succ]
    ring
  have mid : cut l h (2 * i + 1) (k + 1) = center l h i k := by
    push_cast [cut, center, pow_succ]
    ring
  have hi : cut l h (2 * i + 1 + 1) (k + 1) = cut l h (i + 1) k := by
    push_cast [cut, pow_succ]
    ring
  have hm := center_mem hlh i k
  rw [cell, cell, lo, mid, hi, Icc_union_Icc_eq_Icc hm.1 hm.2]
  rfl

end

end ProfileGrid

open ProfileGrid

namespace ProfileDifferential

inductive Method where
  | value
  | integral
  deriving DecidableEq

inductive Plan where
  | leaf (method : Method)
  | split (ll lh hl hh : Plan)

abbrev Leaf := ℕ × ℕ × ℕ × Method

def Plan.leaves : Plan → ℕ → ℕ → ℕ → List Leaf
  | .leaf m, i, j, k => [(i, j, k, m)]
  | .split ll lh hl hh, i, j, k =>
    (ll.leaves (2 * i) (2 * j) (k + 1) ++ lh.leaves (2 * i) (2 * j + 1) (k + 1)) ++
    (hl.leaves (2 * i + 1) (2 * j) (k + 1) ++ hh.leaves (2 * i + 1) (2 * j + 1) (k + 1))

namespace Plan

def selected : Plan :=
  let v := leaf .value
  let i := leaf .integral
  let q := split v v v v
  let r := split q q q q
  split
    (split v v v q)
    (split q (split v i v i) q (split v i v i))
    (split
      (split v v v q)
      (split v v q q)
      (split q (split v v q q) r r)
      (split (split v v q q) r r r))
    (split
      (split q q (split v v v q) (split v q q q))
      (split
        q
        (split v i q i)
        (split q q (split v v q q) r)
        (split
          (split v v q q)
          (split q i (split v q q q)
            (split q i (split v q q q) (split q i q (split q i q (split v i v v)))))
          (split q (split v q q q) q (split v q v v))
          (split r (split (split q q v q) r q q) (split q q v v) q)))
      (split r r (split q q v v) (split q q v v))
      (split
        (split r (split q q q v) q q)
        (split (split q q v v) (split q v v v) q q)
        q
        q))

def selectedLeaves : List Leaf := selected.leaves 0 0 0

private def validEdge : Leaf → Bool
  | (_, _, _, .value) => true
  | (_, j, k, .integral) => j + 1 == 2 ^ k

theorem integral_top {i j k : ℕ} (he : (i, j, k, .integral) ∈ selectedLeaves) :
    j + 1 = 2 ^ k := by
  have h : selectedLeaves.all validEdge = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ he)

end Plan

noncomputable section

def box (d : ℝ) (i j k : ℕ) : Set (ℝ × ℝ) := cell 0 (π / 2) i k ×ˢ cell 0 d j k

def rect (d : ℝ) : Leaf → Set (ℝ × ℝ)
  | (i, j, k, _) => box d i j k

variable {d : ℝ}

theorem box_split (hd : 0 ≤ d) (i j k : ℕ) :
    (box d (2 * i) (2 * j) (k + 1) ∪ box d (2 * i) (2 * j + 1) (k + 1)) ∪
    (box d (2 * i + 1) (2 * j) (k + 1) ∪ box d (2 * i + 1) (2 * j + 1) (k + 1)) =
      box d i j k := by
  unfold box
  rw [← prod_union, ← prod_union, ← union_prod, cell_split pi_div_two_pos.le, cell_split hd]

theorem Plan.iUnion_leaves (p : Plan) (hd : 0 ≤ d) (i j k : ℕ) :
    (⋃ e ∈ p.leaves i j k, rect d e) = box d i j k := by
  induction p generalizing i j k with
  | leaf m => simp [leaves, rect]
  | split ll lh hl hh ih₁ ih₂ ih₃ ih₄ =>
    simp only [leaves, List.mem_append, iUnion_or, iUnion_union_distrib]
    rw [ih₁, ih₂, ih₃, ih₄, box_split hd]

theorem Plan.cover (hd : 0 ≤ d) :
    (⋃ e ∈ selectedLeaves, rect d e) = Icc 0 (π / 2) ×ˢ Icc 0 d := by
  rw [selectedLeaves, selected.iUnion_leaves hd, box, cell_root, cell_root]

theorem Plan.cell_subsets (hd : 0 ≤ d) {i j k : ℕ} {m : Method}
    (he : (i, j, k, m) ∈ selectedLeaves) :
    cell 0 (π / 2) i k ⊆ Icc 0 (π / 2) ∧ cell 0 d j k ⊆ Icc 0 d := by
  have hs : box d i j k ⊆ Icc 0 (π / 2) ×ˢ Icc 0 d :=
    iUnion₂_subset_iff.mp (cover hd).subset (i, j, k, m) he
  exact ⟨fun _ ha => (hs (mk_mem_prod ha (center_mem hd j k))).1,
    fun _ ht => (hs (mk_mem_prod (center_mem pi_div_two_pos.le i k) ht)).2⟩

end

end ProfileDifferential

open ProfileDifferential

noncomputable section

namespace ODERootData

variable (R : ODERootData) {i j k : ℕ} {a t l h : ℝ}

def profileFValueTest (i j k : ℕ) : Prop :=
  ∀ b ∈ cell 0 (π / 2) i k, ∀ s ∈ cell 0 R.profileD j k,
    |R.profileFA b s| * radius 0 (π / 2) k + |R.profileFT b s| * radius 0 R.profileD k <
      R.profileF (center 0 (π / 2) i k) (center 0 R.profileD j k)

theorem exists_profileF_center_bound (hs : cell 0 R.profileD j k ⊆ Icc 0 R.profileD)
    (ha : a ∈ cell 0 (π / 2) i k) (ht : t ∈ cell 0 R.profileD j k) :
    ∃ b ∈ cell 0 (π / 2) i k, ∃ s ∈ cell 0 R.profileD j k,
      |R.profileF a t - R.profileF (center 0 (π / 2) i k) (center 0 R.profileD j k)| ≤
        |R.profileFA b s| * radius 0 (π / 2) k + |R.profileFT b s| * radius 0 R.profileD k := by
  have ha₀ := center_mem pi_div_two_pos.le i k
  have ht₀ := center_mem R.profileD_pos.le j k
  obtain ⟨⟨b, s⟩, hz, he⟩ := R.exists_profileF_eq (center 0 (π / 2) i k) a (hs ht₀) (hs ht)
  have hc : Convex ℝ (ProfileDifferential.box R.profileD i j k) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hm : (b, s) ∈ ProfileDifferential.box R.profileD i j k :=
    hc.openSegment_subset ⟨ha₀, ht₀⟩ ⟨ha, ht⟩ hz
  refine ⟨b, hm.1, s, hm.2, ?_⟩
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub_center_le ha) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_sub_center_le ht) (abs_nonneg _))

theorem profileF_pos_of_center (hs : cell 0 R.profileD j k ⊆ Icc 0 R.profileD)
    (hv : R.profileFValueTest i j k) (ha : a ∈ cell 0 (π / 2) i k)
    (ht : t ∈ cell 0 R.profileD j k) : 0 < R.profileF a t := by
  obtain ⟨b, hb, s, hs', h⟩ := R.exists_profileF_center_bound hs ha ht
  linarith only [(abs_lt.mp (h.trans_lt (hv b hb s hs'))).1]

theorem strictAntiOn_profileF_of_neg (hs : Icc l h ⊆ Icc 0 R.profileD)
    (hneg : ∀ s ∈ Icc l h, R.profileFT a s < 0) : StrictAntiOn (R.profileF a) (Icc l h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s h => (R.hasDerivAt_profileF_t a (hs h)).continuousAt.continuousWithinAt)
  intro s h
  rw [(R.hasDerivAt_profileF_t a (hs (interior_subset h))).deriv]
  exact hneg s (interior_subset h)

end ODERootData

structure UpperProfileDifferentialCert (R : ODERootData) : Prop where
  integral : ∀ i j k, (i, j, k, .integral) ∈ Plan.selectedLeaves →
    ∀ a ∈ cell 0 (π / 2) i k, ∀ t ∈ cell 0 R.profileD j k, R.profileFT a t < 0
  value : ∀ i j k, (i, j, k, .value) ∈ Plan.selectedLeaves → R.profileFValueTest i j k

namespace UpperProfileDifferentialCert

variable {R : ODERootData} (C : UpperProfileDifferentialCert R) {a t : ℝ}
include C

theorem profileF_pos_or_strictAntiOn (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 R.profileD) :
    0 < R.profileF a t ∨ R.profileFT a t < 0 ∧ StrictAntiOn (R.profileF a) (Icc t R.profileD) := by
  have hz := mk_mem_prod ha ht
  rw [← Plan.cover R.profileD_pos.le] at hz
  obtain ⟨⟨i, j, k, m⟩, he, h⟩ := mem_iUnion₂.mp hz
  have hs := (Plan.cell_subsets R.profileD_pos.le he).2
  cases m with
  | value => exact .inl (R.profileF_pos_of_center hs (C.value i j k he) h.1 h.2)
  | integral =>
    have hneg := C.integral i j k he a h.1
    refine .inr ⟨hneg t h.2, (R.strictAntiOn_profileF_of_neg hs hneg).mono ?_⟩
    apply Icc_subset_Icc h.2.1
    rw [Plan.integral_top he, cut_last]

variable (T : UpperTraceCert R)
include T

theorem profileF_pos_of_lt_d (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Ico 0 R.profileD) :
    0 < R.profileF a t := by
  rcases C.profileF_pos_or_strictAntiOn ha (mem_Icc_of_Ico ht) with hp | ⟨_, hd⟩
  · exact hp
  exact (T.profileF_d_nonneg ha).trans_lt
    (hd (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2)

theorem profileF_nonneg (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 R.profileD) :
    0 ≤ R.profileF a t := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact T.profileF_d_nonneg ha
  exact (C.profileF_pos_of_lt_d T ha ⟨ht.1, h⟩).le

end UpperProfileDifferentialCert

end

end DelaunayDirect
