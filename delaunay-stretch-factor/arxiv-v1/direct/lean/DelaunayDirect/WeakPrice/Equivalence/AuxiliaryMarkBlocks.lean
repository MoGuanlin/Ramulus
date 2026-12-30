module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCoincidentMarks
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def blockCount : ℕ := (Finset.univ.image D.u).card

theorem blockCount_le : D.blockCount ≤ n :=
  Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin n))

theorem blockCount_eq_iff : D.blockCount = n ↔ StrictMono D.u := by
  simpa only [blockCount, Finset.card_univ, Fintype.card_fin, Finset.coe_univ, injOn_univ,
    D.monotone_u.strictMono_iff_injective] using
    (Finset.card_image_iff (s := Finset.univ) (f := D.u))

def blockMark : Fin D.blockCount ↪o ℝ :=
  (Finset.univ.image D.u).orderEmbOfFin rfl

theorem range_blockMark : range D.blockMark = range D.u := by
  refine ((Finset.univ.image D.u).range_orderEmbOfFin rfl).trans ?_
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

def blockIndex (i : Fin n) : Fin D.blockCount :=
  ((Finset.univ.image D.u).orderIsoOfFin rfl).symm
    ⟨D.u i, Finset.mem_image_of_mem D.u (Finset.mem_univ i)⟩

@[simp] theorem blockMark_blockIndex (i : Fin n) : D.blockMark (D.blockIndex i) = D.u i :=
  congrArg Subtype.val (((Finset.univ.image D.u).orderIsoOfFin rfl).apply_symm_apply
    ⟨D.u i, Finset.mem_image_of_mem D.u (Finset.mem_univ i)⟩)

theorem blockIndex_surjective : Function.Surjective D.blockIndex := by
  intro b
  obtain ⟨i, hi⟩ : D.blockMark b ∈ range D.u := by
    rw [← D.range_blockMark]
    exact ⟨b, rfl⟩
  exact ⟨i, D.blockMark.injective ((D.blockMark_blockIndex i).trans hi)⟩

theorem monotone_blockIndex : Monotone D.blockIndex := by
  intro i j hij
  rw [← D.blockMark.le_iff_le, D.blockMark_blockIndex, D.blockMark_blockIndex]
  exact D.monotone_u hij

def blockPrefix (k : Fin (D.blockCount + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (D.blockIndex i).castSucc < k

@[simp] theorem mem_blockPrefix (k : Fin (D.blockCount + 1)) (i : Fin n) :
    i ∈ D.blockPrefix k ↔ (D.blockIndex i).castSucc < k := by
  simp [blockPrefix]

theorem strictMono_blockPrefix : StrictMono D.blockPrefix := by
  refine Fin.strictMono_iff_lt_succ.mpr fun b => ?_
  obtain ⟨i, hi⟩ := D.blockIndex_surjective b
  refine ⟨fun j hj => (D.mem_blockPrefix _ _).mpr
    (((D.mem_blockPrefix _ _).mp hj).trans b.castSucc_lt_succ), fun h => ?_⟩
  have hm : i ∈ D.blockPrefix b.succ := by simp [hi]
  simpa [hi] using h hm

def survivingCell : Fin (D.blockCount + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun k => ⟨(D.blockPrefix k).card, Nat.lt_succ_of_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩)
    (fun _ _ h => Finset.card_lt_card (D.strictMono_blockPrefix h))

@[simp] theorem survivingCell_zero : D.survivingCell 0 = 0 := by
  apply Fin.ext
  change (D.blockPrefix 0).card = 0
  simp [blockPrefix]

@[simp] theorem survivingCell_last : D.survivingCell (Fin.last _) = Fin.last n := by
  apply Fin.ext
  change (D.blockPrefix (Fin.last _)).card = n
  simp [blockPrefix, Fin.castSucc_lt_last]

theorem survivingCell_le_castSucc_iff (k : Fin (D.blockCount + 1)) (i : Fin n) :
    D.survivingCell k ≤ i.castSucc ↔ k ≤ (D.blockIndex i).castSucc := by
  change (D.blockPrefix k).card ≤ i.val ↔ _
  constructor
  · intro h
    by_contra! hlt
    have hs : Finset.Iic i ⊆ D.blockPrefix k := fun j hj =>
      (D.mem_blockPrefix k j).mpr ((Fin.castSucc_le_castSucc_iff.mpr
        (D.monotone_blockIndex (Finset.mem_Iic.mp hj))).trans_lt hlt)
    have := (Finset.card_le_card hs).trans h
    rw [Fin.card_Iic] at this
    exact Nat.not_succ_le_self _ this
  · intro h
    rw [← Fin.card_Iio i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_Iio.mpr (D.monotone_blockIndex.reflect_lt
      (Fin.castSucc_lt_castSucc_iff.mp (((D.mem_blockPrefix k j).mp hj).trans_le h)))

theorem succ_le_survivingCell_iff (i : Fin n) (k : Fin (D.blockCount + 1)) :
    i.succ ≤ D.survivingCell k ↔ (D.blockIndex i).succ ≤ k := by
  rw [← Fin.castSucc_lt_iff_succ_le, ← not_le, D.survivingCell_le_castSucc_iff, not_le,
    Fin.castSucc_lt_iff_succ_le]

theorem mem_range_survivingCell_iff {i j : Fin n} (hij : i.succ = j.castSucc) :
    i.succ ∈ range D.survivingCell ↔ D.u i < D.u j := by
  rw [← D.blockMark_blockIndex i, ← D.blockMark_blockIndex j, D.blockMark.lt_iff_lt,
    ← Fin.succ_le_castSucc_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ((D.succ_le_survivingCell_iff i k).mp hk.ge).trans
      ((D.survivingCell_le_castSucc_iff k j).mp (hk.trans hij).le)
  · intro h
    refine ⟨(D.blockIndex i).succ, le_antisymm ?_
      ((D.succ_le_survivingCell_iff i _).mpr le_rfl)⟩
    rwa [hij, D.survivingCell_le_castSucc_iff]

theorem notMem_range_survivingCell_iff (k : Fin (n + 1)) :
    k ∉ range D.survivingCell ↔
      ∃ i j : Fin n, i.succ = k ∧ j.castSucc = k ∧ D.u i = D.u j := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 from
      fun hk => h ⟨0, D.survivingCell_zero.trans hk.symm⟩)
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (show k ≠ Fin.last n from
      fun hk => h ⟨_, D.survivingCell_last.trans hk.symm⟩)
    have hij := hi.trans hj.symm
    have hle := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
    rw [← hi, D.mem_range_survivingCell_iff hij] at h
    exact ⟨i, j, hi, hj, hle.eq_or_lt.resolve_right h⟩
  · rintro ⟨i, j, rfl, hj, h⟩
    rw [D.mem_range_survivingCell_iff hj.symm, h]
    exact lt_irrefl _

def blockFirst (b : Fin D.blockCount) : Fin n :=
  (D.survivingCell b.castSucc).castPred (by
    rw [← D.survivingCell_last]
    exact D.survivingCell.injective.ne b.castSucc_ne_last)

def blockLast (b : Fin D.blockCount) : Fin n :=
  (D.survivingCell b.succ).pred (by
    rw [← D.survivingCell_zero]
    exact D.survivingCell.injective.ne b.succ_ne_zero)

theorem survivingCell_castSucc (b : Fin D.blockCount) :
    D.survivingCell b.castSucc = (D.blockFirst b).castSucc :=
  (Fin.castSucc_castPred _ _).symm

theorem survivingCell_succ (b : Fin D.blockCount) :
    D.survivingCell b.succ = (D.blockLast b).succ :=
  (Fin.succ_pred _ _).symm

theorem blockFirst_le_last (b : Fin D.blockCount) : D.blockFirst b ≤ D.blockLast b := by
  rw [← Fin.castSucc_lt_succ_iff, ← D.survivingCell_castSucc, ← D.survivingCell_succ]
  exact D.survivingCell.strictMono b.castSucc_lt_succ

theorem blockIndex_eq_iff (i : Fin n) (b : Fin D.blockCount) :
    D.blockIndex i = b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [mem_Icc, ← Fin.castSucc_le_castSucc_iff, ← Fin.succ_le_succ_iff (a := i),
    ← D.survivingCell_castSucc, ← D.survivingCell_succ, D.survivingCell_le_castSucc_iff,
    D.succ_le_survivingCell_iff, Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff]
  exact eq_comm.trans le_antisymm_iff

theorem u_eq_blockMark_iff (i : Fin n) (b : Fin D.blockCount) :
    D.u i = D.blockMark b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [← D.blockMark_blockIndex i, D.blockMark.injective.eq_iff, D.blockIndex_eq_iff]

@[simp] theorem u_blockFirst (b : Fin D.blockCount) : D.u (D.blockFirst b) = D.blockMark b :=
  (D.u_eq_blockMark_iff _ _).mpr (left_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem u_blockLast (b : Fin D.blockCount) : D.u (D.blockLast b) = D.blockMark b :=
  (D.u_eq_blockMark_iff _ _).mpr (right_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem blockIndex_blockFirst (b : Fin D.blockCount) :
    D.blockIndex (D.blockFirst b) = b :=
  (D.blockIndex_eq_iff _ _).mpr (left_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem blockIndex_blockLast (b : Fin D.blockCount) :
    D.blockIndex (D.blockLast b) = b :=
  (D.blockIndex_eq_iff _ _).mpr (right_mem_Icc.mpr (D.blockFirst_le_last b))

theorem block_adjacent {a b : Fin D.blockCount} (hab : a.succ = b.castSucc) :
    (D.blockLast a).succ = (D.blockFirst b).castSucc := by
  rw [← D.survivingCell_succ, ← D.survivingCell_castSucc, hab]

def blockSeparator (b : Fin D.blockCount) : Separator := D.separator (D.blockFirst b)

@[simp] theorem blockSeparator_u (b : Fin D.blockCount) :
    (D.blockSeparator b).u = D.blockMark b := D.u_blockFirst b

theorem strictMono_blockSeparator_u : StrictMono fun b => (D.blockSeparator b).u := by
  simpa only [D.blockSeparator_u] using
    (show StrictMono fun b => D.blockMark b from D.blockMark.strictMono)

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

include C in
theorem separator_eq_iff_u_eq (i j : Fin n) :
    D.separator i = D.separator j ↔ D.u i = D.u j := by
  have step (a b : Fin n) (hab : a ≤ b) (hu : D.u a = D.u b) :
      D.separator a = D.separator b := by
    induction b using Fin.strong_induction_on with
    | _ b ih =>
      rcases hab.eq_or_lt with h | h
      · rw [h]
      have hs := Fin.succ_le_castSucc_iff.mpr h
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr (a.succ_pos.trans_le hs).ne'
      have hak := Fin.succ_le_succ_iff.mp (hs.trans_eq hk.symm)
      have hkb := Fin.succ_le_castSucc_iff.mp hk.le
      have ha := (D.monotone_u hak).antisymm ((D.monotone_u hkb.le).trans_eq hu.symm)
      exact (ih k hkb hak ha).trans (C.separator_eq_of_u_eq hk (ha.symm.trans hu))
  refine ⟨fun h => congrArg Separator.u h, fun h => ?_⟩
  rcases le_total i j with hij | hji
  · exact step i j hij h
  · exact (step j i hji h.symm).symm

include C in
theorem separator_eq_blockSeparator_iff (i : Fin n) (b : Fin D.blockCount) :
    D.separator i = D.blockSeparator b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [SeparatorLimits.blockSeparator, C.separator_eq_iff_u_eq, D.u_blockFirst,
    D.u_eq_blockMark_iff]

include C in
theorem blockSeparator_blockIndex (i : Fin n) :
    D.blockSeparator (D.blockIndex i) = D.separator i :=
  ((C.separator_eq_blockSeparator_iff _ _).mpr ((D.blockIndex_eq_iff _ _).mp rfl)).symm

theorem survivingCell_exit_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.castSucc
    C.vertex k (C.exit k) = (D.blockSeparator b).L ∧
      C.vertex k (C.exit k + 1) = (D.blockSeparator b).U := by
  rw [D.survivingCell_castSucc]
  exact C.exit_endpoints (D.blockFirst b)

theorem survivingCell_entry_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.succ
    C.vertex k (C.entry k) = (D.blockSeparator b).U ∧
      C.vertex k (C.entry k + 1) = (D.blockSeparator b).L := by
  have he := (C.separator_eq_blockSeparator_iff _ b).mpr
    (right_mem_Icc.mpr (D.blockFirst_le_last b))
  rw [D.survivingCell_succ, ← he]
  exact C.entry_endpoints (D.blockLast b)

theorem zero_outer_gaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    ∀ x, x ≠ C.entry k → x ≠ C.exit k → C.gap k x = 0 := by
  obtain ⟨i, j, rfl, hj, hu⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  exact (C.u_eq_iff_zero_outer_gaps hj.symm).mp hu

theorem survivingCell_pos_outer_gap {a b : Fin D.blockCount} (hab : a.succ = b.castSucc) :
    let k := D.survivingCell a.succ
    ∃ x, x ≠ C.entry k ∧ x ≠ C.exit k ∧ 0 < C.gap k x := by
  rw [D.survivingCell_succ]
  apply (C.u_lt_iff_exists_pos_outer_gap (D.block_adjacent hab)).mp
  rw [D.u_blockLast, D.u_blockFirst]
  exact D.blockMark.strictMono (Fin.succ_le_castSucc_iff.mp hab.le)

end CellLimits

end DelaunayDirect.SaturatedPrice
