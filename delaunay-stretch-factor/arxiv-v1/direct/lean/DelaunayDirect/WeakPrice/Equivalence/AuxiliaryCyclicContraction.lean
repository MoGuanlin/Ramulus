module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySurvivingGaps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

namespace CyclicContraction

open scoped Fin.NatCast

variable {m : ℕ} (s : Finset (Fin m))

def start : Fin s.card ↪o Fin m := s.orderEmbOfFin rfl

theorem start_mem (i : Fin s.card) : start s i ∈ s := s.orderEmbOfFin_mem rfl i

theorem range_start : Set.range (start s) = s := s.range_orderEmbOfFin rfl

theorem exists_start_iff (x : Fin m) : (∃ i, start s i = x) ↔ x ∈ s :=
  Set.ext_iff.mp (range_start s) x

theorem sum_start {α : Type*} [AddCommMonoid α] (f : Fin m → α) :
    ∑ i, f (start s i) = ∑ x ∈ s, f x := by
  have he : Finset.univ.map (start s).toEmbedding = s := s.map_orderEmbOfFin_univ rfl
  simpa only [he] using! (Finset.sum_map Finset.univ (start s).toEmbedding f).symm

def countBefore (x : Fin m) : ℕ := (s.filter (· < x)).card

theorem countBefore_start (i : Fin s.card) : countBefore s (start s i) = i.val := by
  have he : s.filter (· < start s i) = (Finset.Iio i).map (start s).toEmbedding := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hi⟩
      obtain ⟨j, rfl⟩ := (exists_start_iff s x).mpr hx
      exact ⟨j, Finset.mem_Iio.mpr ((start s).lt_iff_lt.mp hi), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨start_mem s j, (start s).strictMono (Finset.mem_Iio.mp hj)⟩
  rw [countBefore, he, Finset.card_map, Fin.card_Iio]

variable [NeZero s.card]

def index (x : Fin m) : Fin s.card := (countBefore s x : Fin s.card)

@[simp] theorem index_start (i : Fin s.card) : index s (start s i) = i := by
  rw [index, countBefore_start, Fin.cast_val_eq_self]

theorem start_index_of_mem {x : Fin m} (hx : x ∈ s) : start s (index s x) = x := by
  obtain ⟨i, rfl⟩ := (exists_start_iff s x).mpr hx
  rw [index_start]

variable [NeZero m]

@[simp] theorem index_zero : index s 0 = 0 := by
  simp [index, countBefore]

theorem index_add_one (x : Fin m) :
    index s (x + 1) = ((s.filter (· ≤ x)).card : Fin s.card) := by
  by_cases h : x.val + 1 < m
  · have he : s.filter (· < x + 1) = s.filter (· ≤ x) := by
      apply Finset.filter_congr
      intro y _
      rw [Fin.lt_def, Fin.val_add_one_of_lt' h, Nat.lt_succ_iff, Fin.le_def]
    rw [index, countBefore, he]
  · have hm : x.val.succ = m := by omega
    have he : x + 1 = 0 := by
      rw [← Fin.cast_val_eq_self x, ← Nat.cast_succ, hm, Fin.natCast_self]
    have hall : ∀ y ∈ s, y ≤ x := fun y _ => Fin.le_def.mpr (by omega)
    rw [he, index_zero, Finset.card_filter_eq_iff.mpr hall, Fin.natCast_self]

theorem index_add_one_of_notMem {x : Fin m} (hx : x ∉ s) :
    index s (x + 1) = index s x := by
  have he : s.filter (· ≤ x) = s.filter (· < x) :=
    Finset.filter_congr fun _ hy => Ne.le_iff_lt (fun h => hx (h ▸ hy))
  rw [index_add_one, he]
  rfl

theorem index_add_one_of_mem {x : Fin m} (hx : x ∈ s) :
    index s (x + 1) = index s x + 1 := by
  have he : s.filter (· ≤ x) = insert x (s.filter (· < x)) := by
    ext y
    by_cases h : y = x
    · simp [h, hx]
    · simp [h, Ne.le_iff_lt h]
  rw [index_add_one, he, Finset.card_insert_of_notMem (by simp), Nat.cast_succ]
  rfl

variable {α : Type*} (v : Fin m → α)

theorem value_start_index (hv : ∀ x, x ∉ s → v x = v (x + 1)) (x : Fin m) :
    v (start s (index s x)) = v x := by
  obtain ⟨y, hy, he⟩ := BoundaryRun.exists_mem_eq_of_eq_succ (fun z => (index s z, v z))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero (NeZero.ne s.card)))
    (fun z hz => Prod.ext (index_add_one_of_notMem s hz).symm (hv z hz)) x
  obtain ⟨hi, hvy⟩ := Prod.mk.inj he
  rw [← hi, start_index_of_mem s hy, hvy]

end CyclicContraction

noncomputable section

namespace CellLimits

open CyclicContraction Real Set

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  (k : Fin (n + 1))

def contractedLast : ℕ := (C.positiveGaps k).card - 1

theorem contractedLast_add_one : C.contractedLast k + 1 = (C.positiveGaps k).card :=
  Nat.sub_add_cancel (Finset.card_pos.mpr (C.positiveGaps_nonempty k))

abbrev ContractedVertex := Fin (C.contractedLast k + 1)

instance instNeZeroCardPositiveGaps : NeZero (C.positiveGaps k).card :=
  NeZero.of_pos (Finset.card_pos.mpr (C.positiveGaps_nonempty k))

def contractedNumbering : C.ContractedVertex k ≃o Fin (C.positiveGaps k).card :=
  Fin.castOrderIso (C.contractedLast_add_one k)

def retainedStart : C.ContractedVertex k ↪o D.boundary.CellVertex k :=
  (C.contractedNumbering k).toOrderEmbedding.trans (start (C.positiveGaps k))

theorem retainedStart_mem (i : C.ContractedVertex k) :
    C.retainedStart k i ∈ C.positiveGaps k :=
  start_mem _ (C.contractedNumbering k i)

def contractIndex (x : D.boundary.CellVertex k) : C.ContractedVertex k :=
  (C.contractedNumbering k).symm (index (C.positiveGaps k) x)

@[simp] theorem contractIndex_retainedStart (i : C.ContractedVertex k) :
    C.contractIndex k (C.retainedStart k i) = i := by
  change (C.contractedNumbering k).symm (index _ (start _ (C.contractedNumbering k i))) = i
  rw [index_start, OrderIso.symm_apply_apply]

theorem retainedStart_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.retainedStart k (C.contractIndex k x) = x := by
  change start _ (C.contractedNumbering k (C.contractIndex k x)) = x
  rw [contractIndex, OrderIso.apply_symm_apply,
    start_index_of_mem _ ((C.mem_positiveGaps k x).mpr hx)]

theorem contractIndex_add_one_of_pos {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractIndex k (x + 1) = C.contractIndex k x + 1 := by
  rw [contractIndex, index_add_one_of_mem _ ((C.mem_positiveGaps k x).mpr hx), contractIndex]
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one',
    C.contractedLast_add_one]

def contractedVertex (i : C.ContractedVertex k) : ℂ := C.vertex k (C.retainedStart k i)

def contractedGap (i : C.ContractedVertex k) : ℝ := C.gap k (C.retainedStart k i)

@[simp] theorem contractedVertex_contractIndex (x : D.boundary.CellVertex k) :
    C.contractedVertex k (C.contractIndex k x) = C.vertex k x := by
  change C.vertex k (start _ (C.contractedNumbering k (C.contractIndex k x))) = _
  rw [contractIndex, OrderIso.apply_symm_apply]
  exact value_start_index _ _ (fun y hy =>
    (C.vertex_eq_succ_iff k y).mpr ((C.notMem_positiveGaps k y).mp hy)) x

theorem contractIndex_eq_succ_iff (x : D.boundary.CellVertex k) :
    C.contractIndex k x = C.contractIndex k (x + 1) ↔ C.gap k x = 0 := by
  constructor
  · intro h
    rw [← C.vertex_eq_succ_iff, ← C.contractedVertex_contractIndex k x,
      ← C.contractedVertex_contractIndex k (x + 1), h]
  · intro h
    rw [contractIndex, contractIndex,
      index_add_one_of_notMem _ ((C.notMem_positiveGaps k x).mpr h)]

theorem contracted_endpoints {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractedVertex k (C.contractIndex k x) = C.vertex k x ∧
      C.contractedVertex k (C.contractIndex k x + 1) = C.vertex k (x + 1) := by
  rw [← C.contractIndex_add_one_of_pos k hx]
  exact ⟨C.contractedVertex_contractIndex k _, C.contractedVertex_contractIndex k _⟩

theorem contractedVertex_add_one (i : C.ContractedVertex k) :
    C.contractedVertex k (i + 1) = C.vertex k (C.retainedStart k i + 1) := by
  have hx := (C.mem_positiveGaps k _).mp (C.retainedStart_mem k i)
  simpa only [C.contractIndex_retainedStart] using (C.contracted_endpoints k hx).2

theorem contractedGap_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractedGap k (C.contractIndex k x) = C.gap k x := by
  rw [contractedGap, C.retainedStart_contractIndex k hx]

theorem contractedGap_mem (i : C.ContractedVertex k) : C.contractedGap k i ∈ Ioo 0 (2 * π) :=
  ⟨(C.mem_positiveGaps k _).mp (C.retainedStart_mem k i), C.gap_lt_two_pi k _⟩

theorem sum_contractedGap : ∑ i, C.contractedGap k i = 2 * π := by
  exact (Equiv.sum_comp (C.contractedNumbering k).toEquiv
    (fun j => C.gap k (start (C.positiveGaps k) j))).trans
    ((sum_start _ _).trans (C.sum_positiveGaps k))

theorem rotate_contractedGap (i : C.ContractedVertex k) :
    circleMap 0 1 (C.contractedGap k i) * (C.contractedVertex k i - C.center k) =
      C.contractedVertex k (i + 1) - C.center k := by
  rw [C.contractedVertex_add_one]
  exact C.rotate_gap k (C.retainedStart k i)

theorem contracted_exit_endpoints (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    let i := C.contractIndex j (C.exit j)
    C.contractedVertex j i = (D.blockSeparator b).L ∧
      C.contractedVertex j (i + 1) = (D.blockSeparator b).U := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  obtain ⟨hl, hu⟩ := C.contracted_endpoints _ hx
  obtain ⟨el, eu⟩ := C.survivingCell_exit_endpoints b
  exact ⟨hl.trans el, hu.trans eu⟩

theorem contracted_entry_endpoints (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    let i := C.contractIndex j (C.entry j)
    C.contractedVertex j i = (D.blockSeparator b).U ∧
      C.contractedVertex j (i + 1) = (D.blockSeparator b).L := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  obtain ⟨hu, hl⟩ := C.contracted_endpoints _ hx
  obtain ⟨eu, el⟩ := C.survivingCell_entry_endpoints b
  exact ⟨hu.trans eu, hl.trans el⟩

end CellLimits

end

end DelaunayDirect.SaturatedPrice
