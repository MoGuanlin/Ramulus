module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Take

@[expose] public section

namespace DelaunayDirect.SaturatedPrice.RunGluing

variable {k : ℕ} (r : Fin k → ℕ)

theorem partialSum_last : Fin.partialSum r (Fin.last k) = ∑ i, r i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

theorem monotone_partialSum : Monotone (Fin.partialSum r) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  rw [Fin.partialSum_succ]
  exact Nat.le_add_right _ _

def cut (a : Fin (k + 1)) : Fin ((∑ i, r i) + 1) :=
  ⟨Fin.partialSum r a, Nat.lt_succ_of_le
    ((monotone_partialSum r a.le_last).trans_eq (partialSum_last r))⟩

@[simp] theorem cut_zero : cut r 0 = 0 := Fin.ext (Fin.partialSum_zero r)

@[simp] theorem cut_last : cut r (Fin.last k) = Fin.last _ := Fin.ext (partialSum_last r)

theorem monotone_cut : Monotone (cut r) := fun _ _ h => monotone_partialSum r h

theorem val_cut_succ (i : Fin k) :
    (cut r i.succ).val = (cut r i.castSucc).val + r i :=
  Fin.partialSum_succ r i

theorem cut_step_eq_iff (i : Fin k) : cut r i.castSucc = cut r i.succ ↔ r i = 0 := by
  rw [Fin.ext_iff, val_cut_succ]
  omega

theorem cut_step_lt_iff (i : Fin k) : cut r i.castSucc < cut r i.succ ↔ 0 < r i := by
  rw [Fin.lt_def, val_cut_succ]
  omega

private theorem eq_of_adjacent {α : Type*} {f : Fin (k + 1) → α} {a b : Fin (k + 1)}
    (hab : a ≤ b) (h : ∀ m : Fin k, a ≤ m.castSucc → m.succ ≤ b → f m.castSucc = f m.succ) :
    f a = f b := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm hab (Fin.zero_le _)]
  | succ m ih =>
    rcases hab.eq_or_lt with rfl | hl
    · rfl
    have hm := Fin.le_castSucc_iff.mpr hl
    exact (ih hm fun t ht ht' => h t ht (ht'.trans m.castSucc_lt_succ.le)).trans (h m hm le_rfl)

theorem cut_eq_iff {a b : Fin (k + 1)} (hab : a ≤ b) :
    cut r a = cut r b ↔ ∀ m : Fin k, a ≤ m.castSucc → m.succ ≤ b → r m = 0 := by
  constructor
  · intro h m ha hb
    apply (cut_step_eq_iff r m).mp
    exact le_antisymm (monotone_cut r m.castSucc_lt_succ.le)
      ((monotone_cut r hb).trans (h.symm.trans_le (monotone_cut r ha)))
  · exact fun h => eq_of_adjacent hab fun m ha hb => (cut_step_eq_iff r m).mpr (h m ha hb)

def index (i : Fin k) (x : Fin (r i + 1)) : Fin ((∑ j, r j) + 1) :=
  ⟨(cut r i.castSucc).val + x.val, by
    have h := (cut r i.succ).isLt
    rw [val_cut_succ] at h
    omega⟩

theorem val_index (i : Fin k) (x : Fin (r i + 1)) :
    (index r i x).val = (∑ j with j < i, r j) + x.val := by
  change Fin.partialSum r i.castSucc + x.val = _
  rw [Fin.partialSum, List.sum_take_ofFn]
  rfl

@[simp] theorem index_zero (i : Fin k) : index r i 0 = cut r i.castSucc := by
  ext
  simp [index]

@[simp] theorem index_last (i : Fin k) : index r i (Fin.last _) = cut r i.succ :=
  Fin.ext (val_cut_succ r i).symm

theorem strictMono_index (i : Fin k) : StrictMono (index r i) := by
  intro x y h
  exact Nat.add_lt_add_left h _

theorem index_bounds (i : Fin k) (x : Fin (r i + 1)) :
    cut r i.castSucc ≤ index r i x ∧ index r i x ≤ cut r i.succ := by
  rw [← index_zero, ← index_last]
  exact ⟨(strictMono_index r i).monotone (Fin.zero_le _),
    (strictMono_index r i).monotone (Fin.le_last _)⟩

theorem index_eq_iff_of_lt {i j : Fin k} (hij : i < j)
    (x : Fin (r i + 1)) (y : Fin (r j + 1)) :
    index r i x = index r j y ↔
      x = Fin.last _ ∧ y = 0 ∧ ∀ m, i < m → m < j → r m = 0 := by
  have h := Fin.succ_le_castSucc_iff.mpr hij
  have hc := cut_eq_iff r h
  simp only [Fin.succ_le_castSucc_iff] at hc
  rw [← hc]
  have hle := monotone_cut r h
  simp only [Fin.le_def, Fin.ext_iff, index, Fin.val_last, Fin.val_zero, val_cut_succ] at hle ⊢
  omega

theorem index_join {i j : Fin k} (h : i.succ = j.castSucc) :
    index r i (Fin.last _) = index r j 0 := by
  rw [index_last, index_zero, h]

abbrev stepEquiv : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) := finSigmaFinEquiv

theorem val_stepEquiv (i : Fin k) (x : Fin (r i)) :
    (stepEquiv r ⟨i, x⟩).val = (cut r i.castSucc).val + x.val := by
  change (finSigmaFinEquiv (n := r) ⟨i, x⟩).val = ((List.ofFn r).take i.val).sum + x.val
  rw [finSigmaFinEquiv_apply, ← Fin.ofFn_take_eq_take_ofFn i.isLt.le, Fin.sum_ofFn]
  rfl

theorem index_castSucc (i : Fin k) (x : Fin (r i)) :
    index r i x.castSucc = (stepEquiv r ⟨i, x⟩).castSucc :=
  Fin.ext (val_stepEquiv r i x).symm

theorem index_succ (i : Fin k) (x : Fin (r i)) :
    index r i x.succ = (stepEquiv r ⟨i, x⟩).succ :=
  Fin.ext (congrArg Nat.succ (val_stepEquiv r i x).symm)

def locate (hk : 0 < k) : Fin ((∑ i, r i) + 1) → Σ i, Fin (r i + 1) :=
  Fin.cases ⟨⟨0, hk⟩, 0⟩ fun s =>
    let t := (stepEquiv r).symm s
    ⟨t.1, t.2.succ⟩

@[simp] theorem index_locate (hk : 0 < k) (z : Fin ((∑ i, r i) + 1)) :
    index r (locate r hk z).1 (locate r hk z).2 = z := by
  cases z using Fin.cases with
  | zero =>
    rw [locate, Fin.cases_zero, index_zero]
    exact cut_zero r
  | succ s =>
    simp only [locate, Fin.cases_succ, index_succ]
    exact congrArg Fin.succ ((stepEquiv r).apply_symm_apply s)

theorem exists_index (hk : 0 < k) (z : Fin ((∑ i, r i) + 1)) :
    ∃ i x, index r i x = z :=
  ⟨_, _, index_locate r hk z⟩

variable {α : Type*}

def Compatible (v : ∀ i, Fin (r i + 1) → α) : Prop :=
  ∀ i j : Fin k, i.succ = j.castSucc → v i (Fin.last _) = v j 0

def glue (hk : 0 < k) (v : ∀ i, Fin (r i + 1) → α) (z : Fin ((∑ i, r i) + 1)) : α :=
  v (locate r hk z).1 (locate r hk z).2

variable {r} {v : ∀ i, Fin (r i + 1) → α}

theorem Compatible.ends (hv : Compatible r v) {i j : Fin k} (hij : i < j)
    (hz : ∀ m, i < m → m < j → r m = 0) : v i (Fin.last _) = v j 0 := by
  let f : Fin (k + 1) → α := Fin.cases (v i 0) fun m => v m (Fin.last _)
  have hend (m : Fin k) : f m.succ = v m (Fin.last _) := Fin.cases_succ m
  have hstart (m : Fin k) (hm : i < m) : f m.castSucc = v m 0 := by
    rcases Fin.eq_zero_or_eq_succ m.castSucc with h | ⟨p, h⟩
    · have hzero : m.val = 0 := congrArg Fin.val h
      omega
    rw [h, hend, hv p m h.symm]
  rw [← hend i, ← hstart j hij]
  refine eq_of_adjacent (Fin.succ_le_castSucc_iff.mpr hij) ?_
  intro m hm hm'
  rw [Fin.succ_le_castSucc_iff] at hm hm'
  rw [hstart m hm, hend]
  exact congrArg (v m) (Fin.ext (hz m hm hm').symm)

theorem Compatible.eq_of_index_eq (hv : Compatible r v)
    {i j : Fin k} {x : Fin (r i + 1)} {y : Fin (r j + 1)}
    (h : index r i x = index r j y) : v i x = v j y := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨rfl, rfl, hz⟩ := (index_eq_iff_of_lt r hij x y).mp h
    exact hv.ends hij hz
  · exact congrArg (v i) ((strictMono_index r i).injective h)
  · obtain ⟨rfl, rfl, hz⟩ := (index_eq_iff_of_lt r hji y x).mp h.symm
    exact (hv.ends hji hz).symm

theorem Compatible.glue_index (hv : Compatible r v) (hk : 0 < k) (i : Fin k)
    (x : Fin (r i + 1)) : glue r hk v (index r i x) = v i x :=
  hv.eq_of_index_eq (index_locate r hk _)

theorem compatible_iff_existsUnique (hk : 0 < k) :
    Compatible r v ↔ ∃! f : Fin ((∑ i, r i) + 1) → α, ∀ i x, f (index r i x) = v i x := by
  constructor
  · intro hv
    refine ⟨glue r hk v, hv.glue_index hk, ?_⟩
    intro f hf
    funext z
    obtain ⟨i, x, rfl⟩ := exists_index r hk z
    rw [hf, hv.glue_index]
  · rintro ⟨f, hf, _⟩ i j hij
    rw [← hf, ← hf, index_join r hij]

end DelaunayDirect.SaturatedPrice.RunGluing
