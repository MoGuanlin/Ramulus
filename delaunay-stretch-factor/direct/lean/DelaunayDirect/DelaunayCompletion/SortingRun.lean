module

public import DelaunayDirect.DelaunayCompletion.CyclicScan

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily Inversion PeriodicSwap Real

variable {M n : ℕ} {β : ℤ → ℝ} {rs xs ys : List ℤ} {r : ℤ}

namespace SortingRun

def replay (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) : ℤ → ℝ :=
  rs.foldl (fun γ k => exchange M k γ) β

@[simp] theorem replay_nil : replay M β [] = β := rfl

theorem replay_cons : replay M β (r :: rs) = replay M (exchange M r β) rs := rfl

theorem replay_append : replay M β (xs ++ ys) = replay M (replay M β xs) ys :=
  List.foldl_append

def Along (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) (P : (ℤ → ℝ) → ℤ → Prop) : Prop :=
  ∀ (xs : List ℤ) (r : ℤ) (ys : List ℤ), rs = xs ++ r :: ys → P (replay M β xs) r

variable {P : (ℤ → ℝ) → ℤ → Prop}

@[simp] theorem along_nil : Along M β [] P := by
  intro xs r ys h
  simp at h

theorem along_cons :
    Along M β (r :: rs) P ↔ P β r ∧ Along M (exchange M r β) rs P := by
  constructor
  · intro h
    exact ⟨h [] r rs rfl, fun xs k ys e => h (r :: xs) k ys (by rw [e]; rfl)⟩
  · rintro ⟨hr, ht⟩ (_ | ⟨s, xs⟩) k ys e
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact hr
    · obtain ⟨rfl, he⟩ := List.cons.inj e
      exact ht xs k ys he

theorem along_append :
    Along M β (xs ++ ys) P ↔ Along M β xs P ∧ Along M (replay M β xs) ys P := by
  induction xs generalizing β with
  | nil => simp
  | cons r xs ih =>
    rw [List.cons_append, along_cons, ih, along_cons, replay_cons, and_assoc]

def Strict (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) : Prop :=
  Along M β rs fun γ k => Inversion γ k (k + 1)

def Acute (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) : Prop :=
  Along M β rs fun γ k => γ k - γ (k + 1) ∈ Set.Ioo 0 (π / 2)

theorem strict_cons :
    Strict M β (r :: rs) ↔ Inversion β r (r + 1) ∧ Strict M (exchange M r β) rs :=
  along_cons

theorem strict_append :
    Strict M β (xs ++ ys) ↔ Strict M β xs ∧ Strict M (replay M β xs) ys :=
  along_append

structure Complete (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) : Prop where
  strict : Strict M β rs
  acute : Acute M β rs
  length_eq : rs.length = (classes M β).ncard
  invariant : SortingInvariant M (replay M β rs)
  stopped : cyclicScan M (replay M β rs) = none
  monotone : Monotone (replay M β rs)

end SortingRun

open SortingRun

namespace SortingInvariant

variable (hs : SortingInvariant M β)
include hs

theorem run (hr : Strict M β rs) :
    SortingInvariant M (replay M β rs) ∧
      (classes M (replay M β rs)).ncard + rs.length = (classes M β).ncard := by
  induction rs generalizing β with
  | nil => exact ⟨hs, rfl⟩
  | cons r rs ih =>
    obtain ⟨hi, ht⟩ := strict_cons.mp hr
    obtain ⟨_, hs', hc⟩ := hs.step hi
    obtain ⟨hf, he⟩ := ih hs' ht
    exact ⟨hf, by rw [replay_cons, List.length_cons, ← Nat.add_assoc, he, hc]⟩

theorem acute (hr : Strict M β rs) : Acute M β rs := by
  intro xs r ys e
  subst rs
  obtain ⟨hx, ht⟩ := strict_append.mp hr
  exact ((hs.run hx).1.step (strict_cons.mp ht).1).1

theorem length_le (hr : Strict M β rs) : rs.length ≤ (classes M β).ncard :=
  (Nat.le_add_left _ _).trans_eq (hs.run hr).2

theorem monotone_iff_length (hr : Strict M β rs) :
    Monotone (replay M β rs) ↔ rs.length = (classes M β).ncard := by
  obtain ⟨hf, hc⟩ := hs.run hr
  rw [← classes_eq_empty_iff M, ← Set.ncard_eq_zero hf.finite]
  omega

theorem extend_iff (hr : Strict M β rs) :
    (∃ r, Strict M β (rs ++ [r])) ↔ rs.length < (classes M β).ncard := by
  constructor
  · rintro ⟨r, he⟩
    simpa only [List.length_append, List.length_singleton, Nat.add_one_le_iff] using hs.length_le he
  · intro hlt
    obtain ⟨hf, hc⟩ := hs.run hr
    obtain ⟨t, ht⟩ := hf.scan_some_iff.mpr (by omega)
    exact ⟨t, strict_append.mpr ⟨hr, strict_cons.mpr
      ⟨(cyclicScan_eq_some_iff.mp ht).2.1, along_nil⟩⟩⟩

theorem complete_iff (hr : Strict M β rs) :
    Complete M β rs ↔ rs.length = (classes M β).ncard := by
  refine ⟨fun h => h.length_eq, fun he => ?_⟩
  obtain ⟨hf, hc⟩ := hs.run hr
  exact ⟨hr, hs.acute hr, he, hf, hf.scan_none_iff.mpr (by omega),
    (hs.monotone_iff_length hr).mpr he⟩

theorem complete_iff_maximal (hr : Strict M β rs) :
    Complete M β rs ↔ ¬ ∃ r, Strict M β (rs ++ [r]) := by
  rw [hs.complete_iff hr, hs.extend_iff hr, not_lt]
  exact ⟨Eq.ge, le_antisymm (hs.length_le hr)⟩

end SortingInvariant

namespace SortingRun

def Scanned (M : ℕ) (β : ℤ → ℝ) (rs : List ℤ) : Prop :=
  Along M β rs fun γ k => ∃ t : ℕ, cyclicScan M γ = some t ∧ k = t

theorem Scanned.strict (h : Scanned M β rs) : Strict M β rs := by
  intro xs k ys e
  obtain ⟨t, ht, rfl⟩ := h xs k ys e
  exact (cyclicScan_eq_some_iff.mp ht).2.1

noncomputable def scanSlots (M : ℕ) : (ℤ → ℝ) → ℕ → List ℤ
  | _, 0 => []
  | β, n + 1 =>
    match cyclicScan M β with
    | none => []
    | some t => (t : ℤ) :: scanSlots M (exchange M t β) n

theorem scanSlots_spec (M : ℕ) (β : ℤ → ℝ) (n : ℕ) :
    let rs := scanSlots M β n
    Scanned M β rs ∧ rs.length ≤ n ∧
      (rs.length = n ∨ cyclicScan M (replay M β rs) = none) := by
  induction n generalizing β with
  | zero => exact ⟨along_nil, le_rfl, Or.inl rfl⟩
  | succ n ih =>
    dsimp only [scanSlots]
    cases ht : cyclicScan M β with
    | none => exact ⟨along_nil, Nat.zero_le _, Or.inr ht⟩
    | some t =>
      obtain ⟨hscan, hle, hend⟩ := ih (exchange M t β)
      exact ⟨along_cons.mpr ⟨⟨t, ht, rfl⟩, hscan⟩, Nat.succ_le_succ hle,
        hend.imp_left (congrArg Nat.succ)⟩

end SortingRun

namespace SortingInvariant

variable (hs : SortingInvariant M β)
include hs

theorem scanSlots_length (n : ℕ) :
    (scanSlots M β n).length = min n (classes M β).ncard := by
  obtain ⟨hscan, hle, hend⟩ := scanSlots_spec M β n
  obtain ⟨hf, hc⟩ := hs.run hscan.strict
  rw [hf.scan_none_iff] at hend
  omega

theorem scanSlots_complete_iff :
    Complete M β (scanSlots M β n) ↔ (classes M β).ncard ≤ n := by
  rw [hs.complete_iff (scanSlots_spec M β n).1.strict, hs.scanSlots_length, min_eq_right_iff]

theorem sort (hn : (classes M β).ncard ≤ n) :
    Scanned M β (scanSlots M β n) ∧ Complete M β (scanSlots M β n) :=
  ⟨(scanSlots_spec M β n).1, hs.scanSlots_complete_iff.mpr hn⟩

theorem scanSlots_eq_nil_iff (hn : 0 < n) :
    scanSlots M β n = [] ↔ Monotone β := by
  rw [← List.length_eq_zero_iff, hs.scanSlots_length, ← classes_eq_empty_iff M,
    ← Set.ncard_eq_zero hs.finite]
  omega

end SortingInvariant

namespace CapBoundary.Admissible

variable {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  (ha : D.Admissible h m φ)
include ha

theorem run_length_le (hr : Strict (start m b) (initialArg b m D.α φ) rs) :
    rs.length ≤ start m b * (start m b - 1) :=
  (ha.initial_sortingInvariant.length_le hr).trans ha.initial_inversion_count.2

theorem sorting_run :
    let M := start m b
    let β := initialArg b m D.α φ
    let rs := scanSlots M β (M * (M - 1))
    Scanned M β rs ∧ Complete M β rs ∧ rs.length ≤ M * (M - 1) := by
  obtain ⟨hscan, hdone⟩ := ha.initial_sortingInvariant.sort ha.initial_inversion_count.2
  exact ⟨hscan, hdone, ha.run_length_le hdone.strict⟩

end CapBoundary.Admissible
end DelaunayDirect.DelaunayCompletion
