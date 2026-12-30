module

public import DelaunayDirect.DelaunayCompletion.InversionClasses

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.PeriodicSwap

open CapFamily Inversion Real

variable {M : ℕ} {r k q u v : ℤ}

def pair (M : ℕ) (r q : ℤ) : Set ℤ := {r + q * M, r + 1 + q * M}

theorem mem_pair : k ∈ pair M r q ↔ k = r + q * M ∨ k = r + 1 + q * M := by
  simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem div_of_mem_pair (hM : 2 ≤ M) (hk : k ∈ pair M r q) : (k - r) / M = q := by
  rw [mem_pair] at hk
  have h : 0 ≤ k - r - q * M ∧ k - r - q * M < M := by omega
  have he := Int.ediv_eq_zero_of_lt h.1 h.2
  rw [Int.sub_mul_ediv_right _ _ (by omega : (M : ℤ) ≠ 0)] at he
  exact sub_eq_zero.mp he

theorem pairwise_disjoint (hM : 2 ≤ M) (r : ℤ) :
    Pairwise fun p q => Disjoint (pair M r p) (pair M r q) := by
  intro p q hpq
  exact Set.disjoint_left.mpr fun _ hp hq =>
    hpq ((div_of_mem_pair hM hp).symm.trans (div_of_mem_pair hM hq))

def move (M : ℕ) (r k : ℤ) : ℤ :=
  let i := slotResidue M (k - r)
  if i = 0 then k + 1 else if i = 1 then k - 1 else k

theorem move_add_mul (M : ℕ) (r k q : ℤ) :
    move M r (k + q * M) = move M r k + q * M := by
  simp only [move, add_sub_right_comm k (q * M) r, slotResidue_add_mul]
  split_ifs <;> omega

theorem move_add_period (M : ℕ) (r k : ℤ) :
    move M r (k + M) = move M r k + M := by
  simpa using move_add_mul M r k 1

theorem move_of_translate (M : ℕ) (r q : ℤ) : move M (r + q * M) = move M r := by
  funext k
  have he : k - (r + q * M) = k - r + (-q) * M := by
    rw [neg_mul, sub_add_eq_sub_sub, sub_eq_add_neg (k - r)]
  simp only [move, he, slotResidue_add_mul]

theorem move_left (M : ℕ) (r : ℤ) : move M r r = r + 1 := by
  simp [move, slotResidue]

theorem move_bounds (M : ℕ) (r k : ℤ) : k - 1 ≤ move M r k ∧ move M r k ≤ k + 1 := by
  simp only [move]
  split_ifs <;> omega

variable (hM : 2 ≤ M)
include hM

theorem move_right (r : ℤ) : move M r (r + 1) = r := by
  have h1 : slotResidue M 1 = 1 := slotResidue_natCast (show 1 < M by omega)
  simp [move, h1]

theorem move_pair (r q : ℤ) :
    move M r (r + q * M) = r + 1 + q * M ∧ move M r (r + 1 + q * M) = r + q * M := by
  rw [move_add_mul, move_add_mul, move_left, move_right hM]
  exact ⟨rfl, rfl⟩

theorem move_eq_self_iff (r k : ℤ) : move M r k = k ↔ ∀ q, k ∉ pair M r q := by
  constructor
  · intro he q hk
    rcases mem_pair.mp hk with rfl | rfl
    · rw [(move_pair hM r q).1] at he
      omega
    · rw [(move_pair hM r q).2] at he
      omega
  · intro hout
    have hd := slotResidue_add_div_mul (show 0 < M by omega) (k - r)
    specialize hout ((k - r) / M)
    rw [mem_pair] at hout
    simp only [move]
    split_ifs <;> omega

theorem involutive (r : ℤ) : Function.Involutive (move M r) := by
  intro k
  by_cases hk : ∃ q, k ∈ pair M r q
  · obtain ⟨q, hq⟩ := hk
    obtain ⟨hl, hr⟩ := move_pair hM r q
    rcases mem_pair.mp hq with rfl | rfl
    · rw [hl, hr]
    · rw [hr, hl]
  · have he := (move_eq_self_iff hM r k).mpr (not_exists.mp hk)
    rw [he, he]

def perm (hM : 2 ≤ M) (r : ℤ) : Equiv.Perm ℤ := (involutive hM r).toPerm _

@[simp] theorem perm_apply (r k : ℤ) : perm hM r k = move M r k := rfl

theorem reverse_iff (r : ℤ) (huv : u < v) :
    move M r v < move M r u ↔ rep M (u, v) = rep M (r, r + 1) := by
  rw [eq_comm (a := rep M (u, v)), rep_eq_iff (show 0 < M by omega)]
  constructor
  · intro hrev
    have hv := (move_bounds M r v).1
    have hu := (move_bounds M r u).2
    have hg : v = u + 1 := by omega
    have hs : move M r u = u + 1 := by omega
    have hd := slotResidue_add_div_mul (show 0 < M by omega) (u - r)
    have hq : u = r + (u - r) / M * M := by
      simp only [move] at hs
      split_ifs at hs <;> omega
    exact ⟨(u - r) / M, hq, by omega⟩
  · rintro ⟨q, rfl, rfl⟩
    obtain ⟨hl, hr⟩ := move_pair hM r q
    rw [hl, hr]
    omega

theorem order_iff (r : ℤ) (huv : u < v) :
    move M r u < move M r v ↔ rep M (u, v) ≠ rep M (r, r + 1) := by
  rw [Ne, ← reverse_iff hM r huv]
  have hne := (involutive hM r).injective.ne huv.ne
  omega

def exchange (M : ℕ) (r : ℤ) (β : ℤ → ℝ) : ℤ → ℝ := β ∘ move M r

theorem exchange_move (r : ℤ) (β : ℤ → ℝ) (k : ℤ) :
    exchange M r β (move M r k) = β k := by
  rw [exchange, Function.comp_apply, involutive hM r k]

theorem exchange_pair (r : ℤ) (β : ℤ → ℝ) (q : ℤ) :
    exchange M r β (r + q * M) = β (r + 1 + q * M) ∧
      exchange M r β (r + 1 + q * M) = β (r + q * M) := by
  obtain ⟨hl, hr⟩ := move_pair hM r q
  simp only [exchange, Function.comp_apply, hl, hr, and_self]

variable {β : ℤ → ℝ} (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
include turn

omit hM in
theorem exchange_turn (r k : ℤ) :
    exchange M r β (k + M) = exchange M r β k + 2 * π := by
  simp only [exchange, Function.comp_apply, move_add_period, turn]

theorem exchange_seam :
    let r := (M : ℤ) - 1
    exchange M r β r = β 0 + 2 * π ∧ exchange M r β 0 = β r - 2 * π := by
  intro r
  have h : exchange M r β r = β (r + 1) ∧ exchange M r β (r + 1) = β r := by
    simpa using exchange_pair hM r β 0
  rw [show r + 1 = 0 + (M : ℤ) by omega, turn, exchange_turn turn] at h
  exact ⟨h.1, eq_sub_iff_add_eq.mpr h.2⟩

end DelaunayDirect.DelaunayCompletion.PeriodicSwap
