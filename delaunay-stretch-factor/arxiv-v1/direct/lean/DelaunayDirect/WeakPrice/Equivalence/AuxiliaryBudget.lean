module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryLists
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat

@[expose] public section

namespace DelaunayDirect.SaturatedPrice.BoundaryLists

variable {m n M b : ℕ}

def cellCharge (M l u : ℕ) : ℕ := 4 * M + max M l + max M u

theorem six_mul_le_cellCharge (M l u : ℕ) : 6 * M ≤ cellCharge M l u := by
  unfold cellCharge
  omega

theorem cellCharge_bounds (M l u : ℕ) :
    4 * M + (l + u) ≤ cellCharge M l u ∧ cellCharge M l u ≤ 6 * M + (l + u) := by
  unfold cellCharge
  omega

theorem cellCharge_mono {l u l' u' : ℕ} (M : ℕ) (hl : l ≤ l') (hu : u ≤ u') :
    cellCharge M l u ≤ cellCharge M l' u' :=
  add_le_add (add_le_add le_rfl (max_le_max le_rfl hl)) (max_le_max le_rfl hu)

theorem cellCharge_merge (M l u l' u' : ℕ) :
    cellCharge M (l + l') (u + u') + 4 * M ≤ cellCharge M l u + cellCharge M l' u' := by
  unfold cellCharge
  omega

variable (B : BoundaryLists n)

def chargeAt (M : ℕ) (i : Fin (n + 1)) : ℕ := cellCharge M (B.lowerSteps i) (B.upperSteps i)

def charge (M : ℕ) : ℕ := ∑ i, B.chargeAt M i

private theorem sum_cellCharge_bounds {ι : Type*} (s : Finset ι) (M : ℕ) (l u : ι → ℕ) :
    4 * M * s.card + (∑ i ∈ s, (l i + u i)) ≤ ∑ i ∈ s, cellCharge M (l i) (u i) ∧
    (∑ i ∈ s, cellCharge M (l i) (u i)) ≤ 6 * M * s.card + ∑ i ∈ s, (l i + u i) := by
  constructor
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card]
      using Finset.sum_le_sum (s := s) fun i _ => (cellCharge_bounds M (l i) (u i)).1
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card]
      using Finset.sum_le_sum (s := s) fun i _ => (cellCharge_bounds M (l i) (u i)).2

theorem six_mul_card_le_sum_chargeAt (M : ℕ) (s : Finset (Fin (n + 1))) :
    6 * M * s.card ≤ ∑ i ∈ s, B.chargeAt M i := by
  simpa only [chargeAt, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card] using
    Finset.sum_le_sum (s := s) fun i _ => six_mul_le_cellCharge M (B.lowerSteps i) (B.upperSteps i)

theorem charge_bounds (M : ℕ) :
    4 * M * (n + 1) + B.L + B.U ≤ B.charge M ∧ B.charge M ≤ 6 * M * (n + 1) + B.L + B.U := by
  simpa only [charge, chargeAt, L, U, Finset.card_univ, Fintype.card_fin,
    Finset.sum_add_distrib, ← add_assoc] using
    sum_cellCharge_bounds .univ M B.lowerSteps B.upperSteps

theorem cells_le_steps : n + 1 ≤ B.L + B.U := by
  have h (i : Fin (n + 1)) : 1 ≤ B.lowerSteps i + B.upperSteps i := by
    have := B.advance i
    omega
  simpa [Finset.sum_add_distrib, L, U] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem steps_le_charge (M : ℕ) : B.L + B.U ≤ B.charge M := by
  have := (B.charge_bounds M).1
  omega

theorem charge_pos (M : ℕ) : 0 < B.charge M :=
  (Nat.succ_pos n).trans_le (B.cells_le_steps.trans (B.steps_le_charge M))

theorem charge_le_budget (M : ℕ) {N : ℕ} (hc : n + 1 ≤ N) (hs : B.L + B.U ≤ N) :
    B.charge M ≤ (6 * M + 1) * N := by
  rw [Nat.add_mul, one_mul]
  refine (B.charge_bounds M).2.trans ?_
  rw [add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) hs

theorem charge_eq_of_reserved (C : BoundaryLists n)
    (hl : ∀ i, B.lowerSteps i ≤ C.lowerSteps i ∧ C.lowerSteps i ≤ max M (B.lowerSteps i))
    (hu : ∀ i, B.upperSteps i ≤ C.upperSteps i ∧ C.upperSteps i ≤ max M (B.upperSteps i)) :
    C.charge M = B.charge M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hl i
  have := hu i
  unfold chargeAt cellCharge
  omega

theorem charge_add_le_of_merge (A : BoundaryLists (n + 1)) (C : BoundaryLists n)
    (M : ℕ) (i : Fin (n + 1))
    (hl : C.lowerSteps i = A.lowerSteps i.castSucc + A.lowerSteps i.succ)
    (hu : C.upperSteps i = A.upperSteps i.castSucc + A.upperSteps i.succ)
    (hrest : ∀ j ≠ i, C.chargeAt M j ≤ A.chargeAt M (i.succ.succAbove j)) :
    C.charge M + 4 * M ≤ A.charge M := by
  have hpair : C.chargeAt M i + 4 * M ≤ A.chargeAt M i.castSucc + A.chargeAt M i.succ := by
    unfold chargeAt
    rw [hl, hu]
    exact cellCharge_merge _ _ _ _ _
  have hother := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    hrest _ (Fin.succAbove_ne i j)
  rw [charge, charge, Fin.sum_univ_succAbove (C.chargeAt M) i,
    Fin.sum_univ_succAbove (A.chargeAt M) i.succ,
    Fin.sum_univ_succAbove (fun j => A.chargeAt M (i.succ.succAbove j)) i,
    Fin.succAbove_succ_self]
  omega

theorem sum_chargeAt_add_le_charge (M : ℕ) (e : Fin (m + 1) ↪ Fin (n + 1)) :
    (∑ i, B.chargeAt M (e i)) + 6 * M * (n - m) ≤ B.charge M := by
  let s := Finset.univ.map e
  have hc : sᶜ.card = n - m := by simp [s, Finset.card_compl]
  have h := B.six_mul_card_le_sum_chargeAt M sᶜ
  rw [hc] at h
  exact (add_le_add (Finset.sum_map .univ e (B.chargeAt M)).symm.le h).trans_eq
    (Finset.sum_add_sum_compl s (B.chargeAt M))

theorem charge_add_le_of_contraction (C : BoundaryLists m) (M : ℕ)
    (e : Fin (m + 1) ↪ Fin (n + 1))
    (hl : ∀ i, C.lowerSteps i ≤ B.lowerSteps (e i))
    (hu : ∀ i, C.upperSteps i ≤ B.upperSteps (e i)) :
    C.charge M + 6 * M * (n - m) ≤ B.charge M :=
  (add_le_add (Finset.sum_le_sum fun i _ => cellCharge_mono M (hl i) (hu i)) le_rfl).trans
    (B.sum_chargeAt_add_le_charge M e)

private theorem repartition {ι : Type*} {s : Finset ι} (hs : s.card ≤ 2) (M : ℕ)
    (l u l' u' : ι → ℕ)
    (h : (∑ i ∈ s, (l' i + u' i)) ≤ (∑ i ∈ s, (l i + u i)) + 2) :
    (∑ i ∈ s, cellCharge M (l' i) (u' i)) ≤
      (∑ i ∈ s, cellCharge M (l i) (u i)) + 4 * M + 2 := by
  have h₁ := (sum_cellCharge_bounds s M l u).1
  have h₂ := (sum_cellCharge_bounds s M l' u').2
  have h₃ := Nat.mul_le_mul_left M hs
  rw [Nat.mul_assoc] at h₁ h₂
  omega

theorem charge_lt_of_proper_block (C : BoundaryLists m) (hM : 3 ≤ M) (hm : m < n)
    (e : Fin (m + 1) ↪ Fin (n + 1)) (ends : Finset (Fin (m + 1))) (he : ends.card ≤ 2)
    (hsteps : (∑ i ∈ ends, (C.lowerSteps i + C.upperSteps i)) ≤
      (∑ i ∈ ends, (B.lowerSteps (e i) + B.upperSteps (e i))) + 2)
    (hrest : ∀ i ∉ ends, C.chargeAt M i ≤ B.chargeAt M (e i)) :
    C.charge M < B.charge M := by
  have hend : (∑ i ∈ ends, C.chargeAt M i) ≤
      (∑ i ∈ ends, B.chargeAt M (e i)) + 4 * M + 2 :=
    repartition he M (B.lowerSteps ∘ e) (B.upperSteps ∘ e) C.lowerSteps C.upperSteps hsteps
  have hmid := Finset.sum_le_sum (s := endsᶜ) fun i hi => hrest i (Finset.mem_compl.mp hi)
  have hsave := B.sum_chargeAt_add_le_charge M e
  have hgap : 6 * M ≤ 6 * M * (n - m) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hm)
  rw [← Finset.sum_add_sum_compl ends] at hsave
  rw [charge, ← Finset.sum_add_sum_compl ends]
  omega

theorem finite_charge_le (n M b : ℕ) :
    {C : BoundaryLists n | C.charge M ≤ b}.Finite := by
  have hf : {r : Fin (n + 1) → ℕ | ∀ i, r i ∈ Set.Iic b}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Iic_nat b
  refine (hf.prod hf).of_injOn (f := fun C => (C.lowerSteps, C.upperSteps)) ?_ ?_
  · intro C hC
    have h := (C.steps_le_charge M).trans hC
    have hl : C.L ≤ b := (Nat.le_add_right _ _).trans h
    have hu : C.U ≤ b := (Nat.le_add_left _ _).trans h
    exact ⟨fun i => (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hl,
      fun i => (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hu⟩
  · rintro ⟨l, u, _, _, _⟩ _ ⟨l', u', _, _, _⟩ _ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

theorem finite_types (M b : ℕ) :
    {p : Σ n, BoundaryLists n | p.2.charge M ≤ b}.Finite := by
  refine ((Set.finite_Iio_nat b).sigma (t := fun n => {C : BoundaryLists n | C.charge M ≤ b})
    (fun n _ => finite_charge_le n M b)).subset ?_
  rintro ⟨n, C⟩ hC
  exact ⟨C.cells_le_steps.trans ((C.steps_le_charge M).trans hC), hC⟩

theorem exists_fixed_type_subseq (F : ℕ → Σ n, BoundaryLists n)
    (hF : ∀ j, (F j).2.charge M ≤ b) :
    ∃ (n : ℕ) (C : BoundaryLists n) (φ : ℕ ↪o ℕ),
      C.charge M ≤ b ∧ ∀ j, F (φ j) = ⟨n, C⟩ := by
  classical
  let T := {p : Σ n, BoundaryLists n | p.2.charge M ≤ b}
  have : Finite T := (finite_types M b).to_subtype
  let f : ℕ → T := fun j => ⟨F j, hF j⟩
  obtain ⟨p, hi⟩ := Finite.exists_infinite_fiber f
  refine ⟨p.val.1, p.val.2, Nat.orderEmbeddingOfSet (f ⁻¹' {p}), p.property, fun j => ?_⟩
  exact congrArg Subtype.val (show f _ = p from (Nat.Subtype.ofNat (f ⁻¹' {p}) j).property)

end DelaunayDirect.SaturatedPrice.BoundaryLists
