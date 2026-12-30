import DelaunayChains.IntegerCoordinates.FaceCycles

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv

variable {A B : Type*} {σ : Perm A} {a b x y : A}

theorem sameCycle_induction [Finite A] {P : A → Prop} (h : σ.SameCycle x y)
    (hx : P x) (step : ∀ z, P z → P (σ z)) : P y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact step _ ih

theorem sameCycle_map [Finite A] {τ : Perm B} (g : A → B)
    (step : ∀ z, τ.SameCycle (g z) (g (σ z))) (h : σ.SameCycle x y) :
    τ.SameCycle (g x) (g y) :=
  sameCycle_induction (P := fun z => τ.SameCycle (g x) (g z)) h .rfl
    fun z hz => hz.trans (step z)

private theorem cycleCount_of_survivors {p : A → Prop} {τ : Perm (Subtype p)}
    (hc : ∀ u v, τ.SameCycle u v ↔ σ.SameCycle u v)
    (hs : ∀ z, ∃ w : Subtype p, σ.SameCycle z w) : cycleCount τ = cycleCount σ := by
  let g (u : Subtype p) := Quotient.mk (Perm.SameCycle.setoid σ) u.val
  refine Nat.card_congr (cycleEquivOfSurjective τ g ?_ fun u v =>
    (hc u v).trans (Quotient.eq (r := Perm.SameCycle.setoid σ)).symm)
  intro q
  refine Quotient.inductionOn q fun z => ?_
  obtain ⟨w, hw⟩ := hs z
  exact ⟨w, Quotient.sound hw.symm⟩

private theorem ne_fixed_iff (ha : σ a = a) (x : A) : σ x ≠ a ↔ x ≠ a := by
  simpa only [ha] using σ.injective.ne_iff (x := x) (y := a)

abbrev RemainingEnds (a b : A) := {x : A // x ≠ a ∧ x ≠ b}

theorem card_remainingEnds_add [Finite A] (hab : a ≠ b) :
    Nat.card (RemainingEnds a b) + 2 = Nat.card A := by
  classical
  let := Fintype.ofFinite A
  have h := Fintype.card_congr (sumCompl fun x => x = a ∨ x = b)
  rw [Fintype.card_sum, Fintype.card_subtype_eq_or_eq_of_ne hab, add_comm] at h
  simpa only [RemainingEnds, not_or, Nat.card_eq_fintype_card] using h

def restrictFixedEnds (ha : σ a = a) (hb : σ b = b) : Perm (RemainingEnds a b) :=
  σ.subtypePerm fun z => and_congr (ne_fixed_iff ha z) (ne_fixed_iff hb z)

@[simp] theorem restrictFixedEnds_apply (ha : σ a = a) (hb : σ b = b) (z : RemainingEnds a b) :
    (restrictFixedEnds ha hb z).val = σ z := rfl

variable [DecidableEq A]

private def isolateEnd (σ : Perm A) (a : A) : Perm A := swap a (σ a) * σ

private theorem isolateEnd_self (σ : Perm A) (a : A) : isolateEnd σ a a = a := by
  rw [isolateEnd, Perm.mul_apply, swap_apply_right]

private theorem isolateEnd_apply (σ : Perm A) (hx : x ≠ a) :
    isolateEnd σ a x = if σ x = a then σ a else σ x := by
  rw [isolateEnd, Perm.mul_apply, swap_apply_def, ite_eq_right (σ.injective.ne hx)]

private theorem isolateEnd_fixed (ha : σ a = a) (b : A) : isolateEnd σ b a = a := by
  by_cases h : a = b
  · subst b
    exact isolateEnd_self _ _
  rw [isolateEnd_apply σ h, ha, ite_eq_right h]

def skipEnd (σ : Perm A) (a : A) : Perm {x // x ≠ a} :=
  (isolateEnd σ a).subtypePerm (ne_fixed_iff (isolateEnd_self σ a))

theorem skipEnd_apply (σ : Perm A) (a : A) (x : {x // x ≠ a}) :
    (skipEnd σ a x).val = if σ x = a then σ a else σ x :=
  isolateEnd_apply σ x.property

private theorem sameCycle_isolateEnd_iff [Finite A] (σ : Perm A) (hx : x ≠ a) (hy : y ≠ a) :
    (isolateEnd σ a).SameCycle x y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    refine sameCycle_map (τ := σ) id (fun z => ?_) h
    change σ.SameCycle z (isolateEnd σ a z)
    by_cases hz : z = a
    · rw [hz, isolateEnd_self]
    rw [isolateEnd_apply σ hz]
    split
    · rename_i he
      rw [← he]
      exact (Perm.SameCycle.refl _ _).apply_right.apply_right
    exact (Perm.SameCycle.refl _ _).apply_right
  · intro h
    let g (z : A) := if z = a then σ a else z
    have step (z : A) : (isolateEnd σ a).SameCycle (g z) (g (σ z)) := by
      by_cases hz : z = a
      · subst z
        have he : g (σ a) = g a := by simp [g]
        rw [he]
      have he : g (σ z) = isolateEnd σ a z := (isolateEnd_apply σ hz).symm
      rw [he, show g z = z from ite_eq_right hz]
      exact (Perm.SameCycle.refl _ _).apply_right
    simpa only [g, ite_eq_right hx, ite_eq_right hy] using sameCycle_map g step h

theorem sameCycle_skipEnd_iff [Finite A] (σ : Perm A) (a : A) (x y : {x // x ≠ a}) :
    (skipEnd σ a).SameCycle x y ↔ σ.SameCycle x y :=
  Perm.sameCycle_subtypePerm.trans (sameCycle_isolateEnd_iff σ x.property y.property)

theorem cycleCount_skipEnd [Finite A] (ha : σ a ≠ a) :
    cycleCount (skipEnd σ a) = cycleCount σ := by
  refine cycleCount_of_survivors (sameCycle_skipEnd_iff σ a) fun z => ?_
  by_cases hz : z = a
  · subst z
    exact ⟨⟨σ a, ha⟩, (Perm.SameCycle.refl _ _).apply_right⟩
  exact ⟨⟨z, hz⟩, .rfl⟩

def skipEnds (σ : Perm A) (a b : A) : Perm (RemainingEnds a b) :=
  restrictFixedEnds (isolateEnd_fixed (isolateEnd_self σ a) b) (isolateEnd_self _ b)

theorem skipEnds_apply (σ : Perm A) (hab : a ≠ b) (x : RemainingEnds a b) :
    (skipEnds σ a b x).val =
      if σ x = a then (if σ a = b then σ b else σ a)
      else if σ x = b then (if σ b = a then σ a else σ b) else σ x := by
  change isolateEnd (isolateEnd σ a) b x.val = _
  rw [isolateEnd_apply _ x.property.2, isolateEnd_apply _ x.property.1,
    isolateEnd_apply _ hab.symm]
  by_cases h : σ x = a
  · have hba : σ b ≠ a := h ▸ σ.injective.ne x.property.2.symm
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right hba]
  rw [ite_eq_right h, ite_eq_right h]

theorem sameCycle_skipEnds_iff [Finite A] (σ : Perm A) (a b : A) (x y : RemainingEnds a b) :
    (skipEnds σ a b).SameCycle x y ↔ σ.SameCycle x y := by
  rw [skipEnds, restrictFixedEnds, Perm.sameCycle_subtypePerm,
    sameCycle_isolateEnd_iff _ x.property.2 y.property.2,
    sameCycle_isolateEnd_iff _ x.property.1 y.property.1]

theorem cycleCount_skipEnds [Finite A]
    (hs : ∀ x, ∃ y : RemainingEnds a b, σ.SameCycle x y) :
    cycleCount (skipEnds σ a b) = cycleCount σ :=
  cycleCount_of_survivors (sameCycle_skipEnds_iff σ a b) hs

omit [DecidableEq A] in
theorem exists_remainingEnd_iff [Finite A] :
    (∀ x, ∃ y : RemainingEnds a b, σ.SameCycle x y) ↔
      σ a ≠ a ∧ σ b ≠ b ∧ (σ a = b → σ b ≠ a) := by
  constructor
  · intro hs
    obtain ⟨u, hu⟩ := hs a
    obtain ⟨v, hv⟩ := hs b
    refine ⟨fun h => u.property.1 (hu.eq_of_left h).symm,
      fun h => v.property.2 (hv.eq_of_left h).symm, fun ha hb => ?_⟩
    have h : u.val = a ∨ u.val = b := by
      refine sameCycle_induction (P := fun z => z = a ∨ z = b) hu (.inl rfl) ?_
      rintro z (rfl | rfl)
      · exact .inr ha
      exact .inl hb
    exact h.elim u.property.1 u.property.2
  rintro ⟨ha, hb, hab⟩ z
  by_cases hza : z = a
  · subst z
    by_cases h : σ a = b
    · refine ⟨⟨σ b, hab h, hb⟩, Perm.SameCycle.apply_right ?_⟩
      rw [← h]
      exact (Perm.SameCycle.refl _ _).apply_right
    exact ⟨⟨σ a, ha, h⟩, (Perm.SameCycle.refl _ _).apply_right⟩
  by_cases hzb : z = b
  · subst z
    by_cases h : σ b = a
    · refine ⟨⟨σ a, ha, fun he => hab he h⟩, Perm.SameCycle.apply_right ?_⟩
      rw [← h]
      exact (Perm.SameCycle.refl _ _).apply_right
    exact ⟨⟨σ b, h, hb⟩, (Perm.SameCycle.refl _ _).apply_right⟩
  exact ⟨⟨z, hza, hzb⟩, .rfl⟩

theorem skipEnds_mul_restrictFixedEnds (σ : Perm A) {κ : Perm A} (ha : κ a = a) (hb : κ b = b) :
    skipEnds σ a b * restrictFixedEnds ha hb = skipEnds (σ * κ) a b := by
  have hm (τ : Perm A) (c : A) (hc : κ c = c) :
      isolateEnd (τ * κ) c = isolateEnd τ c * κ := by
    simp only [isolateEnd, Perm.mul_apply, hc, mul_assoc]
  apply Equiv.ext
  intro z
  apply Subtype.ext
  change isolateEnd (isolateEnd σ a) b (κ z) = isolateEnd (isolateEnd (σ * κ) a) b z
  rw [hm _ _ ha, hm _ _ hb, Perm.mul_apply]

end DelaunayChains.IntegerCoordinates
