import DelaunayChains.IntegerCoordinates.SkipEnds

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv
open scoped Classical

variable {A : Type*} [Finite A] [DecidableEq A] {σ : Perm A} {a b x y : A}

theorem sameCycle_mul_swap_of_not_sameCycle (h : ¬σ.SameCycle a b) :
    (σ * swap a b).SameCycle a b := by
  let τ := σ * swap a b
  have hstart : τ.SameCycle b (σ a) := by
    simpa only [τ, Perm.mul_apply, swap_apply_right] using (Perm.SameCycle.refl τ b).apply_right
  have hc : σ.SameCycle a a ∧ τ.SameCycle b a := by
    refine sameCycle_induction (P := fun z => σ.SameCycle a z ∧ τ.SameCycle b z)
      (Perm.SameCycle.refl σ a).apply_left ⟨(Perm.SameCycle.refl σ a).apply_right, hstart⟩ ?_
    rintro z ⟨hz, hz'⟩
    refine ⟨hz.apply_right, ?_⟩
    by_cases ha : z = a
    · rwa [ha]
    have hb : z ≠ b := fun he => h (he ▸ hz)
    simpa only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb] using hz'.apply_right
  exact hc.2.symm

theorem not_sameCycle_mul_swap (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬(σ * swap a b).SameCycle a b := by
  let H := h.exists_nat_pow_eq
  let n := Nat.find H
  have hn : (σ ^ n) a = b := Nat.find_spec H
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun he => hab (by simpa [he] using hn)
  let arc (z : A) := ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ (σ ^ i) a = z
  have hna : ¬arc a := by
    rintro ⟨i, hi, hin, hi'⟩
    apply Nat.find_min H (show n - i < n by omega)
    calc
      (σ ^ (n - i)) a = (σ ^ (n - i)) ((σ ^ i) a) := by rw [hi']
      _ = b := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hin, hn]
  intro ht
  refine hna (sameCycle_induction (P := arc) ht.symm ⟨n, hnpos, le_rfl, hn⟩ ?_)
  intro z hz
  have ha : z ≠ a := fun he => hna (he ▸ hz)
  by_cases hb : z = b
  · exact ⟨1, Nat.one_pos, hnpos, by rw [pow_one, hb, Perm.mul_apply, swap_apply_right]⟩
  obtain ⟨i, hi, hin, he⟩ := hz
  have hne : i ≠ n := fun h' => hb (he.symm.trans (h'.symm ▸ hn))
  refine ⟨i + 1, by omega, by omega, ?_⟩
  rw [pow_succ', Perm.mul_apply, he, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]

private theorem sameCycle_of_swap_away (ha : ¬σ.SameCycle x a) (hb : ¬σ.SameCycle x b)
    (h : (σ * swap a b).SameCycle x y) : σ.SameCycle x y := by
  have he : σ.SameCycle x a = σ.SameCycle x b := by simp [ha, hb]
  have hxy := eq_of_sameCycle (g := σ.SameCycle x) (σ := σ * swap a b) (fun z => by
    rw [Perm.mul_apply, Perm.sameCycle_apply_right, apply_swap_eq_self he]) h
  rw [← hxy]

theorem sameCycle_mul_swap_iff (h : ¬σ.SameCycle a b) (x y : A) :
    (σ * swap a b).SameCycle x y ↔ σ.SameCycle x y ∨
      (σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b) := by
  constructor
  · intro hc
    by_cases hxy : σ.SameCycle x y
    · exact .inl hxy
    right
    constructor
    · by_contra! hn
      exact hxy (sameCycle_of_swap_away hn.1 hn.2 hc)
    by_contra! hn
    exact hxy (sameCycle_of_swap_away hn.1 hn.2 hc.symm).symm
  let τ := σ * swap a b
  have ht : τ.SameCycle a b := sameCycle_mul_swap_of_not_sameCycle h
  have lift {u v : A} (huv : σ.SameCycle u v) : τ.SameCycle u v := by
    refine sameCycle_map (τ := τ) id (fun z => ?_) huv
    have hz : τ.SameCycle z (swap a b z) := by
      by_cases ha : z = a
      · rwa [ha, swap_apply_left]
      by_cases hb : z = b
      · rw [hb, swap_apply_right]
        exact ht.symm
      rw [swap_apply_of_ne_of_ne ha hb]
    simpa only [id, τ, Perm.mul_apply, swap_apply_self] using hz.apply_right
  have toA {z : A} (hz : σ.SameCycle z a ∨ σ.SameCycle z b) : τ.SameCycle z a :=
    hz.elim lift fun hzb => (lift hzb).trans ht.symm
  rintro (hxy | ⟨hx, hy⟩)
  · exact lift hxy
  exact (toA hx).trans (toA hy).symm

theorem cycleCount_mul_swap_of_not_sameCycle (h : ¬σ.SameCycle a b) :
    cycleCount (σ * swap a b) + 1 = cycleCount σ := by
  let q := Quotient.mk (Perm.SameCycle.setoid (σ * swap a b))
  let g (z : A) := if σ.SameCycle z b then none else some (q z)
  have hg : Function.Surjective g := by
    rintro (_ | c)
    · exact ⟨b, ite_eq_left Perm.SameCycle.rfl⟩
    refine Quotient.inductionOn c fun z => ?_
    by_cases hz : σ.SameCycle z b
    · refine ⟨a, ?_⟩
      rw [show g a = some (q a) from ite_eq_right h, Option.some.injEq]
      exact Quotient.sound ((sameCycle_mul_swap_iff h a z).mpr (.inr ⟨.inl .rfl, .inr hz⟩))
    exact ⟨z, ite_eq_right hz⟩
  have he (x y : A) : σ.SameCycle x y ↔ g x = g y := by
    constructor
    · intro hxy
      have hb : σ.SameCycle x b ↔ σ.SameCycle y b := ⟨hxy.symm.trans, hxy.trans⟩
      have hq : q x = q y := Quotient.sound ((sameCycle_mul_swap_iff h x y).mpr (.inl hxy))
      simp only [g, hb, hq]
    intro hxy
    unfold g at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    have hc : (σ * swap a b).SameCycle x y := Quotient.exact (Option.some.inj hxy)
    rcases (sameCycle_mul_swap_iff h x y).mp hc with h' | ⟨hxa, hya⟩
    · exact h'
    exact (hxa.resolve_right hx).trans (hya.resolve_right hy).symm
  rw [cycleCount, cycleCount, Nat.card_congr (cycleEquivOfSurjective σ g hg he),
    Finite.card_option]

theorem cycleCount_mul_swap_of_sameCycle (hab : a ≠ b) (h : σ.SameCycle a b) :
    cycleCount (σ * swap a b) = cycleCount σ + 1 := by
  have hc := cycleCount_mul_swap_of_not_sameCycle (not_sameCycle_mul_swap hab h)
  rwa [mul_swap_mul_self, eq_comm] at hc

theorem cycleCount_le_mul_swap_add_one (σ : Perm A) (hab : a ≠ b) :
    cycleCount σ ≤ cycleCount (σ * swap a b) + 1 := by
  by_cases h : σ.SameCycle a b
  · rw [cycleCount_mul_swap_of_sameCycle hab h]
    omega
  exact (cycleCount_mul_swap_of_not_sameCycle h).symm.le

end DelaunayChains.IntegerCoordinates
