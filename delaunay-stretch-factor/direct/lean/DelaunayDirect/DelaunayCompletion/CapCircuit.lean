module

public import DelaunayDirect.DelaunayCompletion.BoundaryCuts

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open CapFamily CapIndex

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M m s i : ℕ}
  {V : ℤ → ι} {r : ℤ} {f : ℕ → ι}

namespace CyclicBoundary

def capVertex (M m : ℕ) (V : ℤ → ι) (r : ℤ) (f : ℕ → ι) (k : ℤ) : ι :=
  let s := slotResidue (2 * m + (M - 1)) k
  if s < 2 * m then f s else offset V r (s - 2 * m + 1)

theorem capVertex_periodic (M m : ℕ) (V : ℤ → ι) (r : ℤ) (f : ℕ → ι) :
    Function.Periodic (capVertex M m V r f) (↑(2 * m + (M - 1)) : ℤ) := by
  intro k
  unfold capVertex slotResidue
  rw [Int.add_emod_right]

theorem capVertex_cap (hM : 3 ≤ M) (hy : f (2 * m) = V (r + 1)) (hs : s ≤ 2 * m) :
    capVertex M m V r f s = f s := by
  unfold capVertex
  rw [slotResidue_natCast (by omega : s < 2 * m + (M - 1))]
  rcases hs.eq_or_lt with rfl | h
  · simp [offset, hy]
  · exact ite_eq_left h

theorem capVertex_forward (hM : 3 ≤ M) (hy : f (2 * m) = V (r + 1)) (hs : s < 2 * m) :
    let W := capVertex M m V r f
    (W s, W (s + 1)) = (f s, f (s + 1)) := by
  dsimp only
  rw [← Int.natCast_succ, capVertex_cap hM hy hs.le, capVertex_cap hM hy hs]

variable (c : CyclicBoundary F M V)
include c

theorem capVertex_of_translate (m : ℕ) (r q : ℤ) (f : ℕ → ι) :
    capVertex M m V (r + q * M) f = capVertex M m V r f := by
  funext k
  simp only [capVertex, c.offset_add_mul r q]

theorem capVertex_old (hm : 0 < m) (hx : f 0 = V r) (hi : 0 < i) (hiM : i ≤ M) :
    capVertex M m V r f (2 * (m : ℤ) + i - 1) = offset V r i := by
  rw [show 2 * (m : ℤ) + i - 1 = ↑(2 * m + (i - 1) : ℕ) by omega]
  rcases hiM.eq_or_lt with he | h
  · subst i
    have hp := capVertex_periodic M m V r f 0
    rw [zero_add] at hp
    rw [hp, c.offset_period]
    simp [capVertex, slotResidue, hm, hx, offset]
  · unfold capVertex
    rw [slotResidue_natCast (by omega : 2 * m + (i - 1) < 2 * m + (M - 1))]
    dsimp only
    rw [ite_eq_right (by omega : ¬ 2 * m + (i - 1) < 2 * m),
      show 2 * m + (i - 1) - 2 * m + 1 = i by omega]

theorem capVertex_old_step (hm : 0 < m) (hx : f 0 = V r) (hi : 0 < i) (hiM : i < M) :
    let W := capVertex M m V r f
    let k := 2 * (m : ℤ) + i - 1
    (W k, W (k + 1)) = (offset V r i, offset V r (i + 1)) := by
  dsimp only
  rw [show 2 * (m : ℤ) + i - 1 + 1 = 2 * (m : ℤ) + ↑(i + 1 : ℕ) - 1 by omega,
    c.capVertex_old hm hx hi hiM.le, c.capVertex_old hm hx (Nat.succ_pos i) hiM]

theorem capVertex_single (hM : 3 ≤ M) (hx : f 0 = V r) (hy : f 2 = V (r + 1)) :
    let W := capVertex M 1 V r f
    W 0 = V r ∧ W 1 = f 1 ∧ W 2 = V (r + 1) ∧
      ∀ j : ℕ, 0 < j → j ≤ M → W (j + 1) = offset V r j := by
  refine ⟨(capVertex_cap (m := 1) hM hy (Nat.zero_le _)).trans hx,
    capVertex_cap (m := 1) hM hy (s := 1) (by decide),
    (capVertex_cap (m := 1) hM hy le_rfl).trans hy, ?_⟩
  intro j hj hjM
  rw [show (j : ℤ) + 1 = 2 * (↑(1 : ℕ) : ℤ) + j - 1 by omega]
  exact c.capVertex_old Nat.one_pos hx hj hjM

omit c in
private theorem capSlot_cases {k : ℤ} (hk : k ∈ Finset.Ico (0 : ℤ) ↑(2 * m + (M - 1))) :
    (∃ s : ℕ, s < 2 * m ∧ k = s) ∨
    (∃ i : ℕ, 0 < i ∧ i < M ∧ k = 2 * (m : ℤ) + i - 1) := by
  obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
  by_cases h : k < 2 * (m : ℤ)
  · exact Or.inl ⟨k.toNat, by omega, by omega⟩
  · exact Or.inr ⟨(k - 2 * m + 1).toNat, by omega, by omega, by omega⟩

theorem offset_after_base_iff (r : ℤ) {x y : ι} :
    Exposed F x y ∧ (x, y) ≠ (V r, V (r + 1)) ↔
      ∃ i : ℕ, 0 < i ∧ i < M ∧ (offset V r i, offset V r (i + 1)) = (x, y) := by
  have b := c.offset_steps r
  have h₀ : (offset V r 0, offset V r (0 + 1)) = (V r, V (r + 1)) := by simp [offset]
  constructor
  · rintro ⟨he, hne⟩
    obtain ⟨i, hi, heq⟩ := b.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from he)
    refine ⟨i, Nat.pos_of_ne_zero ?_, hi, heq⟩
    rintro rfl
    exact hne (heq.symm.trans h₀)
  · rintro ⟨i, hi, hiM, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨b.mapsTo hiM, fun h => hi.ne (b.injOn c.pos hiM (h₀.trans h.symm))⟩

variable [DecidableEq ι] (hM : 3 ≤ M) (hm : 0 < m)
  (hx : f 0 = V r) (hy : f (2 * m) = V (r + 1))
  (hf : Set.InjOn f (Set.Icc 0 (2 * m))) (hn : ∀ j ∈ fresh m, f j ∉ vertices F)
include hM hm hx hy hf hn

theorem capVertex_step_image :
    let W := capVertex M m V r f
    (fun k : ℤ => (W k, W (k + 1))) '' (Finset.Ico (0 : ℤ) ↑(2 * m + (M - 1)) : Set ℤ) =
      {p | Exposed (F ∪ relabel (faces m) f) p.1 p.2} := by
  have e : Exposed F (f 0) (f (2 * m)) := by rw [hx, hy]; exact c.exposed r
  dsimp only
  ext ⟨x, y⟩
  change _ ↔ Exposed (F ∪ relabel (faces m) f) x y
  rw [exposed_union_faces_iff hm hf hn e, hx, hy, c.offset_after_base_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    rcases capSlot_cases hk with ⟨s, hs, rfl⟩ | ⟨i, hi, hiM, rfl⟩
    · exact Or.inr ⟨s, hs, Prod.mk.inj (he.symm.trans (capVertex_forward hM hy hs))⟩
    · exact Or.inl ⟨i, hi, hiM, (c.capVertex_old_step hm hx hi hiM).symm.trans he⟩
  · rintro (⟨i, hi, hiM, he⟩ | ⟨s, hs, rfl, rfl⟩)
    · exact ⟨2 * (m : ℤ) + i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        (c.capVertex_old_step hm hx hi hiM).trans he⟩
    · exact ⟨s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, capVertex_forward hM hy hs⟩

variable (simple : Set.InjOn V (Finset.Ico (0 : ℤ) M))
include simple

theorem capVertex_injOn :
    Set.InjOn (capVertex M m V r f) (Finset.Ico (0 : ℤ) ↑(2 * m + (M - 1))) := by
  have old := c.offset_injOn simple r (l := 0) (u := M - 1) (by omega)
  have mem {j : ℕ} (hj : j < M) : j ∈ Set.Icc 0 (M - 1) := ⟨Nat.zero_le _, by omega⟩
  have separate {s j : ℕ} (hs : s < 2 * m) (hj : 0 < j) (hjM : j < M) :
      f s ≠ offset V r j := by
    intro he
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · apply hj.ne
      apply old (mem c.pos) (mem hjM)
      simpa [offset] using hx.symm.trans he
    · apply hn s (Finset.mem_Ioo.mpr ⟨hpos, hs⟩)
      rw [he]
      exact (c.exposed _).ends.1
  intro k hk l hl he
  rcases capSlot_cases hk with ⟨s, hs, rfl⟩ | ⟨i, hi, hiM, rfl⟩ <;>
    rcases capSlot_cases hl with ⟨t, ht, rfl⟩ | ⟨j, hj, hjM, rfl⟩
  · rw [capVertex_cap hM hy hs.le, capVertex_cap hM hy ht.le] at he
    exact congrArg Nat.cast (hf ⟨Nat.zero_le _, hs.le⟩ ⟨Nat.zero_le _, ht.le⟩ he)
  · rw [capVertex_cap hM hy hs.le, c.capVertex_old hm hx hj hjM.le] at he
    exact (separate hs hj hjM he).elim
  · rw [c.capVertex_old hm hx hi hiM.le, capVertex_cap hM hy ht.le] at he
    exact (separate ht hi hiM he.symm).elim
  · rw [c.capVertex_old hm hx hi hiM.le, c.capVertex_old hm hx hj hjM.le] at he
    rw [old (mem hiM) (mem hjM) he]

theorem cap_circuit :
    let W := capVertex M m V r f
    let N := 2 * m + (M - 1)
    CyclicBoundary (F ∪ relabel (faces m) f) N W ∧ Set.InjOn W (Finset.Ico (0 : ℤ) N) := by
  have hs := c.capVertex_injOn hM hm hx hy hf hn simple
  refine ⟨⟨by omega, capVertex_periodic M m V r f, ?_⟩, hs⟩
  rw [← c.capVertex_step_image hM hm hx hy hf hn]
  exact Set.InjOn.bijOn_image hs.left_prodMk

end CyclicBoundary

variable [DecidableEq ι]

structure DiskCircuit (F : Finset (ι × ι × ι)) (M : ℕ) (V : ℤ → ι) : Prop where
  boundary : CyclicBoundary F M V
  simple : Set.InjOn V (Finset.Ico (0 : ℤ) M)
  three_le : 3 ≤ M
  disk : IsDiskWithBoundary (realization F) (sideRealization (Exposed F))

theorem DiskCircuit.attach_cap (d : DiskCircuit F M V) (e : Exposed F (f 0) (f (2 * m)))
    (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) (hn : ∀ j ∈ fresh m, f j ∉ vertices F) :
    ∃ r ∈ Finset.Ico (0 : ℤ) M, (V r, V (r + 1)) = (f 0, f (2 * m)) ∧
      DiskCircuit (F ∪ relabel (faces m) f) (2 * m + (M - 1))
        (CyclicBoundary.capVertex M m V r f) := by
  obtain ⟨r, hr, he⟩ := d.boundary.sides.surjOn
    (show (f 0, f (2 * m)) ∈ {p | Exposed F p.1 p.2} from e)
  obtain ⟨hx, hy⟩ := Prod.mk.inj he.symm
  obtain ⟨c, hs⟩ := d.boundary.cap_circuit d.three_le hm hx hy hf hn d.simple
  exact ⟨r, hr, he, c, hs, by have := d.three_le; omega,
    d.boundary.attach_cap d.simple d.three_le d.disk e hm hf hn⟩

end DelaunayDirect.DelaunayCompletion.IndexedFaces
