module

public import DelaunayDirect.DelaunayCompletion.CapSteps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.CapFamily

open IndexedFaces

def start (m : ℤ → ℕ) (i : ℤ) : ℕ := 2 * ∑ j ∈ Finset.Ico (0 : ℤ) i, m j

def slot (m : ℤ → ℕ) (p : ℤ × ℕ) : ℕ := start m p.1 + p.2

variable {b r s t : ℕ} {m : ℤ → ℕ} {i j : ℤ} {p : ℤ × ℕ}

@[simp] theorem start_zero (m : ℤ → ℕ) : start m 0 = 0 := by simp [start]

theorem start_succ (m : ℤ → ℕ) (hi : 0 ≤ i) :
    start m (i + 1) = start m i + 2 * m i := by
  rw [start, ← Finset.insert_Ico_right_eq_Ico_add_one hi, Finset.sum_insert
    Finset.right_notMem_Ico, add_comm, Nat.mul_add, start]

theorem start_mono (m : ℤ → ℕ) : Monotone (start m) :=
  fun _ _ h => Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h))

theorem slot_lt_start_iff (hi : 0 ≤ i) (hs : s < 2 * m i) :
    slot m (i, s) < start m j ↔ i < j := by
  constructor
  · intro h
    by_contra! hji
    exact h.not_ge ((start_mono m hji).trans (Nat.le_add_right _ _))
  · intro hij
    apply lt_of_lt_of_le _ (start_mono m (show i + 1 ≤ j by omega))
    rw [start_succ m hi]
    exact Nat.add_lt_add_left hs _

theorem slot_lt_slot_iff (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : s < 2 * m i) (ht : t < 2 * m j) :
    slot m (i, s) < slot m (j, t) ↔ i < j ∨ i = j ∧ s < t := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact iff_of_true (((slot_lt_start_iff hi hs).mpr hij).trans_le (Nat.le_add_right _ _))
      (.inl hij)
  · simp [slot]
  · have h := ((slot_lt_start_iff hj ht).mpr hji).trans_le (Nat.le_add_right _ s)
    exact iff_of_false h.not_gt (by omega)

theorem slot_lt_period (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    slot m p < start m b := by
  obtain ⟨i, s⟩ := p
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  obtain ⟨h₀, hb⟩ := Finset.mem_Ico.mp hi
  exact (slot_lt_start_iff h₀ hs).mpr hb

def occurrence (b : ℕ) (m : ℤ → ℕ) (r : ℕ) : ℤ × ℕ :=
  let i : ℤ := ((Finset.Ico (0 : ℤ) b).filter fun j => start m (j + 1) ≤ r).card
  (i, r - start m i)

theorem occurrence_slot (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    occurrence b m (slot m p) = p := by
  obtain ⟨i, s⟩ := p
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  obtain ⟨h₀, hb⟩ := Finset.mem_Ico.mp hi
  have hblocks : ((Finset.Ico (0 : ℤ) b).filter fun j => start m (j + 1) ≤ slot m (i, s)) =
      Finset.Ico 0 i := by
    ext j
    rw [Finset.mem_filter, ← not_lt, slot_lt_start_iff h₀ hs, Finset.mem_Ico, Finset.mem_Ico]
    omega
  rw [occurrence, hblocks, Int.card_Ico_of_le _ _ h₀, sub_zero]
  simp [slot]

theorem slot_bijOn (b : ℕ) (m : ℤ → ℕ) :
    Set.BijOn (slot m) (stepIndices (Finset.Ico (0 : ℤ) b) m) (Finset.range (start m b)) := by
  have hm : Set.MapsTo (slot m) (stepIndices (Finset.Ico (0 : ℤ) b) m)
      (Finset.range (start m b)) := fun _ hp => Finset.mem_range.mpr (slot_lt_period hp)
  have hl : Set.LeftInvOn (occurrence b m) (slot m) (stepIndices (Finset.Ico (0 : ℤ) b) m) :=
    fun _ hp => occurrence_slot hp
  refine ⟨hm, hl.injOn, Finset.surjOn_of_injOn_of_card_le _ hm hl.injOn ?_⟩
  rw [Finset.card_range, card_stepIndices, start]

theorem occurrence_spec (hr : r < start m b) :
    occurrence b m r ∈ stepIndices (Finset.Ico (0 : ℤ) b) m ∧ slot m (occurrence b m r) = r := by
  obtain ⟨p, hp, rfl⟩ := (slot_bijOn b m).surjOn (Finset.mem_range.mpr hr)
  rw [occurrence_slot hp]
  exact ⟨hp, rfl⟩

theorem occurrence_bijOn (b : ℕ) (m : ℤ → ℕ) :
    Set.BijOn (occurrence b m) (Finset.range (start m b)) (stepIndices (Finset.Ico (0 : ℤ) b) m) :=
  (slot_bijOn b m).symm
    ⟨fun _ hr => (occurrence_spec (Finset.mem_range.mp hr)).2, fun _ hp => occurrence_slot hp⟩

def nextCap (b : ℕ) (i : ℤ) : ℤ := if i + 1 < b then i + 1 else 0

theorem nextCap_mem (hi : i ∈ Finset.Ico (0 : ℤ) b) :
    nextCap b i ∈ Finset.Ico (0 : ℤ) b := by
  rw [Finset.mem_Ico] at hi ⊢
  unfold nextCap
  split <;> omega

def advance (b : ℕ) (m : ℤ → ℕ) (p : ℤ × ℕ) : ℤ × ℕ :=
  if p.2 + 1 < 2 * m p.1 then (p.1, p.2 + 1) else (nextCap b p.1, 0)

theorem advance_mem (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    advance b m p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m := by
  obtain ⟨i, s⟩ := p
  have hi := (mem_stepIndices.mp hp).1
  by_cases h : s + 1 < 2 * m i
  · rw [advance, ite_eq_left h]
    exact mem_stepIndices.mpr ⟨hi, h⟩
  · have hn := nextCap_mem hi
    rw [advance, ite_eq_right h]
    exact mem_stepIndices.mpr ⟨hn, Nat.mul_pos (by decide) (pos _ hn)⟩

theorem slot_advance (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    slot m (advance b m p) = (slot m p + 1) % start m b := by
  rw [← Nat.mod_eq_of_lt (slot_lt_period (advance_mem pos hp))]
  obtain ⟨i, s⟩ := p
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  obtain ⟨h₀, hb⟩ := Finset.mem_Ico.mp hi
  by_cases h : s + 1 < 2 * m i
  · simp [advance, h, slot, Nat.add_assoc]
  have he : slot m (i, s) + 1 = start m (i + 1) := by
    rw [start_succ m h₀, slot, Nat.add_assoc, show s + 1 = 2 * m i by omega]
  rw [he]
  rcases lt_or_eq_of_le (show i + 1 ≤ (b : ℤ) by omega) with hn | hn <;>
    simp [advance, h, slot, nextCap, hn]

theorem occurrence_succ (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i) (hr : r < start m b) :
    occurrence b m ((r + 1) % start m b) = advance b m (occurrence b m r) := by
  obtain ⟨hp, he⟩ := occurrence_spec hr
  have hn := slot_advance pos hp
  rw [he] at hn
  rw [← hn, occurrence_slot (advance_mem pos hp)]

variable {ι : Type*} {f : ℤ → ℕ → ι}

def MatchingEndpoints (b : ℕ) (m : ℤ → ℕ) (f : ℤ → ℕ → ι) : Prop :=
  ∀ i ∈ Finset.Ico (0 : ℤ) b, f i (2 * m i) = f (nextCap b i) 0

theorem matchingEndpoints_of_periodic {X : ℤ → ι} (hX : Function.Periodic X (b : ℤ))
    (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (X i, X (i + 1))) :
    MatchingEndpoints b m f := by
  intro i hi
  rw [(Prod.mk.inj (ends i hi)).2, (Prod.mk.inj (ends _ (nextCap_mem hi))).1]
  unfold nextCap
  split
  · rfl
  · have := (Finset.mem_Ico.mp hi).2
    rw [show i + 1 = (b : ℤ) by omega]
    simpa using hX 0

theorem step_advance (join : MatchingEndpoints b m f)
    (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    (step f p).2 = (step f (advance b m p)).1 := by
  obtain ⟨i, s⟩ := p
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  by_cases h : s + 1 < 2 * m i
  · simp [advance, h, step]
  · simp only [advance, step, ite_eq_right h]
    rw [show s + 1 = 2 * m i by omega, join i hi]

def orderedStep (b : ℕ) (m : ℤ → ℕ) (f : ℤ → ℕ → ι) (r : ℕ) : ι × ι :=
  step f (occurrence b m r)

theorem orderedStep_slot (f : ℤ → ℕ → ι) (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    orderedStep b m f (slot m p) = step f p := by rw [orderedStep, occurrence_slot hp]

theorem orderedStep_succ (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (join : MatchingEndpoints b m f) (hr : r < start m b) :
    (orderedStep b m f r).2 = (orderedStep b m f ((r + 1) % start m b)).1 := by
  rw [orderedStep, orderedStep, occurrence_succ pos hr]
  exact step_advance join (occurrence_spec hr).1

theorem orderedStep_bijOn [DecidableEq ι] {F : Finset (ι × ι × ι)}
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f)) :
    Set.BijOn (orderedStep b m f) (Finset.range (start m b))
      {p | Exposed (capped F (Finset.Ico (0 : ℤ) b) m f) p.1 p.2} :=
  (c.step_bijOn cover).comp (occurrence_bijOn b m)

def slotResidue (M : ℕ) (k : ℤ) : ℕ := (k % M).toNat

variable {M : ℕ}

theorem slotResidue_lt (hM : 0 < M) (k : ℤ) : slotResidue M k < M := by
  have := Int.emod_lt_of_pos k (show (0 : ℤ) < M by omega)
  unfold slotResidue
  omega

theorem slotResidue_natCast (hr : r < M) : slotResidue M r = r := by
  rw [slotResidue, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hr]

theorem slotResidue_succ (hM : 0 < M) (k : ℤ) :
    slotResidue M (k + 1) = (slotResidue M k + 1) % M := by
  have hn := Int.emod_nonneg k (show (M : ℤ) ≠ 0 by omega)
  rw [slotResidue, slotResidue, ← Int.toNat_natCast ((_ + 1) % M), Int.natCast_emod,
    Int.natCast_add, Int.toNat_of_nonneg hn, Int.natCast_one, Int.emod_add_emod]

theorem slotResidue_bijOn (M : ℕ) :
    Set.BijOn (slotResidue M) (Finset.Ico (0 : ℤ) M) (Finset.range M) := by
  have hcast : ∀ k ∈ Finset.Ico (0 : ℤ) M, (slotResidue M k : ℤ) = k := by
    intro k hk
    obtain ⟨h₀, hlt⟩ := Finset.mem_Ico.mp hk
    rw [slotResidue, Int.emod_eq_of_lt h₀ hlt, Int.toNat_of_nonneg h₀]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact Finset.mem_range.mpr (by exact_mod_cast (hcast k hk).trans_lt (Finset.mem_Ico.mp hk).2)
  · intro k hk l hl he
    rw [← hcast k hk, he, hcast l hl]
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    exact ⟨r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, slotResidue_natCast hr'⟩

def boundaryVertex (b : ℕ) (m : ℤ → ℕ) (f : ℤ → ℕ → ι) (k : ℤ) : ι :=
  (orderedStep b m f (slotResidue (start m b) k)).1

theorem boundaryVertex_periodic (b : ℕ) (m : ℤ → ℕ) (f : ℤ → ℕ → ι) :
    Function.Periodic (boundaryVertex b m f) (start m b : ℤ) := by
  intro k
  simp only [boundaryVertex, slotResidue, Int.add_emod_right]

theorem boundaryVertex_step (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (join : MatchingEndpoints b m f) (hM : 0 < start m b) (k : ℤ) :
    (boundaryVertex b m f k, boundaryVertex b m f (k + 1)) =
      orderedStep b m f (slotResidue (start m b) k) := by
  rw [boundaryVertex, boundaryVertex, slotResidue_succ hM,
    ← orderedStep_succ pos join (slotResidue_lt hM k)]

theorem boundaryVertex_slot (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (join : MatchingEndpoints b m f) (hi : i ∈ Finset.Ico (0 : ℤ) b) (hs : s < 2 * m i) :
    let k : ℤ := slot m (i, s)
    (boundaryVertex b m f k, boundaryVertex b m f (k + 1)) = (f i s, f i (s + 1)) := by
  have hp := mem_stepIndices.mpr ⟨hi, hs⟩
  have hr := slot_lt_period hp
  dsimp only
  rw [boundaryVertex_step pos join ((Nat.zero_le _).trans_lt hr), slotResidue_natCast hr,
    orderedStep_slot f hp]
  rfl

theorem cyclic_boundary [DecidableEq ι] {F : Finset (ι × ι × ι)}
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f))
    (join : MatchingEndpoints b m f) :
    let M := start m b
    let V := boundaryVertex b m f
    Function.Periodic V (M : ℤ) ∧
      Set.BijOn (fun k : ℤ => (V k, V (k + 1))) (Finset.Ico (0 : ℤ) M)
        {p | Exposed (capped F (Finset.Ico (0 : ℤ) b) m f) p.1 p.2} := by
  intro M V
  refine ⟨boundaryVertex_periodic b m f, ((c.orderedStep_bijOn cover).comp
    (slotResidue_bijOn M)).congr ?_⟩
  intro k hk
  have := Finset.mem_Ico.mp hk
  exact (boundaryVertex_step c.pos join (by omega : 0 < M) k).symm

end DelaunayDirect.DelaunayCompletion.CapFamily
