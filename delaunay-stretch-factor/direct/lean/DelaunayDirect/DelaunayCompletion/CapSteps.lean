module

public import DelaunayDirect.DelaunayCompletion.CapFamily
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.CapFamily

open IndexedFaces CapIndex

variable {ι κ : Type*}

def stepIndices (S : Finset κ) (m : κ → ℕ) : Finset (κ × ℕ) :=
  (S.sigma fun i => Finset.range (2 * m i)).map (Equiv.sigmaEquivProd κ ℕ).toEmbedding

def step (f : κ → ℕ → ι) (p : κ × ℕ) : ι × ι :=
  (f p.1 p.2, f p.1 (p.2 + 1))

variable {S : Finset κ} {m : κ → ℕ} {f : κ → ℕ → ι} {i j : κ} {s t : ℕ}

@[simp] theorem mem_stepIndices :
    (i, s) ∈ stepIndices S m ↔ i ∈ S ∧ s < 2 * m i := by
  rw [stepIndices, Finset.mem_map_equiv, Finset.mem_sigma, Finset.mem_range]
  rfl

theorem card_stepIndices (S : Finset κ) (m : κ → ℕ) :
    (stepIndices S m).card = 2 * ∑ i ∈ S, m i := by
  rw [stepIndices, Finset.card_map, Finset.card_sigma, Finset.mul_sum]
  simp only [Finset.card_range]

variable [DecidableEq ι] {F : Finset (ι × ι × ι)} {x y : ι}

def forwardSteps (S : Finset κ) (m : κ → ℕ) (f : κ → ℕ → ι) : Finset (ι × ι) :=
  (stepIndices S m).image (step f)

theorem mem_forwardSteps :
    (x, y) ∈ forwardSteps S m f ↔
      ∃ i ∈ S, ∃ s < 2 * m i, x = f i s ∧ y = f i (s + 1) := by
  constructor
  · intro h
    obtain ⟨⟨i, s⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
    exact ⟨i, hi, s, hs, Prod.mk.inj he.symm⟩
  · rintro ⟨i, hi, s, hs, rfl, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, s), mem_stepIndices.mpr ⟨hi, hs⟩, rfl⟩

variable (c : CapFamily F S m f)
include c

theorem slot_notMem_iff (hi : i ∈ S) (hs : s ≤ 2 * m i) :
    f i s ∉ vertices F ↔ s ∈ fresh (m i) := by
  refine ⟨fun hn => ?_, c.fresh_old hi s⟩
  rcases Nat.eq_zero_or_pos s with rfl | h₀
  · exact (hn (c.exposed i hi).ends.1).elim
  rcases hs.eq_or_lt with he | hl
  · rw [he] at hn
    exact (hn (c.exposed i hi).ends.2).elim
  · exact Finset.mem_Ioo.mpr ⟨h₀, hl⟩

theorem eq_of_fresh_slot (hi : i ∈ S) (hj : j ∈ S) (hs : s ∈ fresh (m i))
    (ht : t ≤ 2 * m j) (he : f i s = f j t) : i = j ∧ s = t := by
  have ht' : t ∈ fresh (m j) := (c.slot_notMem_iff hj ht).mp (he ▸ c.fresh_old hi s hs)
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (c.separate hi hj hne) (Finset.mem_image_of_mem _ hs)
      (Finset.mem_image.mpr ⟨t, ht', he.symm⟩)
  subst j
  exact ⟨rfl, c.inj i hi ⟨Nat.zero_le _, (Finset.mem_Ioo.mp hs).2.le⟩ ⟨Nat.zero_le _, ht⟩ he⟩

theorem forward_eq_iff (hi : i ∈ S) (hj : j ∈ S) (hs : s < 2 * m i) (ht : t < 2 * m j) :
    (f i s, f i (s + 1)) = (f j t, f j (t + 1)) ↔ i = j ∧ s = t := by
  constructor
  · intro he
    obtain ⟨hl, hr⟩ := Prod.mk.inj he
    rcases (forward_side hs).fresh_or_closing (c.pos i hi) with h | h | h
    · exact c.eq_of_fresh_slot hi hj h ht.le hl
    · obtain ⟨hij, hst⟩ := c.eq_of_fresh_slot hi hj h ht hr
      exact ⟨hij, Nat.succ.inj hst⟩
    · exact (hs.ne h.1).elim
  · rintro ⟨rfl, rfl⟩
    rfl

theorem step_injOn : Set.InjOn (step f) (stepIndices S m) := by
  rintro ⟨i, s⟩ hp ⟨j, t⟩ hq he
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  obtain ⟨hj, ht⟩ := mem_stepIndices.mp hq
  obtain ⟨rfl, rfl⟩ := (c.forward_eq_iff hi hj hs ht).mp he
  rfl

theorem card_forwardSteps : (forwardSteps S m f).card = 2 * ∑ i ∈ S, m i := by
  rw [forwardSteps, Finset.card_image_of_injOn c.step_injOn, card_stepIndices]

section Boundary

variable (cover : ∀ x y, Exposed F x y → (x, y) ∈ S.image (base m f))
include cover

theorem mem_forwardSteps_iff_exposed :
    (x, y) ∈ forwardSteps S m f ↔ Exposed (capped F S m f) x y :=
  mem_forwardSteps.trans (c.exposed_all_iff cover).symm

theorem forwardSteps_eq_exposed :
    (forwardSteps S m f : Set (ι × ι)) = {p | Exposed (capped F S m f) p.1 p.2} := by
  ext ⟨x, y⟩
  exact c.mem_forwardSteps_iff_exposed cover

theorem step_bijOn :
    Set.BijOn (step f) (stepIndices S m) {p | Exposed (capped F S m f) p.1 p.2} := by
  rw [← c.forwardSteps_eq_exposed cover, forwardSteps, Finset.coe_image]
  exact c.step_injOn.bijOn_image

theorem ncard_exposed :
    {p : ι × ι | Exposed (capped F S m f) p.1 p.2}.ncard = 2 * ∑ i ∈ S, m i := by
  rw [← c.forwardSteps_eq_exposed cover, Set.ncard_coe_finset, c.card_forwardSteps]

theorem card_boundary_edges :
    ((forwardSteps S m f).image fun p => ({p.1, p.2} : Finset ι)).card =
      2 * ∑ i ∈ S, m i := by
  rw [Finset.card_image_of_injOn, c.card_forwardSteps]
  rintro ⟨x, y⟩ hp ⟨a, b⟩ hq he
  exact ((c.mem_forwardSteps_iff_exposed cover).mp hp).eq_of_pair_subset
    ((c.mem_forwardSteps_iff_exposed cover).mp hq) (le_of_eq he)

end Boundary

theorem two_mul_card_le : 2 * S.card ≤ 2 * ∑ i ∈ S, m i := by
  rw [Finset.card_eq_sum_ones]
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i hi => c.pos i hi)

omit c in
theorem period_bound {b : ℕ} {m : ℤ → ℕ} {f : ℤ → ℕ → ι}
    (h : CapFamily F (Finset.Ico (0 : ℤ) b) m f) (hb : 3 ≤ b) :
    let M := 2 * ∑ i ∈ Finset.Ico (0 : ℤ) b, m i
    2 * b ≤ M ∧ 6 ≤ 2 * b := by
  refine ⟨?_, by omega⟩
  simpa [Int.card_Ico] using h.two_mul_card_le

end DelaunayDirect.DelaunayCompletion.CapFamily
