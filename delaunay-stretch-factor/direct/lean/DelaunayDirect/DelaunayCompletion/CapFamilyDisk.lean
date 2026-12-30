module

public import DelaunayDirect.DelaunayCompletion.CapCircuit

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily

variable {ι : Type*} {F : Finset (ι × ι × ι)} {b M : ℕ} {V W : ℤ → ι}

namespace IndexedFaces

theorem CyclicBoundary.simple_iff_unique_outgoing (c : CyclicBoundary F M V) :
    Set.InjOn V (Finset.Ico (0 : ℤ) M) ↔
      ∀ {x y z : ι}, Exposed F x y → Exposed F x z → y = z := by
  constructor
  · intro simple x y z ey ez
    obtain ⟨i, hi, he⟩ := c.sides.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from ey)
    obtain ⟨j, hj, hf⟩ := c.sides.surjOn (show (x, z) ∈ {p | Exposed F p.1 p.2} from ez)
    obtain ⟨hix, hy⟩ := Prod.mk.inj he
    obtain ⟨hjx, hz⟩ := Prod.mk.inj hf
    rw [← hy, ← hz, simple hi hj (hix.trans hjx.symm)]
  · intro unique i hi j hj he
    have ei := c.exposed i
    rw [he] at ei
    exact c.sides.injOn hi hj (Prod.ext he (unique ei (c.exposed j)))

variable [DecidableEq ι]

theorem DiskCircuit.reindex (d : DiskCircuit F M V) (c : CyclicBoundary F M W) :
    DiskCircuit F M W :=
  ⟨c, c.simple_iff_unique_outgoing.mpr (d.boundary.simple_iff_unique_outgoing.mp d.simple),
    d.three_le, d.disk⟩

theorem DiskCircuit.exists_unique_rotation (d : DiskCircuit F M V) (c : CyclicBoundary F M W) :
    ∃! r : ℤ, r ∈ Finset.Ico (0 : ℤ) M ∧ ∀ k : ℤ, W k = V (r + k) := by
  obtain ⟨r, hr, he⟩ := d.boundary.sides.surjOn
    (show (W 0, W (0 + 1)) ∈ {p | Exposed F p.1 p.2} from c.exposed 0)
  have h₀ := (Prod.mk.inj he).1
  have forward (n : ℕ) : W n = V (r + n) := by
    induction n with
    | zero => simpa using h₀.symm
    | succ n ih =>
      have e := c.exposed n
      rw [ih] at e
      rw [Int.natCast_succ, ← add_assoc]
      exact d.boundary.simple_iff_unique_outgoing.mp d.simple e (d.boundary.exposed _)
  refine ⟨r, ⟨hr, fun k => ?_⟩, ?_⟩
  · have hp := (Prod.mk.inj (d.boundary.step_add_mul (r + slotResidue M k) (k / M))).1
    rw [add_assoc, slotResidue_add_div_mul c.pos] at hp
    exact (Prod.mk.inj (c.step_residue k)).1.trans ((forward _).trans hp.symm)
  · rintro s ⟨hs, h⟩
    apply d.simple hs hr
    simpa using (h 0).symm.trans h₀.symm

end IndexedFaces

open IndexedFaces

namespace CapFamily

variable [DecidableEq ι]

theorem exists_diskCircuit {κ : Type*} {S T : Finset κ} {m : κ → ℕ} {f : κ → ℕ → ι}
    (c : CapFamily F S m f) (d : DiskCircuit F b V) (hT : T ⊆ S) :
    ∃ W, DiskCircuit (capped F T m f) (b + ∑ i ∈ T, (2 * m i - 1)) W := by
  classical
  induction T, hT using c.attach_induction with
  | start => simpa using (show ∃ W, DiskCircuit F b W from ⟨V, d⟩)
  | step i U hi _ hiU e hn ih =>
    obtain ⟨W, prev⟩ := ih
    have hm := c.pos i hi
    obtain ⟨r, _, _, next⟩ := prev.attach_cap e hm (c.inj i hi) hn
    have hb := prev.three_le
    rw [capped_insert, Finset.sum_insert hiU]
    exact ⟨_, by convert next using 1; omega⟩

variable {m : ℤ → ℕ} {f : ℤ → ℕ → ι}

theorem period_eq_start (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f) :
    b + ∑ i ∈ Finset.Ico (0 : ℤ) b, (2 * m i - 1) = start m b := by
  have hl : 2 * b ≤ start m b := by simpa [start, Int.card_Ico] using c.two_mul_card_le
  rw [c.vertex_increment (Finset.Subset.refl _), Int.card_Ico, sub_zero, Int.toNat_natCast, ← start]
  exact Nat.add_sub_of_le (by omega)

theorem diskCircuit_of_matching (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (d : DiskCircuit F b V)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f))
    (join : MatchingEndpoints b m f) :
    DiskCircuit (capped F (Finset.Ico (0 : ℤ) b) m f) (start m b) (boundaryVertex b m f) := by
  obtain ⟨W, hw⟩ := c.exists_diskCircuit d (Finset.Subset.refl _)
  rw [c.period_eq_start] at hw
  obtain ⟨hp, hs⟩ := c.cyclic_boundary cover join
  exact hw.reindex ⟨hw.boundary.pos, hp, hs⟩

omit [DecidableEq ι] in
theorem boundaryVertex_closed_slot (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i)
    (join : MatchingEndpoints b m f) {i : ℤ} (hi : i ∈ Finset.Ico (0 : ℤ) b)
    {s : ℕ} (hs : s ≤ 2 * m i) :
    boundaryVertex b m f ((start m i : ℤ) + s) = f i s := by
  cases s with
  | zero =>
    have h := Nat.mul_pos (by decide : 0 < 2) (pos i hi)
    simpa [slot] using (Prod.mk.inj (boundaryVertex_slot pos join hi h)).1
  | succ s =>
    simpa [slot, add_assoc] using
      (Prod.mk.inj (boundaryVertex_slot pos join hi (Nat.lt_of_succ_le hs))).2

theorem cover_and_match (old : CyclicBoundary F b V)
    (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) :
    (∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f)) ∧
      MatchingEndpoints b m f := by
  refine ⟨?_, matchingEndpoints_of_periodic old.periodic ends⟩
  intro x y e
  obtain ⟨i, hi, he⟩ := old.sides.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from e)
  exact Finset.mem_image.mpr ⟨i, hi, (ends i hi).trans he⟩

variable (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f) (d : DiskCircuit F b V)
  (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
include c d ends

theorem diskCircuit :
    DiskCircuit (capped F (Finset.Ico (0 : ℤ) b) m f) (start m b) (boundaryVertex b m f) := by
  obtain ⟨cover, join⟩ := cover_and_match d.boundary ends
  exact c.diskCircuit_of_matching d cover join

theorem boundaryVertex_eq_slot_iff {i : ℤ} (hi : i ∈ Finset.Ico (0 : ℤ) b)
    {s : ℕ} (hs : s ≤ 2 * m i) (k : ℤ) :
    boundaryVertex b m f k = f i s ↔
      ∃ q : ℤ, k = (start m i : ℤ) + s + q * start m b := by
  have h := c.diskCircuit d ends
  rw [← boundaryVertex_closed_slot c.pos (matchingEndpoints_of_periodic d.boundary.periodic ends)
    hi hs]
  exact h.boundary.vertex_eq_iff h.simple _ _

theorem boundaryVertex_junction {i : ℤ} (hi : i ∈ Finset.Ico (0 : ℤ) b) :
    let W := boundaryVertex b m f
    let k : ℤ := start m (i + 1)
    W (k - 1) = f i (2 * m i - 1) ∧ W k = V (i + 1) ∧ W (k + 1) = f (nextCap b i) 1 := by
  intro W k
  have join := matchingEndpoints_of_periodic d.boundary.periodic ends
  have hm := c.pos i hi
  have hk : k = (start m i : ℤ) + ↑(2 * m i : ℕ) := by
    simp [k, start_succ m (Finset.mem_Ico.mp hi).1]
  have hy : W k = f i (2 * m i) := by
    rw [hk]
    exact boundaryVertex_closed_slot c.pos join hi le_rfl
  refine ⟨?_, hy.trans (Prod.mk.inj (ends i hi)).2, ?_⟩
  · rw [show k - 1 = (start m i : ℤ) + ↑(2 * m i - 1 : ℕ) by omega]
    exact boundaryVertex_closed_slot c.pos join hi (Nat.sub_le _ _)
  · have h := c.diskCircuit d ends
    have hn := nextCap_mem hi
    have hs := Nat.mul_pos (by decide : 0 < 2) (c.pos _ hn)
    apply h.boundary.simple_iff_unique_outgoing.mp h.simple (h.boundary.exposed k)
    rw [c.exposed_capped_iff (Finset.Subset.refl _)]
    exact Or.inr ⟨_, hn, 0, hs, hy.trans (join i hi), rfl⟩

theorem boundaryVertex_seam :
    let W := boundaryVertex b m f
    let i := (b : ℤ) - 1
    W (-1) = f i (2 * m i - 1) ∧ W 0 = V 0 ∧ W 1 = f 0 1 := by
  have hb := d.three_le
  have hi : (b : ℤ) - 1 ∈ Finset.Ico (0 : ℤ) b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hp := boundaryVertex_periodic b m f
  have hM := hp 0
  have hv := d.boundary.periodic 0
  rw [zero_add] at hM hv
  have hj := c.boundaryVertex_junction d ends hi
  dsimp only at hj ⊢
  rw [sub_add_cancel, sub_eq_neg_add, hp (-1), add_comm _ (1 : ℤ), hp 1] at hj
  simpa [nextCap, hM, hv] using hj

end CapFamily
end DelaunayDirect.DelaunayCompletion
