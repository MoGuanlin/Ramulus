module

public import DelaunayDirect.DelaunayCompletion.CapIndices
public import DelaunayDirect.DelaunayCompletion.EdgeAttachment

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.CapIndex

open IndexedFaces

variable {m k : ℕ}

def through (m k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  insert (apex m) (((Finset.Ico 1 k).image (lower m)) ∪ ((Finset.Ico 1 k).image (upper m)))

def afterLower (m k : ℕ) := insert (lower m k) (through m k)

theorem through_one (m : ℕ) : through m 1 = {apex m} := by simp [through]

theorem through_self (m : ℕ) : through m m = faces m := rfl

theorem through_mono (m : ℕ) : Monotone (through m) := by
  intro i j hij
  have h : Finset.Ico 1 i ⊆ Finset.Ico 1 j := Finset.Ico_subset_Ico le_rfl hij
  exact Finset.insert_subset_insert _ (Finset.union_subset_union
    (Finset.image_subset_image h) (Finset.image_subset_image h))

theorem through_succ (hk : 1 ≤ k) :
    through m (k + 1) = insert (upper m k) (afterLower m k) := by
  unfold afterLower through
  rw [Nat.Ico_succ_right_eq_insert_Ico hk, Finset.image_insert, Finset.image_insert,
    Finset.insert_union, Finset.union_insert, Finset.insert_comm (apex m) (lower m k),
    Finset.insert_comm (apex m) (upper m k), Finset.insert_comm (lower m k) (upper m k)]

structure Stage (F : Finset (ℕ × ℕ × ℕ)) (l r : ℕ) : Prop where
  slots : vertices F = Finset.Icc l r
  exposed : Exposed F r l
  shellable : EdgeShellable F

theorem apex_stage (hm : 0 < m) : Stage (through m 1) (aSlot m 1) (bSlot m 1) := by
  rw [through_one]
  have hzb : m ≠ bSlot m 1 := by unfold bSlot; omega
  have hza : m ≠ aSlot m 1 := by unfold aSlot; omega
  have hba : bSlot m 1 ≠ aSlot m 1 := by unfold aSlot bSlot; omega
  refine ⟨?_, ?_, .triangle hzb hza hba⟩
  · rw [vertices, Finset.singleton_biUnion]
    ext i
    simp only [corners, apex, aSlot, bSlot, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  · exact (fresh_sides (F := ∅) hzb hza hba (by simp [vertices])).1

theorem lower_step (h : Stage (through m k) (aSlot m k) (bSlot m k)) (hkm : k < m) :
    Attachment (through m k) (bSlot m k) (aSlot m k) (aSlot m (k + 1)) ∧
      Stage (afterLower m k) (aSlot m (k + 1)) (bSlot m k) := by
  have ha : Attachment (through m k) (bSlot m k) (aSlot m k) (aSlot m (k + 1)) := by
    refine ⟨h.exposed, ?_⟩
    rw [h.slots, Finset.mem_Icc]
    unfold aSlot
    omega
  refine ⟨ha, ?_, ha.new_sides.1, h.shellable.attach ha⟩
  rw [afterLower, lower, ha.vertices_insert, h.slots]
  ext i
  simp only [Finset.mem_insert, Finset.mem_Icc, aSlot, bSlot]
  omega

theorem upper_step (h : Stage (afterLower m k) (aSlot m (k + 1)) (bSlot m k)) (hk : 1 ≤ k) :
    Attachment (afterLower m k) (bSlot m k) (aSlot m (k + 1)) (bSlot m (k + 1)) ∧
      Stage (through m (k + 1)) (aSlot m (k + 1)) (bSlot m (k + 1)) := by
  have ha : Attachment (afterLower m k) (bSlot m k) (aSlot m (k + 1)) (bSlot m (k + 1)) := by
    refine ⟨h.exposed, ?_⟩
    rw [h.slots, Finset.mem_Icc]
    unfold bSlot
    omega
  rw [through_succ hk]
  refine ⟨ha, ?_, ha.new_sides.2, h.shellable.attach ha⟩
  rw [upper, ha.vertices_insert, h.slots]
  ext i
  simp only [Finset.mem_insert, Finset.mem_Icc, aSlot, bSlot]
  omega

theorem through_stage (hk : k ∈ Set.Icc 1 m) :
    Stage (through m k) (aSlot m k) (bSlot m k) := by
  obtain ⟨hk, hkm⟩ := hk
  induction k, hk using Nat.le_induction with
  | base => exact apex_stage hkm
  | succ k hk ih =>
    have hl := lower_step (ih (Nat.le_of_succ_le hkm)) hkm
    exact (upper_step hl.2 hk).2

theorem strip_attachments (hk : k ∈ Set.Ico 1 m) :
    Attachment (through m k) (bSlot m k) (aSlot m k) (aSlot m (k + 1)) ∧
    Stage (afterLower m k) (aSlot m (k + 1)) (bSlot m k) ∧
    Attachment (afterLower m k) (bSlot m k) (aSlot m (k + 1)) (bSlot m (k + 1)) := by
  have hl := lower_step (through_stage ⟨hk.1, hk.2.le⟩) hk.2
  exact ⟨hl.1, hl.2, (upper_step hl.2 hk.1).1⟩

theorem strip_intersections (hk : k ∈ Set.Ico 1 m) :
    simplices (through m k) ∩ simplices {lower m k} =
      ({bSlot m k, aSlot m k} : Finset ℕ).powerset ∧
    simplices (afterLower m k) ∩ simplices {upper m k} =
      ({bSlot m k, aSlot m (k + 1)} : Finset ℕ).powerset := by
  obtain ⟨hl, _, hu⟩ := strip_attachments hk
  exact ⟨hl.intersection, hu.intersection⟩

theorem strip_inclusions (hk : k ∈ Set.Ico 1 m) :
    through m k ⊂ afterLower m k ∧ afterLower m k ⊂ through m (k + 1) ∧
      through m (k + 1) ⊆ faces m := by
  obtain ⟨hl, _, hu⟩ := strip_attachments hk
  refine ⟨Finset.ssubset_insert hl.face_notMem, ?_, through_mono m hk.2⟩
  rw [through_succ hk.1]
  exact Finset.ssubset_insert hu.face_notMem

theorem shelling_induction (hm : 0 < m) {P : Finset (ℕ × ℕ × ℕ) → Prop}
    (start : P {apex m})
    (step : ∀ {F x y z}, Attachment F x y z → insert (y, x, z) F ⊆ faces m →
      P F → P (insert (y, x, z) F)) : P (faces m) := by
  have rows (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : P (through m k) := by
    induction k, hk using Nat.le_induction with
    | base => rwa [through_one]
    | succ k hk ih =>
      obtain ⟨hl, _, hu⟩ := strip_attachments (m := m) (k := k) ⟨hk, hkm⟩
      obtain ⟨_, hsub, hlast⟩ := strip_inclusions (m := m) (k := k) ⟨hk, hkm⟩
      have mid := step hl (hsub.1.trans hlast) (ih (Nat.le_of_succ_le hkm))
      rw [through_succ hk] at hlast ⊢
      exact step hu hlast mid
  exact rows m hm le_rfl

theorem faces_stage (hm : 0 < m) : Stage (faces m) 0 (2 * m) := by
  simpa only [through_self, aSlot, bSlot, Nat.sub_self, two_mul] using
    through_stage (show m ∈ Set.Icc 1 m from ⟨hm, le_rfl⟩)

end DelaunayDirect.DelaunayCompletion.CapIndex
