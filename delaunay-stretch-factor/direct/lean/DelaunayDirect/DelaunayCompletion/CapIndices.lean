module

public import DelaunayDirect.DelaunayCompletion.CapBoundaryAngles
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Convert
import Mathlib.Tactic.WLOG

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

namespace CapIndex

def aSlot (m k : ℕ) := m - k
def bSlot (m k : ℕ) := m + k

variable {m k a b c d : ℕ}

theorem shared_apex (hk : k ≤ m) : aSlot m k = bSlot m d ↔ k = 0 ∧ d = 0 := by
  unfold aSlot bSlot
  omega

def fresh (m : ℕ) := Finset.Ioo 0 (2 * m)

theorem card_fresh (m : ℕ) : (fresh m).card = 2 * m - 1 := by simp [fresh]

def apex (m : ℕ) := (m, bSlot m 1, aSlot m 1)

def lower (m k : ℕ) := (aSlot m k, bSlot m k, aSlot m (k + 1))

def upper (m k : ℕ) := (aSlot m (k + 1), bSlot m k, bSlot m (k + 1))

def faces (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  insert (apex m) (((Finset.Ico 1 m).image (lower m)) ∪ ((Finset.Ico 1 m).image (upper m)))

theorem mem_faces {f : ℕ × ℕ × ℕ} :
    f ∈ faces m ↔ f = apex m ∨ (∃ k ∈ Set.Ico 1 m, lower m k = f) ∨
      ∃ k ∈ Set.Ico 1 m, upper m k = f := by
  simp only [faces, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_Ico, Set.mem_Ico]

theorem card_faces (hm : 0 < m) : (faces m).card = 2 * m - 1 := by
  have hl : Function.Injective (lower m) := by
    intro i j h
    exact Nat.add_left_cancel (congrArg (fun f => f.2.1) h : m + i = m + j)
  have hu : Function.Injective (upper m) := by
    intro i j h
    exact Nat.add_left_cancel (congrArg (fun f => f.2.1) h : m + i = m + j)
  have hd : Disjoint ((Finset.Ico 1 m).image (lower m)) ((Finset.Ico 1 m).image (upper m)) := by
    rw [Finset.disjoint_left]
    intro f hf hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hg
    simp only [lower, upper, aSlot, bSlot, Prod.mk.injEq] at he
    omega
  unfold faces
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hl, Finset.card_image_of_injective _ hu, Nat.card_Ico]
  · omega
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
      lower, upper, apex, aSlot, bSlot, Prod.mk.injEq]
    rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩) <;> omega

theorem single : faces 1 = {(1, 2, 0)} ∧ fresh 1 = {1} := by decide

theorem face_slots (hm : 0 < m) (hf : (a, b, c) ∈ faces m) :
    a ≤ m ∧ m < b ∧ b ≤ 2 * m ∧ c ≤ 2 * m ∧ (a ∈ fresh m ∨ b ∈ fresh m) := by
  simp only [mem_faces, Set.mem_Ico, apex, lower, upper, aSlot, bSlot, Prod.mk.injEq] at hf
  simp only [fresh, Finset.mem_Ioo]
  rcases hf with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;> omega

theorem no_rotation (hm : 0 < m) (hf : (a, b, c) ∈ faces m) :
    (b, c, a) ∉ faces m ∧ (c, a, b) ∉ faces m := by
  obtain ⟨ha, hb, _⟩ := face_slots hm hf
  exact ⟨fun h => hb.not_ge (face_slots hm h).1, fun h => ha.not_gt (face_slots hm h).2.1⟩

def Side (m a b c : ℕ) : Prop :=
  (a, b, c) ∈ faces m ∨ (b, c, a) ∈ faces m ∨ (c, a, b) ∈ faces m

theorem Side.rotate (h : Side m a b c) : Side m b c a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem lower_side (hk : k ∈ Set.Ico 1 m) :
    Side m (aSlot m k) (bSlot m k) (aSlot m (k + 1)) :=
  Or.inl (mem_faces.mpr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))

theorem upper_side (hk : k < m) :
    Side m (aSlot m (k + 1)) (bSlot m k) (bSlot m (k + 1)) := by
  cases k with
  | zero => exact Or.inr (Or.inl (mem_faces.mpr (Or.inl rfl)))
  | succ k => exact Or.inl (mem_faces.mpr (Or.inr (Or.inr ⟨k + 1, ⟨by omega, hk⟩, rfl⟩)))

def opposite (m s : ℕ) :=
  if s < m then bSlot m (max 1 (m - (s + 1))) else aSlot m (s - m + 1)

theorem forward_side (hs : a < 2 * m) : Side m a (a + 1) (opposite m a) := by
  unfold opposite
  split
  · by_cases hz : m - (a + 1) = 0
    · convert upper_side (show 0 < m by omega) using 1 <;> dsimp only [aSlot, bSlot] <;> omega
    · have hk : m - (a + 1) ∈ Set.Ico 1 m := ⟨by omega, by omega⟩
      convert (lower_side hk).rotate.rotate using 1 <;> dsimp only [aSlot, bSlot] <;> omega
  · convert (upper_side (show a - m < m by omega)).rotate using 1 <;>
      dsimp only [aSlot, bSlot] <;> omega

theorem closing_side (hm : 0 < m) : Side m (2 * m) 0 (bSlot m (m - 1)) := by
  have h := (upper_side (Nat.sub_lt hm Nat.one_pos)).rotate.rotate
  simpa only [Nat.sub_add_cancel hm, aSlot, bSlot, Nat.sub_self, two_mul] using h

theorem side_iff (hm : 0 < m) :
    Side m a b c ↔
      (a < 2 * m ∧ b = a + 1 ∧ c = opposite m a) ∨
      (a + b = 2 * m ∧ 0 < a ∧ a ≠ b ∧ c = a - 1) ∨
      (a + b + 1 = 2 * m ∧ (a + 1 < b ∨ b + 1 < a) ∧ c = b + 1) := by
  constructor
  · simp only [Side, mem_faces, Set.mem_Ico, apex, lower, upper, Prod.mk.injEq, aSlot, bSlot]
    rintro ((h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩) |
      (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩))
    · left; rw [opposite, ite_eq_right (by omega), aSlot]; omega
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · left; rw [opposite, ite_eq_left (by omega), bSlot]; omega
    · left; rw [opposite, ite_eq_left (by omega), bSlot]; omega
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · left; rw [opposite, ite_eq_right (by omega), aSlot]; omega
  · rintro (⟨ha, rfl, rfl⟩ | ⟨hs, ha, hn, rfl⟩ | ⟨hs, hd, rfl⟩)
    · exact forward_side ha
    · rcases lt_or_gt_of_ne hn with h | h
      · have hk : m - a ∈ Set.Ico 1 m := ⟨by omega, by omega⟩
        convert lower_side hk using 1 <;> dsimp only [aSlot, bSlot] <;> omega
      · convert (upper_side (show a - m - 1 < m by omega)).rotate.rotate using 1 <;>
          dsimp only [aSlot, bSlot] <;> omega
    · rcases hd with h | h
      · convert upper_side (show b - m < m by omega) using 1 <;> dsimp only [aSlot, bSlot] <;> omega
      · have hk : a - m ∈ Set.Ico 1 m := ⟨by omega, by omega⟩
        convert (lower_side hk).rotate using 1 <;> dsimp only [aSlot, bSlot] <;> omega

theorem Side.unique (hm : 0 < m) (h : Side m a b c) (h' : Side m a b d) : c = d := by
  rw [side_iff hm] at h h'
  omega

theorem Side.ne (hm : 0 < m) (h : Side m a b c) : a ≠ b := by
  rw [side_iff hm] at h
  omega

theorem Side.fresh_or_closing (hm : 0 < m) (h : Side m a b c) :
    a ∈ fresh m ∨ b ∈ fresh m ∨ (a = 2 * m ∧ b = 0) := by
  rw [side_iff hm] at h
  simp only [fresh, Finset.mem_Ioo]
  omega

theorem boundary_iff (hm : 0 < m) :
    Side m a b c ∧ ¬ (∃ d, Side m b a d) ↔
      (a < 2 * m ∧ b = a + 1 ∧ c = opposite m a) ∨
      (a = 2 * m ∧ b = 0 ∧ c = bSlot m (m - 1)) := by
  constructor
  · rintro ⟨h, hn⟩
    rcases (side_iff hm).mp h with h | ⟨hs, _, hab, rfl⟩ | ⟨hs, hg, _⟩
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · right
        unfold bSlot
        omega
      · exact (hn ⟨b - 1, (side_iff hm).mpr (Or.inr (Or.inl
          ⟨by rwa [add_comm], hb, hab.symm, rfl⟩))⟩).elim
    · exact (hn ⟨a + 1, (side_iff hm).mpr (Or.inr (Or.inr
        ⟨by rwa [add_comm b a], hg.symm, rfl⟩))⟩).elim
  · rintro (⟨hs, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨forward_side hs, ?_⟩
      rintro ⟨d, hd⟩
      rw [side_iff hm] at hd
      omega
    · refine ⟨closing_side hm, ?_⟩
      rintro ⟨d, hd⟩
      rw [side_iff hm] at hd
      omega

theorem used_iff (hm : 0 < m) : (∃ b c, Side m a b c) ↔ a ≤ 2 * m := by
  constructor
  · rintro ⟨b, c, h⟩
    rw [side_iff hm] at h
    omega
  · intro ha
    rcases ha.eq_or_lt with rfl | h
    · exact ⟨_, _, closing_side hm⟩
    · exact ⟨_, _, forward_side h⟩

theorem mem_fresh_iff (hm : 0 < m) :
    a ∈ fresh m ↔ (∃ b c, Side m a b c) ∧ a ≠ 0 ∧ a ≠ 2 * m := by
  rw [used_iff hm, fresh, Finset.mem_Ioo]
  omega

theorem interior_cases (hm : 0 < m) (h : Side m a b c) (h' : Side m b a d) (hab : a < b) :
    ∃ k ∈ Set.Ico 1 m,
      (a = aSlot m k ∧ b = bSlot m k ∧ c = aSlot m (k + 1) ∧ d = bSlot m (k - 1)) ∨
      (a = aSlot m (k + 1) ∧ b = bSlot m k ∧ c = bSlot m (k + 1) ∧ d = aSlot m k) := by
  rw [side_iff hm] at h h'
  rcases h with hleg | hrow | hdiag
  · omega
  · refine ⟨b - m, ⟨by omega, by omega⟩, Or.inl ?_⟩
    unfold aSlot bSlot
    omega
  · refine ⟨b - m, ⟨by omega, by omega⟩, Or.inr ?_⟩
    unfold aSlot bSlot
    omega

end CapIndex

namespace StraightCap

open CapIndex Real
open scoped EuclideanGeometry

variable (C : StraightCap) {k a b c d : ℕ}

theorem path_aSlot (hk : k ≤ C.m) : C.path (aSlot C.m k) = C.A k := by
  rw [aSlot, C.path_first (Nat.sub_le _ _), Nat.sub_sub_self hk]

theorem path_bSlot (k : ℕ) : C.path (bSlot C.m k) = C.B k := by
  rw [bSlot, C.path_second (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem indexed_face_pos {f : ℕ × ℕ × ℕ} (hf : f ∈ faces C.m) :
    0 < orient (C.path f.1) (C.path f.2.1) (C.path f.2.2) := by
  rcases mem_faces.mp hf with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · simp only [apex, C.path_endpoints.2.1, C.path_bSlot, C.path_aSlot C.side.count_pos]
    exact C.apex_pos
  · simp only [lower, C.path_aSlot hk.2.le, C.path_bSlot, C.path_aSlot hk.2]
    exact (C.trapezoid_pos hk).1
  · simp only [upper, C.path_aSlot hk.2, C.path_bSlot]
    exact (C.trapezoid_pos hk).2

theorem indexed_side_pos (h : Side C.m a b c) :
    0 < orient (C.path a) (C.path b) (C.path c) := by
  rcases h with h | h | h
  · exact C.indexed_face_pos h
  · rw [orient_cyclic]
    exact C.indexed_face_pos h
  · rw [← orient_cyclic]
    exact C.indexed_face_pos h

theorem path_opposite (hs : a < 2 * C.m) :
    C.path (opposite C.m a) = C.pathOpposite a := by
  unfold opposite pathOpposite
  split
  · exact C.path_bSlot _
  · exact C.path_aSlot (by omega)

theorem indexed_forward (h : Side C.m a (a + 1) c) :
    C.path c = C.pathOpposite a ∧
      ∠ (C.path a) (C.path c) (C.path (a + 1)) ∈ Set.Ioo 0 (π / 2) := by
  have hs : a < 2 * C.m := (used_iff C.side.count_pos).mp ⟨_, _, h.rotate⟩
  rw [h.unique C.side.count_pos (forward_side hs), C.path_opposite hs]
  exact ⟨rfl, (C.path_face ⟨a, hs⟩).2⟩

theorem indexed_closing (h : Side C.m (2 * C.m) 0 c) :
    C.path c = C.B (C.m - 1) ∧ C.ω + ∠ (C.path 0) (C.path c) (C.path (2 * C.m)) < π := by
  rw [h.unique C.side.count_pos (closing_side C.side.count_pos), C.path_bSlot,
    C.path_endpoints.1, C.path_endpoints.2.2]
  exact ⟨rfl, C.prescribed_base_strict_fold⟩

theorem indexed_fold (h : Side C.m a b c) (h' : Side C.m b a d) :
    let θ := ∠ (C.path a) (C.path c) (C.path b) + ∠ (C.path b) (C.path d) (C.path a)
    θ ≤ π ∧ (θ = π ↔ a + b + 1 = 2 * C.m) := by
  dsimp only
  wlog hab : a < b generalizing a b c d
  · rw [add_comm (∠ _ _ _), add_comm a b]
    exact this h' h (lt_of_le_of_ne (le_of_not_gt hab) (h.ne C.side.count_pos).symm)
  obtain ⟨k, hk, hr | hd⟩ := interior_cases C.side.count_pos h h' hab
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    rw [C.path_aSlot hk.2.le, C.path_bSlot, C.path_aSlot hk.2, C.path_bSlot,
      EuclideanGeometry.angle_comm (C.B k)]
    have ht := C.prescribed_row_strict_fold hk
    refine ⟨ht.le, iff_of_false ht.ne ?_⟩
    unfold aSlot bSlot
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
    rw [C.path_aSlot hk.2, C.path_bSlot, C.path_bSlot, C.path_aSlot hk.2.le,
      EuclideanGeometry.angle_comm (C.A (k + 1)), add_comm (∠ _ _ _), (C.diagonal_ties hk).1]
    refine ⟨le_rfl, iff_of_true rfl ?_⟩
    unfold aSlot bSlot
    have := hk.2
    omega

end StraightCap
end DelaunayDirect.DelaunayCompletion
