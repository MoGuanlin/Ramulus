module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ShortChords
import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open Set

variable {b n m : ℕ} (C : Core b n) {r s : Fin (n + 1)} {p q : Mark n} {D : ℝ}

theorem endpoint_eq_of_birth_le (hrs : r ≤ s) (a : Bool)
    (hb : birth (C.endpoint s a) ≤ r.val) : C.endpoint s a = C.endpoint r a := by
  induction s using Fin.induction with
  | zero => rw [le_antisymm hrs (Fin.zero_le _)]
  | succ i ih =>
    rcases Fin.succ_le_or_le_castSucc r i with h | h
    · rw [le_antisymm hrs h]
    rw [endpoint_succ] at hb ⊢
    split_ifs at hb ⊢
    · exact (Nat.not_succ_le_self i.val (hb.trans h)).elim
    · exact ih h hb

def InPrefix (r : Fin (n + 1)) : Mark n → Prop
  | .inl v => birth v ≤ r.val
  | .inr (j, _) => j ≤ r

def InSuffix (r : Fin (n + 1)) : Mark n → Prop
  | .inl v => r.val < birth v ∨ ∃ a, C.endpoint r a = v
  | .inr (j, _) => r ≤ j

theorem inPrefix_or_inSuffix (r : Fin (n + 1)) (p : Mark n) :
    InPrefix r p ∨ C.InSuffix r p := by
  rcases p with v | ⟨j, z⟩
  · exact (le_or_gt (birth v) r.val).imp_right Or.inl
  · exact le_total j r

theorem inPrefix_mark (hs : s ≤ r) (z : unitInterval) : InPrefix r (C.mark s z) := by
  unfold mark
  split_ifs
  · exact (C.birth_endpoint_le s false).trans hs
  · exact (C.birth_endpoint_le s true).trans hs
  · exact hs

theorem inSuffix_mark (hs : r ≤ s) (z : unitInterval) : C.InSuffix r (C.mark s z) := by
  have he (a : Bool) : C.InSuffix r (.inl (C.endpoint s a)) := by
    rcases lt_or_ge r.val (birth (C.endpoint s a)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a, (C.endpoint_eq_of_birth_le hs a h).symm⟩
  unfold mark
  split_ifs
  · exact he false
  · exact he true
  · exact hs

theorem mark_interior (r : Fin (n + 1)) (z : Ioo (0 : ℝ) 1) :
    C.mark r ⟨z, Ioo_subset_Icc_self z.property⟩ = .inr (r, z) := by
  simp [mark, z.property.1.ne', z.property.2.ne]

theorem inPrefix_and_inSuffix_iff :
    InPrefix r p ∧ C.InSuffix r p ↔ ∃ z, C.mark r z = p := by
  constructor
  · rcases p with v | ⟨j, z⟩
    · rintro ⟨hp, h | ⟨a, rfl⟩⟩
      · exact (h.not_ge hp).elim
      · cases a
        · exact ⟨0, C.mark_zero r⟩
        · exact ⟨1, C.mark_one r⟩
    · rintro ⟨hl, hr⟩
      obtain rfl : j = r := le_antisymm hl hr
      exact ⟨_, C.mark_interior _ z⟩
  · rintro ⟨z, rfl⟩
    exact ⟨C.inPrefix_mark le_rfl z, C.inSuffix_mark le_rfl z⟩

def SameHalf (r : Fin (n + 1)) (p q : Mark n) : Prop :=
  (InPrefix r p ∧ InPrefix r q) ∨ (C.InSuffix r p ∧ C.InSuffix r q)

theorem SameHalf.symm {C : Core b n} (h : C.SameHalf r p q) : C.SameHalf r q p :=
  h.imp And.symm And.symm

theorem not_sameHalf (hp : ¬ C.InSuffix r p) (hq : ¬ InPrefix r q) : ¬ C.SameHalf r p q :=
  fun h => h.elim (fun a => hq a.2) (fun a => hp a.1)

theorem leg_sameHalf (r : Fin (n + 1)) (h : C.Leg p q D) : C.SameHalf r p q := by
  cases h with
  | along j z w =>
    rcases le_total j r with hj | hj
    · exact Or.inl ⟨C.inPrefix_mark hj z, C.inPrefix_mark hj w⟩
    · exact Or.inr ⟨C.inSuffix_mark hj z, C.inSuffix_mark hj w⟩
  | across i z w =>
    rcases Fin.succ_le_or_le_castSucc r i with hi | hi
    · exact Or.inl ⟨C.inPrefix_mark (i.castSucc_le_succ.trans hi) z, C.inPrefix_mark hi w⟩
    · exact Or.inr ⟨C.inSuffix_mark hi z, C.inSuffix_mark (hi.trans i.castSucc_le_succ) w⟩

def HingeSplit (r : Fin (n + 1)) (p q : Mark n) (D : ℝ) : Prop :=
  ∃ (z : Ioo (0 : ℝ) 1) (d e : ℝ), ¬ C.wall (.inr (r, z)) (.inr (r, z)) ∧
    C.faces.Route C.wall p (.inr (r, z)) d ∧
    C.faces.Route C.wall (.inr (r, z)) q e ∧ d + e = D

private theorem junction_on_hinge {u : Mark n} (sep : ¬ C.SameHalf r p q)
    (hl : C.SameHalf r p u) (hr : C.SameHalf r u q) (hw : ¬ C.wall u u) :
    ∃ z : Ioo (0 : ℝ) 1, u = .inr (r, z) := by
  have both : InPrefix r u ∧ C.InSuffix r u := by
    rcases hl with ⟨hp, hu⟩ | ⟨hp, hu⟩ <;> rcases hr with ⟨hv, hq⟩ | ⟨hv, hq⟩
    · exact (sep (Or.inl ⟨hp, hq⟩)).elim
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
    · exact (sep (Or.inr ⟨hp, hq⟩)).elim
  rcases u with v | ⟨j, z⟩
  · exact (hw (Or.inl (Or.inl rfl))).elim
  · obtain rfl : j = r := le_antisymm both.1 both.2
    exact ⟨z, rfl⟩

theorem split_at_hinge (path : C.faces.Route C.wall p q D) (sep : ¬ C.SameHalf r p q) :
    C.HingeSplit r p q D := by
  induction path with
  | refl x =>
    exact (sep ((C.inPrefix_or_inSuffix r x).imp (fun h => ⟨h, h⟩) (fun h => ⟨h, h⟩))).elim
  | single h _ => exact (sep (C.leg_sameHalf r h)).elim
  | symm _ ih =>
    obtain ⟨z, d, e, hw, hl, hr, he⟩ := ih (fun h => sep h.symm)
    exact ⟨z, e, d, hw, hr.symm, hl.symm, (add_comm _ _).trans he⟩
  | @join x u y a c left right hw ih ik =>
    by_cases hl : C.SameHalf r x u
    · by_cases hr : C.SameHalf r u y
      · obtain ⟨z, rfl⟩ := C.junction_on_hinge sep hl hr hw
        exact ⟨z, a, c, hw, left, right, rfl⟩
      · obtain ⟨z, d, e, hz, h₁, h₂, rfl⟩ := ik hr
        exact ⟨z, a + d, e, hz, left.join h₁ hw, h₂, add_assoc _ _ _⟩
    · obtain ⟨z, d, e, hz, h₁, h₂, rfl⟩ := ih hl
      exact ⟨z, d, e + c, hz, h₁, h₂.join right hw, (add_assoc _ _ _).symm⟩

structure OrderedCrossings (S : Finset (Fin (n + 1))) (p q : Mark n) (D : ℝ) where
  fraction : Fin (n + 1) → Ioo (0 : ℝ) 1
  time : Fin (n + 1) → ℝ
  clear : ∀ r ∈ S, ¬ C.wall (.inr (r, fraction r)) (.inr (r, fraction r))
  initial : ∀ r ∈ S, C.faces.Route C.wall p (.inr (r, fraction r)) (time r)
  terminal : ∀ r ∈ S, C.faces.Route C.wall (.inr (r, fraction r)) q (D - time r)
  between : ∀ r ∈ S, ∀ s ∈ S, r < s →
    C.faces.Route C.wall (.inr (r, fraction r)) (.inr (s, fraction s)) (time s - time r)

variable {S : Finset (Fin (n + 1))}

theorem ordered_crossings (path : C.faces.Route C.wall p q D)
    (sep : ∀ r ∈ S, ¬ C.InSuffix r p ∧ ¬ InPrefix r q) :
    Nonempty (C.OrderedCrossings S p q D) := by
  induction S using Finset.induction_on_max generalizing q D with
  | empty =>
    refine ⟨⟨fun _ => ⟨1 / 2, by norm_num⟩, fun _ => 0, ?_, ?_, ?_, ?_⟩⟩ <;> simp
  | insert r S hmax ih =>
    have h := sep r (Finset.mem_insert_self _ _)
    obtain ⟨z, d, e, hw, hl, hr, rfl⟩ := C.split_at_hinge path (C.not_sameHalf h.1 h.2)
    obtain ⟨A⟩ := ih hl fun i hi =>
      ⟨(sep i (Finset.mem_insert_of_mem hi)).1, (hmax i hi).not_ge⟩
    refine ⟨⟨Function.update A.fraction r z, Function.update A.time r d, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [Function.update_self] using hw
      · simpa only [Function.update_of_ne (hmax i hi).ne] using A.clear i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [Function.update_self] using hl
      · simpa only [Function.update_of_ne (hmax i hi).ne] using A.initial i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [Function.update_self, add_sub_cancel_left] using hr
      · rw [Function.update_of_ne (hmax i hi).ne, Function.update_of_ne (hmax i hi).ne,
          add_sub_right_comm]
        exact (A.terminal i hi).join hr hw
    · intro i hi j hj hij
      have hjr : j ≤ r := (Finset.mem_insert.mp hj).elim Eq.le (fun h => (hmax j h).le)
      have hir := hij.trans_le hjr
      have hi' := (Finset.mem_insert.mp hi).resolve_left hir.ne
      rw [Function.update_of_ne hir.ne, Function.update_of_ne hir.ne]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using A.terminal i hi'
      · simpa only [Function.update_of_ne (hmax j hj).ne] using A.between i hi' j hj hij

theorem not_inSuffix_moving {i : Fin n} (hi : i.succ ≤ r) :
    ¬ C.InSuffix r (.inl (C.moving i)) := by
  rintro (h | ⟨a, ha⟩)
  · exact h.not_ge ((C.birth_moving_lt i).le.trans hi)
  have he : a = C.move i := by simpa only [side_endpoint, side_moving] using congrArg C.side ha
  subst a
  have hb := C.birth_endpoint_mono (C.move i) hi
  dsimp only at hb
  rw [endpoint_move, ha] at hb
  exact (C.birth_moving_lt i).not_ge hb

namespace BoundaryArc

variable {C} {x y : Vertex n} (B : C.BoundaryArc x y (m + 1))

def hinges : Finset (Fin (n + 1)) :=
  Finset.Icc (B.step 0).succ (B.step (Fin.last m)).castSucc

theorem hinges_nonempty_iff : B.hinges.Nonempty ↔ 0 < m := by
  rw [hinges, Finset.nonempty_Icc, Fin.succ_le_castSucc_iff, B.step_strictMono.lt_iff_lt]
  exact Iff.rfl

theorem castSucc_mem_hinges_iff (k : Fin n) :
    k.castSucc ∈ B.hinges ↔ k ∈ Finset.Ioc (B.step 0) (B.step (Fin.last m)) := by
  rw [hinges, Finset.mem_Icc, Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff,
    Finset.mem_Ioc]

theorem succ_mem_hinges_iff (k : Fin n) :
    k.succ ∈ B.hinges ↔ k ∈ Finset.Ico (B.step 0) (B.step (Fin.last m)) := by
  rw [hinges, Finset.mem_Icc, Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff, Finset.mem_Ico]

theorem moving_first : C.moving (B.step 0) = x := (B.old 0).symm.trans B.start

theorem fresh_last : (.inr (B.step (Fin.last m)) : Vertex n) = y :=
  (B.fresh (Fin.last m)).symm.trans B.finish

theorem separated (hr : r ∈ B.hinges) : ¬ C.InSuffix r (.inl x) ∧ ¬ InPrefix r (.inl y) := by
  obtain ⟨hi, hj⟩ := Finset.mem_Icc.mp hr
  have hl := C.not_inSuffix_moving hi
  have hu : ¬ InPrefix r (.inl (.inr (B.step (Fin.last m)))) :=
    (Nat.lt_succ_of_le hj).not_ge
  simpa only [B.moving_first, B.fresh_last] using And.intro hl hu

theorem ordered_crossings (path : C.faces.Route C.wall (.inl x) (.inl y) D) :
    Nonempty (C.OrderedCrossings B.hinges (.inl x) (.inl y) D) :=
  C.ordered_crossings path fun _ hr => B.separated hr

end BoundaryArc

end DelaunayDirect.WeakPrice.UnitPolygon.Core
