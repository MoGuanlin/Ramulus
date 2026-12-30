module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunGluing
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

namespace RunGluing

variable {r : Fin (n + 1) → ℕ}

theorem cut_pos (hf : 0 < r 0) {a : Fin (n + 2)} (ha : 0 < a) : 0 < cut r a := by
  have h := (cut_step_lt_iff r 0).mpr hf
  rw [Fin.castSucc_zero, cut_zero] at h
  exact h.trans_le (monotone_cut r (Fin.castSucc_lt_iff_succ_le.mp ha))

theorem cut_lt_last (hl : 0 < r (Fin.last n)) {a : Fin (n + 2)}
    (ha : a < Fin.last _) : cut r a < Fin.last _ := by
  have h := (cut_step_lt_iff r (Fin.last n)).mpr hl
  rw [Fin.succ_last, cut_last] at h
  exact (monotone_cut r (Fin.le_castSucc_iff.mpr ha)).trans_lt h

theorem total_pos (hf : 0 < r 0) : 0 < ∑ i, r i := by
  have h := cut_pos hf (Fin.succ_pos (Fin.last n))
  rw [Fin.succ_last, cut_last] at h
  exact h

end RunGluing

structure BoundaryLists (n : ℕ) where
  lowerSteps : Fin (n + 1) → ℕ
  upperSteps : Fin (n + 1) → ℕ
  first : 0 < lowerSteps 0 ∧ 0 < upperSteps 0
  last : 0 < lowerSteps (Fin.last n) ∧ 0 < upperSteps (Fin.last n)
  advance : ∀ i, 0 < lowerSteps i ∨ 0 < upperSteps i

namespace BoundaryLists

open RunGluing

variable (B : BoundaryLists n)

abbrev L := ∑ i, B.lowerSteps i
abbrev U := ∑ i, B.upperSteps i

theorem L_pos : 0 < B.L := total_pos B.first.1

theorem U_pos : 0 < B.U := total_pos B.first.2

abbrev Vertex := Fin (B.L + B.U)

instance instNeZeroSize : NeZero (B.L + B.U) := NeZero.of_pos (Nat.add_pos_left B.L_pos _)

def lower (x : Fin (B.L + 1)) : B.Vertex :=
  x.castLE (Nat.succ_le_of_lt (Nat.lt_add_of_pos_right B.U_pos))

def upper (y : Fin (B.U + 1)) : B.Vertex :=
  -y.castLE (Nat.succ_le_of_lt (Nat.lt_add_of_pos_left B.L_pos))

def source : B.Vertex := 0

def target : B.Vertex := B.lower (Fin.last _)

@[simp] theorem val_lower (x : Fin (B.L + 1)) : (B.lower x).val = x.val := rfl

theorem val_upper (y : Fin (B.U + 1)) :
    (B.upper y).val = if y = 0 then 0 else B.L + B.U - y.val := by
  rw [upper, Fin.val_neg]
  simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero]

@[simp] theorem val_source : B.source.val = 0 := rfl

@[simp] theorem val_target : B.target.val = B.L := rfl

theorem source_lt_target : B.source < B.target := B.L_pos

@[simp] theorem lower_zero : B.lower 0 = B.source := Fin.ext rfl

@[simp] theorem lower_last : B.lower (Fin.last _) = B.target := rfl

@[simp] theorem upper_zero : B.upper 0 = B.source := by
  ext
  simp [val_upper]

@[simp] theorem upper_last : B.upper (Fin.last _) = B.target := by
  have h : Fin.last B.U ≠ 0 := Fin.val_ne_zero_iff.mp B.U_pos.ne'
  ext
  simp [val_upper, h]

theorem strictMono_lower : StrictMono B.lower := fun _ _ h => h

theorem lower_injective : Function.Injective B.lower := B.strictMono_lower.injective

theorem upper_injective : Function.Injective B.upper :=
  neg_injective.comp (Fin.castLE_injective _)

theorem upper_lt_upper {x y : Fin (B.U + 1)} (hx : 0 < x) (h : x < y) :
    B.upper y < B.upper x := by
  rw [Fin.lt_def, val_upper, val_upper, ite_eq_right (hx.trans h).ne', ite_eq_right hx.ne']
  omega

private theorem castLE_step {k m : ℕ} [NeZero m] (h : k + 1 ≤ m) (x : Fin k) :
    x.succ.castLE h = x.castSucc.castLE h + 1 :=
  Fin.ext (Fin.val_add_one_of_lt' (i := x.castSucc.castLE h) (x.succ.isLt.trans_le h)).symm

theorem lower_step (x : Fin B.L) : B.lower x.succ = B.lower x.castSucc + 1 :=
  castLE_step _ x

theorem upper_step (y : Fin B.U) : B.upper y.succ + 1 = B.upper y.castSucc := by
  rw [upper, upper, castLE_step, neg_add, neg_add_cancel_right]

theorem lower_castSucc (x : Fin B.L) : B.lower x.castSucc = Fin.castAdd B.U x := rfl

theorem upper_succ (y : Fin B.U) : B.upper y.succ = Fin.natAdd B.L y.rev := by
  apply Fin.ext
  rw [val_upper, ite_eq_right y.succ_ne_zero, Fin.val_succ, Fin.val_natAdd, Fin.val_rev]
  omega

theorem vertices (z : B.Vertex) : z ∈ Set.range B.lower ∨ z ∈ Set.range B.upper := by
  refine Fin.addCases (fun x => Or.inl ⟨x.castSucc, B.lower_castSucc x⟩) (fun y => ?_) z
  exact Or.inr ⟨y.rev.succ, by rw [upper_succ, Fin.rev_rev]⟩

theorem meet_iff (x : Fin (B.L + 1)) (y : Fin (B.U + 1)) :
    B.lower x = B.upper y ↔ (x = 0 ∧ y = 0) ∨ (x = Fin.last _ ∧ y = Fin.last _) := by
  have := B.U_pos
  rw [Fin.ext_iff, val_lower, val_upper]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split <;> omega

def cutPair (a : Fin (n + 2)) : Fin (B.L + 1) × Fin (B.U + 1) :=
  (cut B.lowerSteps a, cut B.upperSteps a)

theorem strictMono_cutPair : StrictMono B.cutPair := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rcases B.advance i with hl | hu
  · exact Prod.mk_lt_mk_of_lt_of_le ((cut_step_lt_iff _ i).mpr hl)
      (monotone_cut _ i.castSucc_lt_succ.le)
  · exact Prod.mk_lt_mk_of_le_of_lt (monotone_cut _ i.castSucc_lt_succ.le)
      ((cut_step_lt_iff _ i).mpr hu)

theorem cut_order {a b : Fin (n + 2)} (h : a < b) :
    (B.cutPair a).1 ≤ (B.cutPair b).1 ∧ (B.cutPair a).2 ≤ (B.cutPair b).2 ∧
      ((B.cutPair a).1 < (B.cutPair b).1 ∨ (B.cutPair a).2 < (B.cutPair b).2) := by
  have hab := B.strictMono_cutPair h
  refine ⟨hab.le.1, hab.le.2, ?_⟩
  exact (Prod.lt_iff.mp hab).imp And.left And.right

def lowerCut (a : Fin (n + 2)) : B.Vertex := B.lower (cut B.lowerSteps a)

def upperCut (a : Fin (n + 2)) : B.Vertex := B.upper (cut B.upperSteps a)

@[simp] theorem lowerCut_zero : B.lowerCut 0 = B.source := by simp [lowerCut]

@[simp] theorem upperCut_zero : B.upperCut 0 = B.source := by simp [upperCut]

@[simp] theorem lowerCut_last : B.lowerCut (Fin.last _) = B.target := by simp [lowerCut]

@[simp] theorem upperCut_last : B.upperCut (Fin.last _) = B.target := by simp [upperCut]

theorem internal_order {a : Fin (n + 2)} (ha : 0 < a) (ha' : a < Fin.last _) :
    B.source < B.lowerCut a ∧ B.lowerCut a < B.target ∧ B.target < B.upperCut a := by
  refine ⟨B.strictMono_lower (cut_pos B.first.1 ha),
    B.strictMono_lower (cut_lt_last B.last.1 ha'), ?_⟩
  rw [← B.upper_last]
  exact B.upper_lt_upper (cut_pos B.first.2 ha) (cut_lt_last B.last.2 ha')

theorem cut_eq_iff (a b : Fin (n + 2)) :
    B.lowerCut a = B.lowerCut b ∧ B.upperCut a = B.upperCut b ↔ a = b := by
  rw [lowerCut, lowerCut, upperCut, upperCut, B.lower_injective.eq_iff,
    B.upper_injective.eq_iff, ← Prod.mk.injEq]
  exact B.strictMono_cutPair.injective.eq_iff

variable {α : Type*} (f : Fin (B.L + 1) → α) (g : Fin (B.U + 1) → α)

def glue : B.Vertex → α :=
  Fin.append (m := B.L) (n := B.U) (fun i => f i.castSucc) (fun j => g j.rev.succ)

theorem glue_lower_of_ne_last {x : Fin (B.L + 1)} (hx : x ≠ Fin.last _) :
    B.glue f g (B.lower x) = f x := by
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
  rw [glue, lower_castSucc, Fin.append_left]

theorem glue_upper_of_ne_zero {y : Fin (B.U + 1)} (hy : y ≠ 0) :
    B.glue f g (B.upper y) = g y := by
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hy
  rw [glue, upper_succ, Fin.append_right, Fin.rev_rev]

theorem glue_lower (ht : f (Fin.last _) = g (Fin.last _)) (x : Fin (B.L + 1)) :
    B.glue f g (B.lower x) = f x := by
  rcases eq_or_ne x (Fin.last _) with rfl | h
  · have h : Fin.last B.U ≠ 0 := Fin.val_ne_zero_iff.mp B.U_pos.ne'
    rw [lower_last, ← upper_last, B.glue_upper_of_ne_zero f g h, ht]
  · exact B.glue_lower_of_ne_last f g h

theorem glue_upper (hs : f 0 = g 0) (y : Fin (B.U + 1)) :
    B.glue f g (B.upper y) = g y := by
  rcases eq_or_ne y 0 with rfl | h
  · have h : (0 : Fin (B.L + 1)) ≠ Fin.last _ := Fin.lt_last_iff_ne_last.mp B.L_pos
    rw [upper_zero, ← lower_zero, B.glue_lower_of_ne_last f g h, hs]
  · exact B.glue_upper_of_ne_zero f g h

theorem agree_iff_existsUnique :
    f 0 = g 0 ∧ f (Fin.last _) = g (Fin.last _) ↔
      ∃! v : B.Vertex → α, (∀ x, v (B.lower x) = f x) ∧ (∀ y, v (B.upper y) = g y) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨B.glue f g, ⟨B.glue_lower f g ht, B.glue_upper f g hs⟩, ?_⟩
    rintro v ⟨hl, hu⟩
    funext z
    rcases B.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hl, B.glue_lower f g ht]
    · rw [hu, B.glue_upper f g hs]
  · rintro ⟨v, ⟨hl, hu⟩, _⟩
    constructor <;> rw [← hl, ← hu] <;> simp

theorem compatible_runs_iff_existsUnique
    (l : ∀ i, Fin (B.lowerSteps i + 1) → α) (u : ∀ i, Fin (B.upperSteps i + 1) → α) :
    Compatible B.lowerSteps l ∧ Compatible B.upperSteps u ∧
      l 0 0 = u 0 0 ∧ l (Fin.last n) (Fin.last _) = u (Fin.last n) (Fin.last _) ↔
      ∃! v : B.Vertex → α,
        (∀ i x, v (B.lower (index B.lowerSteps i x)) = l i x) ∧
        (∀ i y, v (B.upper (index B.upperSteps i y)) = u i y) := by
  constructor
  · rintro ⟨hl, hu, hs, ht⟩
    obtain ⟨p, hp, hp'⟩ := (compatible_iff_existsUnique (Nat.succ_pos n)).mp hl
    obtain ⟨q, hq, hq'⟩ := (compatible_iff_existsUnique (Nat.succ_pos n)).mp hu
    have hs' := (hp 0 0).trans (hs.trans (hq 0 0).symm)
    have ht' := (hp (Fin.last n) (Fin.last _)).trans
      (ht.trans (hq (Fin.last n) (Fin.last _)).symm)
    simp only [index_zero, Fin.castSucc_zero, cut_zero] at hs'
    simp only [index_last, Fin.succ_last, cut_last] at ht'
    obtain ⟨v, ⟨vl, vu⟩, hv⟩ := (B.agree_iff_existsUnique p q).mp ⟨hs', ht'⟩
    refine ⟨v, ⟨fun i x => (vl _).trans (hp i x), fun i y => (vu _).trans (hq i y)⟩, ?_⟩
    rintro w ⟨wl, wu⟩
    exact hv w ⟨congrFun (hp' (w ∘ B.lower) wl), congrFun (hq' (w ∘ B.upper) wu)⟩
  · rintro ⟨v, ⟨vl, vu⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [← vl, ← vl, index_join _ hij]
    · intro i j hij
      rw [← vu, ← vu, index_join _ hij]
    · rw [← vl, ← vu]
      simp
    · rw [← vl, ← vu]
      simp

end BoundaryLists

end DelaunayDirect.SaturatedPrice
