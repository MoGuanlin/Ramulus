module

public import DelaunayDirect.WeakPrice.Equivalence.PolygonDiagonal
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.TerminalRefinement

open Real Set

variable {n : ℕ}

structure PolygonSplit (n : ℕ) where
  i : Fin (n + 1)
  j : Fin (n + 1)
  skip : i.val + 1 < j.val
  wrap : j.val < i.val + n

namespace PolygonSplit

variable (s : PolygonSplit n)

def span : ℕ := s.j.val - s.i.val

theorem i_lt_j : s.i < s.j := Nat.lt_trans (Nat.lt_succ_self _) s.skip

theorem i_add_span : s.i.val + s.span = s.j.val := Nat.add_sub_of_le s.i_lt_j.le

theorem span_bounds : 2 ≤ s.span ∧ s.span < n := by
  have hl := s.skip
  have hr := s.wrap
  unfold span
  omega

theorem sizes : (3 ≤ s.span + 1 ∧ s.span + 1 ≤ n) ∧
    (3 ≤ n - s.span + 2 ∧ n - s.span + 2 ≤ n) := by
  have := s.span_bounds
  omega

def inside (k : Fin (s.span + 1)) : Fin (n + 1) :=
  ⟨s.i.val + k.val, by have := s.i_add_span; omega⟩

def outside (k : Fin (n - s.span + 2)) : Fin (n + 1) :=
  ⟨if k.val ≤ s.i.val then k.val else k.val + (s.span - 1), by
    have := s.span_bounds
    split <;> omega⟩

theorem strictMono_inside : StrictMono s.inside := by
  intro a b hab
  exact Nat.add_lt_add_left hab _

theorem strictMono_outside : StrictMono s.outside := by
  intro a b hab
  simp only [Fin.lt_def, outside]
  split_ifs <;> omega

theorem mem_range_inside (k : Fin (n + 1)) : k ∈ range s.inside ↔ k ∈ Icc s.i s.j := by
  have := s.i_add_span
  constructor
  · rintro ⟨a, rfl⟩
    simp only [mem_Icc, Fin.le_def, inside]
    omega
  · rintro ⟨hi, hj⟩
    refine ⟨⟨k.val - s.i.val, by omega⟩, ?_⟩
    exact Fin.ext (Nat.add_sub_of_le hi)

theorem mem_range_outside (k : Fin (n + 1)) :
    k ∈ range s.outside ↔ k ≤ s.i ∨ s.j ≤ k := by
  have he := s.i_add_span
  have hb := s.span_bounds
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Fin.le_def, outside]
    split <;> omega
  · rintro (hk | hk)
    · refine ⟨⟨k.val, by omega⟩, Fin.ext ?_⟩
      exact ite_eq_left hk
    · refine ⟨⟨k.val - (s.span - 1), by omega⟩, Fin.ext ?_⟩
      simp only [outside, Fin.val_mk]
      split <;> omega

abbrev insideCut : Fin (s.span + 1) := Fin.last s.span

def outsideCut : Fin (n - s.span + 2) :=
  ⟨s.i.val, by have := s.i_add_span; omega⟩

theorem outsideCut_lt_last : s.outsideCut < Fin.last (n - s.span + 1) := by
  change s.i.val < n - s.span + 1
  have := s.i_add_span
  omega

@[simp] theorem inside_cut : s.inside s.insideCut = s.j := Fin.ext s.i_add_span

@[simp] theorem inside_zero : s.inside 0 = s.i := rfl

@[simp] theorem inside_cut_add_one : s.inside (s.insideCut + 1) = s.i := by
  rw [insideCut, Fin.last_add_one, inside_zero]

@[simp] theorem outside_cut : s.outside s.outsideCut = s.i :=
  Fin.ext (ite_eq_left le_rfl)

@[simp] theorem outside_cut_add_one : s.outside (s.outsideCut + 1) = s.j := by
  apply Fin.ext
  rw [outside, Fin.val_mk, Fin.val_add_one_of_lt s.outsideCut_lt_last]
  have he := s.i_add_span
  have hb := s.span_bounds
  rw [ite_eq_right (show ¬ s.outsideCut.val + 1 ≤ s.i.val from Nat.not_succ_le_self _)]
  change s.i.val + 1 + (s.span - 1) = s.j.val
  omega

@[simp] theorem outside_zero : s.outside 0 = 0 := by
  simp [outside]

@[simp] theorem outside_last : s.outside (Fin.last (n - s.span + 1)) = Fin.last n := by
  have he := s.i_add_span
  have hb := s.span_bounds
  simp only [Fin.ext_iff, outside, Fin.val_last]
  split <;> omega

theorem inside_add_one {a : Fin (s.span + 1)} (ha : a ≠ s.insideCut) :
    s.inside (a + 1) = s.inside a + 1 := by
  have hl := Fin.lt_last_iff_ne_last.mpr ha
  have hlt := (s.strictMono_inside hl).trans_le (Fin.le_last _)
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hlt]
  simp only [inside, Fin.val_mk, Fin.val_add_one_of_lt hl, Nat.add_assoc]

theorem outside_add_one {a : Fin (n - s.span + 2)} (ha : a ≠ s.outsideCut) :
    s.outside (a + 1) = s.outside a + 1 := by
  by_cases hl : a = Fin.last (n - s.span + 1)
  · rw [hl, Fin.last_add_one, outside_zero, outside_last, Fin.last_add_one]
  have hlt := Fin.lt_last_iff_ne_last.mpr hl
  have hv := s.strictMono_outside hlt
  rw [outside_last] at hv
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hv]
  simp only [ne_eq, Fin.ext_iff, outsideCut] at ha
  simp only [outside, Fin.val_add_one_of_lt hlt]
  split_ifs <;> omega

private theorem exists_ne_iff {m : ℕ} {f : Fin m → Fin (n + 1)} (hf : StrictMono f)
    (a : Fin m) (k : Fin (n + 1)) :
    (∃ b, b ≠ a ∧ f b = k) ↔ k ∈ range f ∧ k ≠ f a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, hf.injective.ne hb⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    exact ⟨b, fun h => hb (congrArg f h), rfl⟩

theorem inside_side_iff (k : Fin (n + 1)) :
    (∃ a, a ≠ s.insideCut ∧ s.inside a = k) ↔ k ∈ Ico s.i s.j := by
  rw [exists_ne_iff s.strictMono_inside, s.mem_range_inside, s.inside_cut,
    mem_Icc, mem_Ico, and_assoc, lt_iff_le_and_ne]

theorem outside_side_iff (k : Fin (n + 1)) :
    (∃ a, a ≠ s.outsideCut ∧ s.outside a = k) ↔ k ∉ Ico s.i s.j := by
  rw [exists_ne_iff s.strictMono_outside, s.mem_range_outside, s.outside_cut, mem_Ico]
  have := s.i_lt_j
  omega

theorem side_cases (k : Fin (n + 1)) :
    (∃ a, a ≠ s.insideCut ∧ s.inside a = k) ∨
    (∃ a, a ≠ s.outsideCut ∧ s.outside a = k) := by
  rw [s.inside_side_iff, s.outside_side_iff]
  exact em _

end PolygonSplit

theorem gap_comp_of_add_one {m : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) {a : Fin (m + 1)} (ha : f (a + 1) = f a + 1)
    (θ : Fin (n + 1) → ℝ) : gap (θ ∘ f) a = gap θ (f a) := by
  have hl : a = Fin.last m ↔ f a = Fin.last n := by
    apply not_iff_not.mp
    change a ≠ Fin.last m ↔ f a ≠ Fin.last n
    rw [← Fin.lt_last_iff_ne_last, ← Fin.lt_add_one_iff,
      ← Fin.lt_last_iff_ne_last, ← Fin.lt_add_one_iff, ← ha, hf.lt_iff_lt]
  simp only [gap, Function.comp_apply, ha, hl]
  split
  next h =>
    rw [h, Fin.last_add_one, hl.mpr h, Fin.last_add_one] at ha
    rw [ha]
  · rfl

namespace PolygonSplit

variable (s : PolygonSplit n) {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}

theorem ordered_inside (hθ : Ordered θ) : Ordered (θ ∘ s.inside) :=
  hθ.subpolygon s.strictMono_inside

theorem ordered_outside (hθ : Ordered θ) : Ordered (θ ∘ s.outside) :=
  hθ.subpolygon s.strictMono_outside

theorem oppositeAngle_cut (θ : Fin (n + 1) → ℝ) :
    oppositeAngle (θ ∘ s.inside) s.insideCut +
      oppositeAngle (θ ∘ s.outside) s.outsideCut = π := by
  rw [oppositeAngle, oppositeAngle, gap, gap, ite_eq_left rfl,
    ite_eq_right s.outsideCut_lt_last.ne]
  simp only [Function.comp_apply, inside_zero, inside_cut, outside_cut_add_one, outside_cut]
  ring

theorem sideBounds_iff (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) :
    SideBounds ρ (θ ∘ s.inside) (h ∘ s.inside) ∧
      SideBounds ρ (θ ∘ s.outside) (h ∘ s.outside) ↔
    SideBounds ρ θ h ∧ |h s.j - h s.i| ≤ dist (circleMap c ρ (θ s.i)) (circleMap c ρ (θ s.j)) := by
  have hb := s.span_bounds
  have : NeZero n := ⟨by omega⟩
  have : NeZero s.span := ⟨by omega⟩
  rw [(s.ordered_inside hθ).sideBounds_iff c hρ, (s.ordered_outside hθ).sideBounds_iff c hρ,
    hθ.sideBounds_iff c hρ]
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨hi, ho⟩
    refine ⟨fun k => ?_, ?_⟩
    · rcases s.side_cases k with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [← s.inside_add_one ha]
        exact hi a
      · rw [← s.outside_add_one ha]
        exact ho a
    · simpa only [outside_cut, outside_cut_add_one] using ho s.outsideCut
  · rintro ⟨hh, hc⟩
    constructor
    · intro a
      by_cases ha : a = s.insideCut
      · rw [ha, inside_cut_add_one, inside_cut, abs_sub_comm, dist_comm]
        exact hc
      rw [s.inside_add_one ha]
      exact hh _
    · intro a
      by_cases ha : a = s.outsideCut
      · rw [ha, outside_cut_add_one, outside_cut]
        exact hc
      rw [s.outside_add_one ha]
      exact hh _

end PolygonSplit

theorem Ordered.exists_strict_polygon_split {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}
    (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h) (hn : 4 ≤ n + 1) :
    let v k := circleMap c ρ (θ k)
    ∃ s : PolygonSplit n, |h s.j - h s.i| < dist (v s.i) (v s.j) ∧
      Ordered (θ ∘ s.inside) ∧ Ordered (θ ∘ s.outside) ∧
      SideBounds ρ (θ ∘ s.inside) (h ∘ s.inside) ∧
      SideBounds ρ (θ ∘ s.outside) (h ∘ s.outside) := by
  obtain ⟨i, j, hl, hr, hs⟩ := hθ.exists_strict_polygon_diagonal_lt c hρ hh hn
  let s : PolygonSplit n := ⟨i, j, hl, hr⟩
  exact ⟨s, hs, s.ordered_inside hθ, s.ordered_outside hθ,
    (s.sideBounds_iff hθ c hρ).mpr ⟨hh, hs.le⟩⟩

end DelaunayDirect.TerminalRefinement
