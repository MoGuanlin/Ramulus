module

public import DelaunayDirect.UpperDirect.TerminalUnitTransit
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set AffineMap

namespace TerminalRefinement

def sideDet (A B X : ℂ) : ℝ := transitDet (B - A) (X - A)

theorem sideDet_cycle (A B X : ℂ) : sideDet A B X = sideDet B X A := by
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
  ring

theorem sideDet_swap (A B X : ℂ) : sideDet B A X = -sideDet A B X := by
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
  ring

theorem sideDet_lineMap (A B X Y : ℂ) (t : ℝ) :
    sideDet A B (lineMap X Y t) = (1 - t) * sideDet A B X + t * sideDet A B Y := by
  simp only [sideDet, transitDet, lineMap_apply_module, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem sideDet_eq_zero_of_mem_line {A B X : ℂ} (hx : X ∈ line[ℝ, A, B]) :
    sideDet A B X = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  simp only [sideDet, transitDet, lineMap_apply_module', add_sub_cancel_right,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem sideDet_circleMap (c : ℂ) (ρ a b t : ℝ) :
    sideDet (circleMap c ρ a) (circleMap c ρ b) (circleMap c ρ t) =
      chord ρ (b - a) * chord ρ (t - a) * sin ((t - b) / 2) := by
  have sub (x : ℝ) : circleMap c ρ x - circleMap c ρ a =
      circleMap 0 ρ x - circleMap 0 ρ a := by
    rw [← circleMap_sub_center c, ← circleMap_sub_center c, sub_sub_sub_cancel_right]
  rw [sideDet, sub, sub t, transitDet]
  simp only [Complex.sub_re, Complex.sub_im, circleMap_zero_re, circleMap_zero_im,
    ← mul_sub, cos_sub_cos, sin_sub_sin]
  rw [show (t - b) / 2 = (t + a) / 2 - (b + a) / 2 by ring, sin_sub, chord, chord]
  ring

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ} {i j k : Fin (n + 1)}

def polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) : Set ℂ :=
  convexHull ℝ (range fun j => circleMap c ρ (θ j))

theorem vertex_mem_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    circleMap c ρ (θ j) ∈ polygonHull c ρ θ :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem sideDet_pos_of_lt (hij : i < j) (hjk : j < k) :
    0 < sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) (circleMap c ρ (θ k)) := by
  have hg {a b} (h : a < b) : θ b - θ a ∈ Ioo 0 (2 * π) :=
    ⟨sub_pos.mpr (hθ.1 h), by linarith only [(hθ.angle_mem a).1, (hθ.angle_mem b).2]⟩
  rw [sideDet_circleMap]
  exact mul_pos (mul_pos (chord_pos hρ (hg hij)) (chord_pos hρ (hg (hij.trans hjk))))
    (sin_pos_of_pos_of_lt_pi (half_pos (hg hjk).1) (by linarith only [(hg hjk).2]))

theorem sideDet_pos (hj : j ≠ i) (hj' : j ≠ i + 1) :
    0 < sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) (circleMap c ρ (θ j)) := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [Fin.last_add_one] at hj' ⊢
    rw [sideDet_cycle]
    exact hθ.sideDet_pos_of_lt c hρ ((Fin.zero_le j).lt_of_ne hj'.symm)
      (Fin.lt_last_iff_ne_last.mpr hj)
  have hil := Fin.lt_last_iff_ne_last.mpr hi
  have hnext := Fin.lt_add_one_iff.mpr hil
  rcases lt_or_gt_of_ne hj with hji | hij
  · rw [← sideDet_cycle]
    exact hθ.sideDet_pos_of_lt c hρ hji hnext
  · apply hθ.sideDet_pos_of_lt c hρ hnext
    apply lt_of_le_of_ne _ hj'.symm
    rw [Fin.le_def, Fin.val_add_one_of_lt hil]
    exact hij

theorem sideDet_nonneg (i : Fin (n + 1)) {X : ℂ} (hx : X ∈ polygonHull c ρ θ) :
    0 ≤ sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) X := by
  let v j := circleMap c ρ (θ j)
  apply mem_convexHull_iff.mp hx {Y | 0 ≤ sideDet (v i) (v (i + 1)) Y}
  · rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      exact (sideDet_eq_zero_of_mem_line (left_mem_affineSpan_pair _ _ _)).ge
    by_cases hj' : j = i + 1
    · subst j
      exact (sideDet_eq_zero_of_mem_line (right_mem_affineSpan_pair _ _ _)).ge
    exact (hθ.sideDet_pos c hρ hj hj').le
  · apply convex_iff_segment_subset.mpr
    intro Y hy Z hz
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ofPred_eq, sideDet_lineMap]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hy) (mul_nonneg ht.1 hz)

end Ordered

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

@[ext] structure Separator where
  L : ℂ
  U : ℂ
  u : ℝ
  lower : L.im < 0
  upper : 0 < U.im
  interior : u ∈ Ioo 0 1
  onSide : (u : ℂ) ∈ openSegment ℝ L U

namespace Separator

variable (d : Separator)

theorem height_pos : 0 < d.U.im - d.L.im := sub_pos.mpr (d.lower.trans d.upper)

theorem ne : d.L ≠ d.U := fun h => (d.lower.trans d.upper).ne (congrArg Complex.im h)

def fraction : ℝ := -d.L.im / (d.U.im - d.L.im)

private theorem height_eq_zero {A B : ℂ} {t u : ℝ} (he : lineMap A B t = (u : ℂ)) :
    t * (B.im - A.im) + A.im = 0 := by
  simpa only [lineMap_apply_module', Complex.add_im, Complex.smul_im, Complex.sub_im,
    smul_eq_mul, Complex.ofReal_im] using congrArg Complex.im he

private theorem fraction_spec :
    d.fraction ∈ Ioo 0 1 ∧ lineMap d.L d.U d.fraction = (d.u : ℂ) := by
  have hm := d.onSide
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  have h : t = d.fraction :=
    (eq_div_iff d.height_pos.ne').mpr (eq_neg_of_add_eq_zero_left (height_eq_zero he))
  rw [← h]
  exact ⟨ht, he⟩

theorem fraction_mem : d.fraction ∈ Ioo 0 1 := d.fraction_spec.1

theorem lineMap_fraction : lineMap d.L d.U d.fraction = (d.u : ℂ) := d.fraction_spec.2

theorem lineMap_one_sub_fraction : lineMap d.U d.L (1 - d.fraction) = (d.u : ℂ) := by
  rw [lineMap_apply_one_sub, d.lineMap_fraction]

theorem mem_line : (d.u : ℂ) ∈ line[ℝ, d.L, d.U] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, d.lineMap_fraction⟩

theorem sideDet_axis (x : ℝ) :
    sideDet d.L d.U x = (d.U.im - d.L.im) * (d.u - x) := by
  have h := sideDet_eq_zero_of_mem_line d.mem_line
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at h ⊢
  linarith only [h]

theorem real_mem_line_iff {x : ℝ} : (x : ℂ) ∈ line[ℝ, d.L, d.U] ↔ x = d.u := by
  constructor
  · intro hx
    have h := sideDet_eq_zero_of_mem_line hx
    rw [d.sideDet_axis] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left d.height_pos.ne')).symm
  · rintro rfl
    exact d.mem_line

theorem terminals_notMem :
    (0 : ℂ) ∉ line[ℝ, d.L, d.U] ∧ (1 : ℂ) ∉ line[ℝ, d.L, d.U] := by
  simpa only [Complex.ofReal_zero, Complex.ofReal_one] using
    And.intro (d.real_mem_line_iff.not.mpr d.interior.1.ne)
      (d.real_mem_line_iff.not.mpr d.interior.2.ne')

theorem eq_of_pair {p q : Separator} (h : s(p.L, p.U) = s(q.L, q.U)) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨hl, hu⟩ | ⟨hl, _⟩
  · refine Separator.ext hl hu (q.real_mem_line_iff.mp ?_)
    rw [← hl, ← hu]
    exact p.mem_line
  · exact ((p.lower.trans q.upper).ne (congrArg Complex.im hl)).elim

private theorem heights {A B : ℂ} {u : ℝ} (hm : (u : ℂ) ∈ openSegment ℝ A B)
    (hab : A.im < B.im) : A.im < 0 ∧ 0 < B.im := by
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  have hi := height_eq_zero he
  have hp := sub_pos.mpr hab
  constructor
  · linarith only [hi, mul_pos ht.1 hp]
  · linarith only [hi, mul_lt_of_lt_one_left hp ht.2]

theorem existsUnique_of_crossing {A B : ℂ} {u : ℝ} (hu : u ∈ Ioo 0 1)
    (hm : (u : ℂ) ∈ openSegment ℝ A B) (ht : A.im ≠ B.im) :
    ∃! d : Separator, s(d.L, d.U) = s(A, B) ∧ d.u = u := by
  suffices h : ∃ d : Separator, s(d.L, d.U) = s(A, B) ∧ d.u = u by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp, fun _ hq => eq_of_pair (hq.1.trans hp.1.symm)⟩
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨hl, ha⟩ := heights hm h
    exact ⟨⟨A, B, u, hl, ha, hu, hm⟩, rfl, rfl⟩
  · rw [openSegment_symm] at hm
    obtain ⟨hl, ha⟩ := heights hm h
    exact ⟨⟨B, A, u, hl, ha, hu, hm⟩, Sym2.eq_swap, rfl⟩

variable {n : ℕ}

def IsSide (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop :=
  s(circleMap c ρ (θ i), circleMap c ρ (θ (i + 1))) = s(d.L, d.U)

namespace IsSide

variable {d e : Separator} {c : ℂ} {ρ x : ℝ} {θ : Fin (n + 1) → ℝ}
  {i j : Fin (n + 1)} (hi : d.IsSide c ρ θ i)
include hi

theorem mem_polygonHull : (d.u : ℂ) ∈ polygonHull c ρ θ := by
  apply (convex_convexHull ℝ _).openSegment_subset (vertex_mem_polygonHull c ρ θ i)
    (vertex_mem_polygonHull c ρ θ (i + 1))
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact d.onSide
  · rw [ha, hb, openSegment_symm]
    exact d.onSide

variable (hθ : Ordered θ) (hρ : 0 < ρ)
include hθ hρ

theorem exit_order (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : x < d.u) :
    circleMap c ρ (θ i) = d.L ∧ circleMap c ρ (θ (i + 1)) = d.U := by
  rcases Sym2.eq_iff.mp hi with h | ⟨ha, hb⟩
  · exact h
  · have h := hθ.sideDet_nonneg c hρ i hx
    rw [ha, hb, sideDet_swap, d.sideDet_axis, neg_nonneg] at h
    exact ((mul_pos d.height_pos (sub_pos.mpr hlt)).not_ge h).elim

theorem entry_order (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : d.u < x) :
    circleMap c ρ (θ i) = d.U ∧ circleMap c ρ (θ (i + 1)) = d.L := by
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | h
  · have h := hθ.sideDet_nonneg c hρ i hx
    rw [ha, hb, d.sideDet_axis] at h
    exact ((mul_neg_of_pos_of_neg d.height_pos (sub_neg.mpr hlt)).not_ge h).elim
  · exact h

theorem exit_mark (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : x < d.u) :
    mark c ρ θ i d.fraction = (d.u : ℂ) := by
  obtain ⟨ha, hb⟩ := hi.exit_order hθ hρ hx hlt
  rw [mark, ha, hb, d.lineMap_fraction]

theorem entry_mark (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : d.u < x) :
    mark c ρ θ i (1 - d.fraction) = (d.u : ℂ) := by
  obtain ⟨ha, hb⟩ := hi.entry_order hθ hρ hx hlt
  rw [mark, ha, hb, d.lineMap_one_sub_fraction]

theorem entry_exit_order (hj : e.IsSide c ρ θ j) (hlt : d.u < e.u) :
    let v k := circleMap c ρ (θ k)
    i ≠ j ∧ (v i = d.U ∧ v (i + 1) = d.L) ∧ (v j = e.L ∧ v (j + 1) = e.U) := by
  refine ⟨?_, hi.entry_order hθ hρ hj.mem_polygonHull hlt,
    hj.exit_order hθ hρ hi.mem_polygonHull hlt⟩
  rintro rfl
  exact hlt.ne (congrArg Separator.u (eq_of_pair (Eq.trans (Eq.symm hi) hj)))

end IsSide

end Separator

end SaturatedPrice

end DelaunayDirect
