module

public import DelaunayDirect.LowerGP.RayCrossing
public import DelaunayDirect.LowerGP.SortedFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {a b c x v : Point}

theorem orient_rot (a b c : Point) : orient b c a = orient a b c := by
  simp only [orient, det₂, PiLp.sub_apply]
  ring

theorem convexHull_triple_rot (a b c : Point) :
    convexHull ℝ {b, c, a} = convexHull ℝ {a, b, c} := by
  rw [pair_comm c a, insert_comm b a]

theorem triangle_support (hor : orient a b c < 0) (hx : x ∈ convexHull ℝ {a, b, c}) :
    orient a b x ≤ 0 ∧ (orient a b x = 0 ↔ x ∈ segment ℝ a b) := by
  have hs := (convex_right_with_segment a b).convexHull_subset_iff (s := {a, b, c})
  obtain ⟨hle, he⟩ := hs.mpr (by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    have ha := left_mem_segment ℝ a b
    have hb := right_mem_segment ℝ a b
    exact ⟨⟨(orient_eq_zero_of_mem_segment ha).le, fun _ => ha⟩,
      ⟨(orient_eq_zero_of_mem_segment hb).le, fun _ => hb⟩,
      hor.le, fun e => (hor.ne e).elim⟩) hx
  exact ⟨hle, he, orient_eq_zero_of_mem_segment⟩

theorem mem_triangle_iff (hor : orient a b c < 0) :
    x ∈ convexHull ℝ {a, b, c} ↔
      orient a b x ≤ 0 ∧ orient b c x ≤ 0 ∧ orient c a x ≤ 0 := by
  constructor
  · intro hx
    have hor' := (orient_rot a b c).trans_lt hor
    have hx' : x ∈ convexHull ℝ {b, c, a} := by rwa [convexHull_triple_rot]
    have hx'' : x ∈ convexHull ℝ {c, a, b} := by rwa [convexHull_triple_rot]
    exact ⟨(triangle_support hor hx).1, (triangle_support hor' hx').1,
      (triangle_support ((orient_rot b c a).trans_lt hor') hx'').1⟩
  · rintro ⟨hab, hbc, hca⟩
    exact mem_convexHull_of_orient_nonpos (by simp) (by simp) (by simp) hor hab hbc hca

theorem mem_interior_triangle_iff (hor : orient a b c < 0) :
    x ∈ interior (convexHull ℝ {a, b, c}) ↔
      orient a b x < 0 ∧ orient b c x < 0 ∧ orient c a x < 0 := by
  constructor
  · intro hx
    have hs (y : Point) (hy : y ∈ convexHull ℝ {a, b, c}) := (mem_triangle_iff hor).mp hy
    have hor' := (orient_rot a b c).trans_lt hor
    exact ⟨orient_neg_of_mem_interior (fun y hy => (hs y hy).1) hor hx,
      orient_neg_of_mem_interior (fun y hy => (hs y hy).2.1) hor' hx,
      orient_neg_of_mem_interior (fun y hy => (hs y hy).2.2) ((orient_rot b c a).trans_lt hor') hx⟩
  · intro ht
    have ho (p q : Point) : IsOpen {y | orient p q y < 0} :=
      isOpen_lt (continuous_orient p q) continuous_const
    refine interior_maximal ?_ ((ho a b).inter ((ho b c).inter (ho c a))) ht
    rintro y ⟨hab, hbc, hca⟩
    exact (mem_triangle_iff hor).mpr ⟨le_of_lt hab, le_of_lt hbc, le_of_lt hca⟩

theorem mem_interior_triangle_iff_of_off (hor : orient a b c < 0)
    (hab : x ∉ segment ℝ a b) (hbc : x ∉ segment ℝ b c) (hca : x ∉ segment ℝ c a) :
    x ∈ interior (convexHull ℝ {a, b, c}) ↔ x ∈ convexHull ℝ {a, b, c} := by
  refine ⟨fun hx => interior_subset hx, fun hx => (mem_interior_triangle_iff hor).mpr ?_⟩
  have strict {p q r : Point} (ho : orient p q r < 0) (hm : x ∈ convexHull ℝ {p, q, r})
      (hn : x ∉ segment ℝ p q) : orient p q x < 0 := by
    obtain ⟨hle, he⟩ := triangle_support ho hm
    exact hle.lt_of_ne fun e => hn (he.mp e)
  have hor' := (orient_rot a b c).trans_lt hor
  have hx' : x ∈ convexHull ℝ {b, c, a} := by rwa [convexHull_triple_rot]
  have hx'' : x ∈ convexHull ℝ {c, a, b} := by rwa [convexHull_triple_rot]
  exact ⟨strict hor hx hab, strict hor' hx' hbc,
    strict ((orient_rot b c a).trans_lt hor') hx'' hca⟩

namespace RayCrossing

theorem det₂_mul_orient_sum (a b c x v : Point) :
    det₂ (a - x) v * orient b c x + det₂ (b - x) v * orient c a x +
      det₂ (c - x) v * orient a b x = 0 := by
  simp only [orient, det₂, PiLp.sub_apply]
  ring

theorem crossing_of_neg_pos (ha : det₂ (a - x) v < 0) (hb : 0 < det₂ (b - x) v) :
    crossing x v a b = if orient a b x < 0 then 1 else 0 := by
  simp [crossing, ha, hb, hb.not_gt]

theorem Generic.crossing_of_pos_neg (h : Generic x v a b)
    (ha : 0 < det₂ (a - x) v) (hb : det₂ (b - x) v < 0) :
    crossing x v a b = (if orient a b x < 0 then 1 else 0) - 1 := by
  have hn := h.symm.orient_ne_zero_of_straddle hb ha
  rw [orient_swap_left, neg_ne_zero] at hn
  rw [crossing_reverse, crossing_of_neg_pos hb ha, orient_swap_left]
  rcases hn.lt_or_gt with ht | ht <;> simp [ht, ht.not_gt]

theorem crossing_of_same_side (hs : (det₂ (a - x) v < 0 ∧ det₂ (b - x) v < 0) ∨
    (0 < det₂ (a - x) v ∧ 0 < det₂ (b - x) v)) : crossing x v a b = 0 := by
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [crossing, ha.not_gt, hb.not_gt]

private theorem paired_areas {A B C u w z : ℝ} (hs : A + B + C < 0)
    (he : u * A + w * B + z * C = 0) (hu : u < 0) (hw : 0 < w) (hz : 0 < z) :
    (B < 0 ∨ C < 0) ∧ (B < 0 → C < 0 → A < 0) := by
  constructor
  · by_contra! h
    have ha : A < 0 := by linarith only [hs, h.1, h.2]
    linarith only [he, mul_pos_of_neg_of_neg hu ha, mul_nonneg hw.le h.1, mul_nonneg hz.le h.2]
  · intro hb hc
    by_contra! ha
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg hu.le ha,
      mul_neg_of_pos_of_neg hw hb, mul_neg_of_pos_of_neg hz hc]

open scoped Classical

private theorem triangle_crossing_split (hor : orient a b c < 0)
    (hab : Generic x v a b) (hca : Generic x v c a)
    (hs : (det₂ (a - x) v < 0 ∧ 0 < det₂ (b - x) v ∧ 0 < det₂ (c - x) v) ∨
      (0 < det₂ (a - x) v ∧ det₂ (b - x) v < 0 ∧ det₂ (c - x) v < 0)) :
    crossing x v a b + crossing x v b c + crossing x v c a =
      if x ∈ interior (convexHull ℝ {a, b, c}) then 1 else 0 := by
  have ht := (orient_sum a b c x).trans_lt hor
  have hd := det₂_mul_orient_sum a b c x v
  have hp : (orient c a x < 0 ∨ orient a b x < 0) ∧
      (orient c a x < 0 → orient a b x < 0 → orient b c x < 0) := by
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact paired_areas ht hd ha hb hc
    · refine paired_areas ht ?_ (neg_lt_zero.mpr ha) (neg_pos.mpr hb) (neg_pos.mpr hc)
      rw [neg_mul, neg_mul, neg_mul, ← neg_add, ← neg_add, hd, neg_zero]
  have he : crossing x v a b + crossing x v b c + crossing x v c a =
      (if orient a b x < 0 then (1 : ℤ) else 0) + (if orient c a x < 0 then 1 else 0) - 1 := by
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [crossing_of_neg_pos ha hb, crossing_of_same_side (.inr ⟨hb, hc⟩),
        hca.crossing_of_pos_neg hc ha]
      ring
    · rw [hab.crossing_of_pos_neg ha hb, crossing_of_same_side (.inl ⟨hb, hc⟩),
        crossing_of_neg_pos hc ha]
      ring
  simp only [he, mem_interior_triangle_iff hor]
  by_cases h₁ : orient c a x < 0
  · by_cases h₂ : orient a b x < 0
    · simp [h₁, h₂, hp.2 h₁ h₂]
    · simp [h₁, h₂]
  · simp [h₁, hp.1.resolve_left h₁]

private theorem triangle_crossing_same_side (hor : orient a b c < 0)
    (hs : (det₂ (a - x) v < 0 ∧ det₂ (b - x) v < 0 ∧ det₂ (c - x) v < 0) ∨
      (0 < det₂ (a - x) v ∧ 0 < det₂ (b - x) v ∧ 0 < det₂ (c - x) v)) :
    crossing x v a b + crossing x v b c + crossing x v c a =
      if x ∈ interior (convexHull ℝ {a, b, c}) then 1 else 0 := by
  have hout : x ∉ interior (convexHull ℝ {a, b, c}) := by
    intro hx
    obtain ⟨hab, hbc, hca⟩ := (mem_interior_triangle_iff hor).mp hx
    have hd := det₂_mul_orient_sum a b c x v
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact (add_pos (add_pos (mul_pos_of_neg_of_neg ha hbc) (mul_pos_of_neg_of_neg hb hca))
        (mul_pos_of_neg_of_neg hc hab)).ne' hd
    · exact (add_neg (add_neg (mul_neg_of_pos_of_neg ha hbc) (mul_neg_of_pos_of_neg hb hca))
        (mul_neg_of_pos_of_neg hc hab)).ne hd
  rw [ite_eq_right hout]
  rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
    simp [crossing, ha.not_gt, hb.not_gt, hc.not_gt]

theorem triangle_crossing (hor : orient a b c < 0)
    (hab : Generic x v a b) (hbc : Generic x v b c) (hca : Generic x v c a) :
    crossing x v a b + crossing x v b c + crossing x v c a =
      if x ∈ interior (convexHull ℝ {a, b, c}) then 1 else 0 := by
  have hor' := (orient_rot a b c).trans_lt hor
  have hor'' := (orient_rot b c a).trans_lt hor'
  have h₀ := triangle_crossing_same_side (x := x) (v := v) hor
  have h₁ := triangle_crossing_split hor hab hca
  have h₂ := triangle_crossing_split hor' hbc hab
  have h₃ := triangle_crossing_split hor'' hca hbc
  rw [convexHull_triple_rot a b c, ← add_rotate] at h₂
  rw [convexHull_triple_rot b c a, convexHull_triple_rot a b c, add_rotate] at h₃
  rcases hab.src.lt_or_gt with ha | ha <;>
    rcases hbc.src.lt_or_gt with hb | hb <;>
    rcases hca.src.lt_or_gt with hc | hc
  · exact h₀ (.inl ⟨ha, hb, hc⟩)
  · exact h₃ (.inr ⟨hc, ha, hb⟩)
  · exact h₂ (.inr ⟨hb, hc, ha⟩)
  · exact h₁ (.inl ⟨ha, hb, hc⟩)
  · exact h₁ (.inr ⟨ha, hb, hc⟩)
  · exact h₂ (.inl ⟨hb, hc, ha⟩)
  · exact h₃ (.inl ⟨hc, ha, hb⟩)
  · exact h₀ (.inr ⟨ha, hb, hc⟩)

end RayCrossing

namespace Face

def hull (F : Face Site) : Set Point :=
  convexHull ℝ {F.src.point, F.dst.point, F.apex.point}

def crossing (F : Face Site) (x v : Point) : ℤ :=
  RayCrossing.crossing x v F.src.point F.dst.point

theorem hull_rot (F : Face Site) : F.rot.hull = F.hull :=
  convexHull_triple_rot _ _ _

open scoped Classical in
theorem sum_crossing_sides {ι : Type*} {s : ι → Site} {F : Face ι}
    (hor : (F.map s).Clockwise)
    (hg : ∀ G ∈ F.sides, RayCrossing.Generic x v (s G.src).point (s G.dst).point) :
    (F.sides.map (fun G => (G.map s).crossing x v)).sum =
      if x ∈ interior (F.map s).hull then 1 else 0 := by
  simp only [sides, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton]
  exact RayCrossing.triangle_crossing hor (hg F (by simp [sides]))
    (hg F.rot (by simp [sides])) (hg F.rot.rot (by simp [sides]))

end Face

end DelaunayDirect.LowerGP
