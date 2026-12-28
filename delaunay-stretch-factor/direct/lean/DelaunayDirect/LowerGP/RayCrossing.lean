module

public import DelaunayDirect.LowerGP.SortedSupports
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

namespace RayCrossing

open Set

variable {x v a b : Point} {t u : ℝ}

theorem exists_transverse {s : Set Point} (hs : s.Finite) :
    ∃ v : Point, v ≠ 0 ∧ ∀ w ∈ s, w ≠ 0 → det₂ w v ≠ 0 := by
  obtain ⟨r, hr⟩ := (hs.image fun w => w 1 / w 0).exists_notMem
  refine ⟨!₂[1, r], ?_, ?_⟩
  · intro h
    exact one_ne_zero (α := ℝ) (congrArg (fun w : Point => w 0) h)
  intro w hw hn he
  change w 0 * r - w 1 * 1 = 0 at he
  rw [mul_one, sub_eq_zero] at he
  have hw₀ : w 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact hn (PiLp.ext (Fin.forall_fin_two.mpr ⟨h, he.symm⟩))
  exact hr ⟨w, hw, (div_eq_iff hw₀).mpr (he.symm.trans (mul_comm _ _))⟩

structure Generic (x v a b : Point) : Prop where
  off : x ∉ segment ℝ a b
  src : det₂ (a - x) v ≠ 0
  dst : det₂ (b - x) v ≠ 0
  transverse : det₂ (b - a) v ≠ 0

theorem exists_generic {ι : Type*} {s : Set ι} (hs : s.Finite) (a b : ι → Point)
    (hne : ∀ i ∈ s, a i ≠ b i) (hoff : ∀ i ∈ s, x ∉ segment ℝ (a i) (b i)) :
    ∃ v : Point, v ≠ 0 ∧ ∀ i ∈ s, Generic x v (a i) (b i) := by
  obtain ⟨v, hv, hd⟩ := exists_transverse ((hs.image fun i => a i - x).union
    ((hs.image fun i => b i - x).union (hs.image fun i => b i - a i)))
  refine ⟨v, hv, fun i hi => ?_⟩
  have ha : a i ≠ x := fun e => hoff i hi (e ▸ left_mem_segment ℝ (a i) (b i))
  have hb : b i ≠ x := fun e => hoff i hi (e ▸ right_mem_segment ℝ (a i) (b i))
  exact ⟨hoff i hi, hd _ (.inl ⟨i, hi, rfl⟩) (sub_ne_zero.mpr ha),
    hd _ (.inr (.inl ⟨i, hi, rfl⟩)) (sub_ne_zero.mpr hb),
    hd _ (.inr (.inr ⟨i, hi, rfl⟩)) (sub_ne_zero.mpr (hne i hi).symm)⟩

theorem det₂_reverse (a b v : Point) : det₂ (a - b) v = -det₂ (b - a) v := by
  simp only [det₂, PiLp.sub_apply]
  ring

theorem Generic.symm (h : Generic x v a b) : Generic x v b a := by
  refine ⟨?_, h.dst, h.src, ?_⟩
  · rw [segment_symm]
    exact h.off
  rw [det₂_reverse]
  exact neg_ne_zero.mpr h.transverse

theorem det₂_ray (x v : Point) (t : ℝ) : det₂ (x + t • v - x) v = 0 := by
  rw [add_sub_cancel_left]
  simp only [det₂, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Generic.misses_src (h : Generic x v a b) (t : ℝ) : x + t • v ≠ a :=
  fun e => h.src (e ▸ det₂_ray x v t)

theorem Generic.misses_dst (h : Generic x v a b) (t : ℝ) : x + t • v ≠ b :=
  h.symm.misses_src t

theorem Generic.mem_segment_iff (h : Generic x v a b) :
    x + t • v ∈ segment ℝ a b ↔ x + t • v ∈ openSegment ℝ a b := by
  rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff,
    or_iff_right (h.misses_src t), or_iff_right (h.misses_dst t)]

theorem Generic.time_ne_zero (h : Generic x v a b) (ht : x + t • v ∈ segment ℝ a b) :
    t ≠ 0 := by
  rintro rfl
  exact h.off (by simpa using ht)

theorem orient_ray (a b x v : Point) (t : ℝ) :
    orient a b (x + t • v) = orient a b x + t * det₂ (b - a) v := by
  simp only [orient, det₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem orient_from_hit (ht : x + t • v ∈ segment ℝ a b) (u : ℝ) :
    orient a b (x + u • v) = (u - t) * det₂ (b - a) v := by
  have he := orient_eq_zero_of_mem_segment ht
  rw [orient_ray] at he
  rw [orient_ray, sub_mul]
  linarith only [he]

theorem time_eq (hd : det₂ (b - a) v ≠ 0) (ht : x + t • v ∈ segment ℝ a b) :
    t = -orient a b x / det₂ (b - a) v := by
  have he := orient_eq_zero_of_mem_segment ht
  rw [orient_ray] at he
  exact (eq_div_iff hd).mpr (by linarith only [he])

theorem lineMap_intersection (hd : det₂ (b - a) v ≠ 0) (x : Point) :
    AffineMap.lineMap a b (-det₂ (a - x) v / det₂ (b - a) v) =
      x + (-orient a b x / det₂ (b - a) v) • v := by
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp <;> simp only [orient, det₂, PiLp.sub_apply] <;> ring

theorem mem_openSegment_iff (hd : det₂ (b - a) v ≠ 0) :
    x + t • v ∈ openSegment ℝ a b ↔
      -det₂ (a - x) v / det₂ (b - a) v ∈ Ioo (0 : ℝ) 1 ∧
      t = -orient a b x / det₂ (b - a) v := by
  have hn : a ≠ b := by
    rintro rfl
    exact hd (by simp [det₂])
  constructor
  · intro ht
    have he := time_eq hd (openSegment_subset_segment ℝ a b ht)
    rw [he, ← lineMap_intersection hd, openSegment_eq_image_lineMap] at ht
    exact ⟨(AffineMap.lineMap_injective ℝ hn).mem_set_image.mp ht, he⟩
  · rintro ⟨hu, rfl⟩
    rw [← lineMap_intersection hd]
    exact lineMap_mem_openSegment ℝ a b hu

theorem straddle_iff :
    det₂ (a - x) v < 0 ∧ 0 < det₂ (b - x) v ↔
      0 < det₂ (b - a) v ∧ ∃ t : ℝ, x + t • v ∈ openSegment ℝ a b := by
  have he : det₂ (b - a) v = det₂ (b - x) v - det₂ (a - x) v := by
    simp only [det₂, PiLp.sub_apply]
    ring
  have hit (hd : 0 < det₂ (b - a) v) :
      (∃ t : ℝ, x + t • v ∈ openSegment ℝ a b) ↔
        det₂ (a - x) v < 0 ∧ 0 < det₂ (b - x) v := by
    simp only [mem_openSegment_iff hd.ne', exists_eq_right]
    rw [mem_Ioo, div_pos_iff_of_pos_right hd, neg_pos, div_lt_one hd, he,
      lt_sub_iff_add_lt, neg_add_cancel]
  constructor
  · intro h
    have hd : 0 < det₂ (b - a) v := he.symm ▸ sub_pos.mpr (h.1.trans h.2)
    exact ⟨hd, (hit hd).mpr h⟩
  · exact fun ⟨hd, ht⟩ => (hit hd).mp ht

theorem Generic.orient_ne_zero_of_straddle (h : Generic x v a b)
    (ha : det₂ (a - x) v < 0) (hb : 0 < det₂ (b - x) v) : orient a b x ≠ 0 := by
  obtain ⟨hd, t, ht⟩ := straddle_iff.mp ⟨ha, hb⟩
  have hm := h.mem_segment_iff.mpr ht
  intro he
  apply h.time_ne_zero hm
  rw [time_eq hd.ne' hm, he, neg_zero, zero_div]

def crossing (x v a b : Point) : ℤ :=
  let exit := fun p q : Point =>
    if orient p q x < 0 ∧ det₂ (p - x) v < 0 ∧ 0 < det₂ (q - x) v then (1 : ℤ) else 0
  exit a b - exit b a

theorem crossing_reverse (x v a b : Point) :
    crossing x v b a = -crossing x v a b := by
  simp only [crossing, neg_sub]

theorem crossing_cases (x v a b : Point) :
    crossing x v a b = -1 ∨ crossing x v a b = 0 ∨ crossing x v a b = 1 := by
  simp only [crossing]
  split_ifs <;> decide

theorem crossing_eq_one_iff :
    crossing x v a b = 1 ↔
      orient a b x < 0 ∧ det₂ (a - x) v < 0 ∧ 0 < det₂ (b - x) v := by
  simp only [crossing]
  split
  · next h =>
    rw [ite_eq_right (fun k => h.2.2.not_gt k.2.1)]
    exact iff_of_true (by decide) h
  · next h =>
    simp only [h, iff_false]
    split <;> decide

theorem crossing_eq_neg_one_iff :
    crossing x v a b = -1 ↔
      0 < orient a b x ∧ det₂ (b - x) v < 0 ∧ 0 < det₂ (a - x) v := by
  rw [← neg_eq_iff_eq_neg, ← crossing_reverse, crossing_eq_one_iff, orient_swap_left, neg_lt_zero]

theorem crossing_eq_one_iff_exit :
    crossing x v a b = 1 ↔
      0 < det₂ (b - a) v ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ openSegment ℝ a b := by
  have pos {t : ℝ} (hd : 0 < det₂ (b - a) v) (ht : x + t • v ∈ openSegment ℝ a b) :
      0 < t ↔ orient a b x < 0 := by
    rw [time_eq hd.ne' (openSegment_subset_segment ℝ a b ht), div_pos_iff_of_pos_right hd, neg_pos]
  rw [crossing_eq_one_iff, straddle_iff]
  exact ⟨fun ⟨hx, hd, t, ht⟩ => ⟨hd, t, (pos hd ht).mpr hx, ht⟩,
    fun ⟨hd, t, hp, ht⟩ => ⟨(pos hd ht).mp hp, hd, t, ht⟩⟩

theorem crossing_eq_neg_one_iff_entry :
    crossing x v a b = -1 ↔
      det₂ (b - a) v < 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ openSegment ℝ a b := by
  rw [← neg_eq_iff_eq_neg, ← crossing_reverse, crossing_eq_one_iff_exit,
    det₂_reverse, neg_pos, openSegment_symm ℝ b a]

theorem crossing_ne_zero_iff :
    crossing x v a b ≠ 0 ↔
      det₂ (b - a) v ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ openSegment ℝ a b := by
  have hc : crossing x v a b ≠ 0 ↔ crossing x v a b = -1 ∨ crossing x v a b = 1 := by
    have := crossing_cases x v a b
    omega
  rw [hc, crossing_eq_neg_one_iff_entry, crossing_eq_one_iff_exit,
    ← or_and_right, ne_iff_lt_or_gt]

theorem Generic.crossing_ne_zero_iff (h : Generic x v a b) :
    crossing x v a b ≠ 0 ↔ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ openSegment ℝ a b :=
  RayCrossing.crossing_ne_zero_iff.trans (and_iff_right h.transverse)

end RayCrossing

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}

def faceSides (D : RhombusSort S) : Multiset (Face D.Vertex) :=
  (D.faces : Multiset (Face D.Vertex)).bind Face.sides

namespace Built

variable (H : Built h k D) {G : Face D.Vertex}
include H

theorem boundary_mem_faceSides (hg : G ∈ D.boundary) : G ∈ D.faceSides := by
  rw [faceSides, H.partition, Multiset.mem_add]
  exact .inl (Multiset.mem_coe.mpr hg)

theorem clockwise_of_mem_faceSides (hg : G ∈ D.faceSides) : (G.map D.site).Clockwise := by
  obtain ⟨F, hf, hs⟩ := Multiset.mem_bind.mp hg
  have hc := (H.ok.1 F (Multiset.mem_coe.mp hf)).1
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at hs
  rcases hs with (rfl | rfl) | rfl
  · exact hc
  · exact hc.rot
  · exact hc.rot.rot

theorem exists_faceSide_src (i : D.Vertex) : ∃ G ∈ D.faceSides, G.src = i := by
  rcases H.vertices i with hb | hf
  · obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hb
    exact ⟨G, H.boundary_mem_faceSides hg, rfl⟩
  · obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨G, Multiset.mem_bind.mpr ⟨G, Multiset.mem_coe.mpr hg, by simp [Face.sides]⟩, rfl⟩

theorem exists_generic_ray {x : Point}
    (hx : ∀ G ∈ D.faceSides, x ∉ segment ℝ (D.site G.src).point (D.site G.dst).point) :
    ∃ v : Point, v ≠ 0 ∧
      (∀ G ∈ D.faceSides, RayCrossing.Generic x v (D.site G.src).point (D.site G.dst).point) ∧
      ∀ (i : D.Vertex) (t : ℝ), x + t • v ≠ (D.site i).point := by
  have hne (G : Face D.Vertex) (hg : G ∈ D.faceSides) :
      (D.site G.src).point ≠ (D.site G.dst).point := by
    intro he
    have hc := H.clockwise_of_mem_faceSides hg
    simp [Face.Clockwise, Face.map, orient, he, det₂] at hc
  obtain ⟨v, hv, hg⟩ := RayCrossing.exists_generic D.faceSides.finite_toSet
    (fun G => (D.site G.src).point) (fun G => (D.site G.dst).point) hne hx
  refine ⟨v, hv, hg, fun i t => ?_⟩
  obtain ⟨G, hm, rfl⟩ := H.exists_faceSide_src i
  exact (hg G hm).misses_src t

end Built

end RhombusSort

end DelaunayDirect.LowerGP
