module

public import DelaunayDirect.WordTransfer.SectionEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer

open AffineMap

structure QueryFrame where
  u : Pt
  v : Pt
  ne : u ≠ v

namespace QueryFrame

variable (F : QueryFrame) {A B P : Pt}

theorem length_pos : 0 < dist F.u F.v := dist_pos.mpr F.ne

def dx : ℝ := (x F.v - x F.u) / dist F.u F.v
def dy : ℝ := (y F.v - y F.u) / dist F.u F.v

theorem unit_direction : F.dx ^ 2 + F.dy ^ 2 = 1 := by
  rw [dx, dy, div_pow, div_pow, ← add_div, ← dist_sq_coordinates, dist_comm F.v F.u,
    div_self (pow_ne_zero _ F.length_pos.ne')]

def along (a b : ℝ) : Pt →ᵃ[ℝ] ℝ :=
  (a • EuclideanSpace.projₗ 0 + b • EuclideanSpace.projₗ 1 : Pt →ₗ[ℝ] ℝ).toAffineMap.comp
    (AffineMap.id ℝ Pt - AffineMap.const ℝ Pt F.u)

theorem along_apply (a b : ℝ) (p : Pt) :
    F.along a b p = a * (x p - x F.u) + b * (y p - y F.u) := rfl

theorem along_sub (a b : ℝ) (p q : Pt) :
    F.along a b p - F.along a b q = a * (x p - x q) + b * (y p - y q) := by
  rw [along_apply, along_apply]
  ring

def X : Pt →ᵃ[ℝ] ℝ := F.along F.dx F.dy

def Y : Pt →ᵃ[ℝ] ℝ := F.along (-F.dy) F.dx

@[simp] theorem X_u : F.X F.u = 0 := by simp [X, along_apply]
@[simp] theorem Y_u : F.Y F.u = 0 := by simp [Y, along_apply]

@[simp] theorem X_v : F.X F.v = dist F.u F.v := by
  rw [X, along_apply, dx, dy, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    ← sq, ← sq, ← dist_sq_coordinates, dist_comm F.v F.u, sq,
    mul_div_cancel_right₀ _ F.length_pos.ne']

@[simp] theorem Y_v : F.Y F.v = 0 := by
  rw [Y, along_apply, dx, dy]
  ring

theorem dist_sq (p q : Pt) :
    dist p q ^ 2 = (F.X p - F.X q) ^ 2 + (F.Y p - F.Y q) ^ 2 := by
  rw [dist_sq_coordinates, X, Y, along_sub, along_sub]
  calc
    _ = (F.dx ^ 2 + F.dy ^ 2) * ((x p - x q) ^ 2 + (y p - y q) ^ 2) := by
      rw [unit_direction, one_mul]
    _ = _ := by ring

theorem dist_of_Y_eq (h : F.Y A = F.Y B) : dist A B = |F.X A - F.X B| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [F.dist_sq, h]

theorem eq_of_coords (hx : F.X A = F.X B) (hy : F.Y A = F.Y B) : A = B := by
  rw [← dist_eq_zero, F.dist_of_Y_eq hy, hx, sub_self, abs_zero]

theorem X_lineMap (p q : Pt) (t : ℝ) :
    F.X (lineMap p q t) = (1 - t) * F.X p + t * F.X q := by
  rw [apply_lineMap, lineMap_apply_ring]

theorem Y_lineMap (p q : Pt) (t : ℝ) :
    F.Y (lineMap p q t) = (1 - t) * F.Y p + t * F.Y q := by
  rw [apply_lineMap, lineMap_apply_ring]

theorem X_midpoint (p q : Pt) : F.X (midpoint ℝ p q) = (F.X p + F.X q) / 2 := by
  rw [map_midpoint, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, inv_mul_eq_div]

theorem Y_midpoint (p q : Pt) : F.Y (midpoint ℝ p q) = (F.Y p + F.Y q) / 2 := by
  rw [map_midpoint, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, inv_mul_eq_div]

def axis : ℝ →ᵃ[ℝ] Pt :=
  (lineMap F.u F.v).comp ((dist F.u F.v)⁻¹ • AffineMap.id ℝ ℝ)

theorem axis_apply (s : ℝ) : F.axis s = lineMap F.u F.v (s / dist F.u F.v) := by
  rw [div_eq_inv_mul]
  rfl

@[simp] theorem X_axis (s : ℝ) : F.X (F.axis s) = s := by
  rw [axis_apply, X_lineMap, X_u, X_v, mul_zero, zero_add, div_mul_cancel₀ _ F.length_pos.ne']

@[simp] theorem Y_axis (s : ℝ) : F.Y (F.axis s) = 0 := by
  simp [axis_apply]

theorem axis_X (hy : F.Y P = 0) : F.axis (F.X P) = P :=
  F.eq_of_coords (F.X_axis _) ((F.Y_axis _).trans hy.symm)

@[simp] theorem axis_zero : F.axis 0 = F.u := by simpa using F.axis_X F.Y_u

@[simp] theorem axis_dist : F.axis (dist F.u F.v) = F.v := by simpa using F.axis_X F.Y_v

theorem mem_line_iff : P ∈ line[ℝ, F.u, F.v] ↔ F.Y P = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hy
    exact ⟨_, (F.axis_apply _).symm.trans (F.axis_X hy)⟩

theorem wbtw_iff :
    Wbtw ℝ F.u P F.v ↔ F.Y P = 0 ∧ 0 ≤ F.X P ∧ F.X P ≤ dist F.u F.v := by
  have h : Wbtw ℝ F.u P F.v → F.Y P = 0 := fun hp => F.mem_line_iff.mp hp.mem_affineSpan
  rw [← and_iff_right_of_imp h]
  refine and_congr_right fun hy => ?_
  conv_lhs => rw [← F.axis_X hy, axis_apply]
  rw [wbtw_lineMap_iff, or_iff_right F.ne, Set.mem_Icc, le_div_iff₀ F.length_pos,
    zero_mul, div_le_one F.length_pos]

theorem sbtw_iff :
    Sbtw ℝ F.u P F.v ↔ F.Y P = 0 ∧ 0 < F.X P ∧ F.X P < dist F.u F.v := by
  have h : Sbtw ℝ F.u P F.v → F.Y P = 0 := fun hp => (F.wbtw_iff.mp hp.wbtw).1
  rw [← and_iff_right_of_imp h]
  refine and_congr_right fun hy => ?_
  conv_lhs => rw [← F.axis_X hy, axis_apply]
  rw [sbtw_lineMap_iff, and_iff_right F.ne, Set.mem_Ioo, div_pos_iff_of_pos_right F.length_pos,
    div_lt_one F.length_pos]

theorem mem_openSegment_iff :
    P ∈ openSegment ℝ F.u F.v ↔ F.Y P = 0 ∧ 0 < F.X P ∧ F.X P < dist F.u F.v := by
  rw [← F.sbtw_iff, sbtw_iff_mem_image_Ioo_and_ne, and_iff_left F.ne, openSegment_eq_image_lineMap]

structure Straddles (A B : Pt) : Prop where
  upper : 0 < F.Y A
  lower : F.Y B < 0

def crossingWeight (A B : Pt) : ℝ := -F.Y B / (F.Y A - F.Y B)

namespace Straddles

variable {F} (h : F.Straddles A B)

include h

theorem gap_pos : 0 < F.Y A - F.Y B := sub_pos.mpr (h.lower.trans h.upper)

theorem ne : A ≠ B := fun he => (h.lower.trans h.upper).ne (congrArg F.Y he.symm)

theorem halfLength_pos : 0 < dist A B / 2 := half_pos (dist_pos.mpr h.ne)

theorem midpoint_bound : |F.Y (midpoint ℝ A B)| < (F.Y A - F.Y B) / 2 := by
  rw [Y_midpoint, abs_lt]
  constructor
  · linarith only [h.upper]
  · linarith only [h.lower]

theorem crossingWeight_mem : F.crossingWeight A B ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [crossingWeight, Set.mem_Ioo, div_pos_iff_of_pos_right h.gap_pos, div_lt_one h.gap_pos]
  exact ⟨neg_pos.mpr h.lower, by linarith only [h.upper]⟩

theorem crossing_iff :
    Sbtw ℝ A P B ∧ F.Y P = 0 ↔ P = lineMap B A (F.crossingWeight A B) := by
  have weight (t : ℝ) : F.Y (lineMap B A t) = 0 ↔ t = F.crossingWeight A B := by
    rw [apply_lineMap, lineMap_apply_ring', add_eq_zero_iff_eq_neg, crossingWeight,
      eq_div_iff h.gap_pos.ne']
  constructor
  · rintro ⟨hp, hy⟩
    obtain ⟨t, _, rfl⟩ := hp.symm.mem_image_Ioo
    rw [(weight t).mp hy]
  · rintro rfl
    exact ⟨(sbtw_lineMap_iff.mpr ⟨h.ne.symm, h.crossingWeight_mem⟩).symm, (weight _).mpr rfl⟩

end Straddles

end QueryFrame

namespace Consecutive

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
  {u v : S} {A B P : Pt}

def frame (huv : Consecutive u v) : QueryFrame :=
  ⟨u.val, v.val, Subtype.val_injective.ne huv.ne⟩

theorem order_crossing (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hT : T ∈ D.triangles) (hA : A ∈ T.vertices) (hB : B ∈ T.vertices)
    (hp : Sbtw ℝ u.val P v.val) (he : Wbtw ℝ A P B) :
    (huv.frame.Straddles A B ∧ Sbtw ℝ A P B) ∨
      (huv.frame.Straddles B A ∧ Sbtw ℝ B P A) := by
  obtain ⟨hs, ha, hb⟩ := huv.proper_crossing hn hT hA hB hp he
  have ha0 : huv.frame.Y A ≠ 0 := fun h => ha (huv.frame.mem_line_iff.mpr h)
  have hb0 : huv.frame.Y B ≠ 0 := fun h => hb (huv.frame.mem_line_iff.mpr h)
  have between := he.map huv.frame.Y
  rw [(huv.frame.sbtw_iff.mp hp).1] at between
  rcases le_total (huv.frame.Y B) (huv.frame.Y A) with h | h
  · obtain ⟨hB', hA'⟩ := (wbtw_iff_of_le h).mp between.symm
    exact Or.inl ⟨⟨hA'.lt_of_ne ha0.symm, hB'.lt_of_ne hb0⟩, hs⟩
  · obtain ⟨hA', hB'⟩ := (wbtw_iff_of_le h).mp between
    exact Or.inr ⟨⟨hB'.lt_of_ne hb0.symm, hA'.lt_of_ne ha0⟩, hs.symm⟩

theorem mem_crossings_iff (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v) :
    P ∈ crossings D u v ↔
      0 < huv.frame.X P ∧ huv.frame.X P < dist u v ∧
      ∃ a b : S, D.graph.Adj a b ∧ huv.frame.Straddles a.val b.val ∧
        P = lineMap b.val a.val (huv.frame.crossingWeight a.val b.val) := by
  constructor
  · rintro ⟨hp, a, b, hab, he⟩
    obtain ⟨hy, hlo, hhi⟩ := huv.frame.sbtw_iff.mp hp
    refine ⟨hlo, hhi, ?_⟩
    obtain ⟨T, hT, ha, hb⟩ := hab.2
    rcases huv.order_crossing hn hT ha hb hp he with ⟨hs, h⟩ | ⟨hs, h⟩
    · exact ⟨a, b, hab, hs, hs.crossing_iff.mp ⟨h, hy⟩⟩
    · exact ⟨b, a, hab.symm, hs, hs.crossing_iff.mp ⟨h, hy⟩⟩
  · rintro ⟨hlo, hhi, a, b, hab, hs, he⟩
    obtain ⟨h, hy⟩ := hs.crossing_iff.mpr he
    exact ⟨huv.frame.sbtw_iff.mpr ⟨hy, hlo, hhi⟩, a, b, hab, h.wbtw⟩

end Consecutive

end DelaunayDirect.WordTransfer
