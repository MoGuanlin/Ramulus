import DelaunayChains.IntegerCoordinates.CopyDirections

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open scoped Classical InnerProductSpace

variable {S : Finset Pt} {H : Set Pt} {p q : Pt}

def sideEnds (S : Finset Pt) (H : Set Pt) : Pt × Pt :=
  if h : IsHullSide S H then (h.eq_segment.choose.val, h.eq_segment.choose_spec.choose.val)
  else (0, 0)

theorem IsHullSide.ends_spec (h : IsHullSide S H) :
    (sideEnds S H).1 ≠ (sideEnds S H).2 ∧
      H = segment ℝ (sideEnds S H).1 (sideEnds S H).2 := by
  rw [sideEnds, dite_eq_left h]
  obtain ⟨hne, he⟩ := h.eq_segment.choose_spec.choose_spec
  exact ⟨Subtype.coe_ne_coe.mpr hne, he⟩

theorem IsHullSide.ends_mem (h : IsHullSide S H) :
    (sideEnds S H).1 ∈ S ∧ (sideEnds S H).2 ∈ S := by
  rw [sideEnds, dite_eq_left h]
  exact ⟨h.eq_segment.choose.property, h.eq_segment.choose_spec.choose.property⟩

def sideLength (S : Finset Pt) (H : Set Pt) : ℝ :=
  ‖(sideEnds S H).2 - (sideEnds S H).1‖

def sideTangent (S : Finset Pt) (H : Set Pt) : Pt :=
  NormedSpace.normalize ((sideEnds S H).2 - (sideEnds S H).1)

theorem IsHullSide.length_pos (h : IsHullSide S H) : 0 < sideLength S H :=
  norm_sub_pos_iff.mpr h.ends_spec.1.symm

theorem IsHullSide.norm_tangent (h : IsHullSide S H) : ‖sideTangent S H‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr h.ends_spec.1.symm)

theorem sideLength_smul_tangent (S : Finset Pt) (H : Set Pt) :
    sideLength S H • sideTangent S H = (sideEnds S H).2 - (sideEnds S H).1 :=
  NormedSpace.norm_smul_normalize _

theorem IsHullSide.inner_normal_tangent (h : IsHullSide S H) :
    ⟪sideNormal S H, sideTangent S H⟫_ℝ = 0 := by
  have ha := h.ends_spec.2.ge (left_mem_segment ..)
  have hb := h.ends_spec.2.ge (right_mem_segment ..)
  rw [sideTangent, NormedSpace.normalize, real_inner_smul_right,
    (h.inner_normal_eq_zero_iff ha (h.isExposed.subset hb)).mpr hb, mul_zero]

def sideParam (S : Finset Pt) (H : Set Pt) (p : Pt) : ℝ :=
  ‖p - (sideEnds S H).1‖ / sideLength S H

theorem IsHullSide.param_ends (h : IsHullSide S H) :
    sideParam S H (sideEnds S H).1 = 0 ∧ sideParam S H (sideEnds S H).2 = 1 := by
  constructor
  · rw [sideParam, sub_self, norm_zero, zero_div]
  exact div_self h.length_pos.ne'

theorem IsHullSide.param_spec (h : IsHullSide S H) (hp : p ∈ H) :
    sideParam S H p ∈ Set.Icc (0 : ℝ) 1 ∧
      p = (sideEnds S H).1 + (sideParam S H p * sideLength S H) • sideTangent S H := by
  rw [h.ends_spec.2, segment_eq_image'] at hp
  obtain ⟨s, hs, he⟩ := hp
  have heq : sideParam S H p = s := by
    rw [sideParam, ← he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1,
      ← sideLength, mul_div_cancel_right₀ _ h.length_pos.ne']
  rw [heq, mul_smul, sideLength_smul_tangent]
  exact ⟨hs, he.symm⟩

theorem IsHullSide.sub_eq_smul_tangent (h : IsHullSide S H) (hp : p ∈ H) (hq : q ∈ H) :
    q - p = (sideLength S H * (sideParam S H q - sideParam S H p)) • sideTangent S H := by
  conv_lhs => rw [(h.param_spec hq).2, (h.param_spec hp).2]
  rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_mul, mul_comm]

theorem IsHullSide.sideParam_injOn (h : IsHullSide S H) : Set.InjOn (sideParam S H) H := by
  intro p hp q hq he
  apply sub_eq_zero.mp
  rw [h.sub_eq_smul_tangent hq hp, he, sub_self, mul_zero, zero_smul]

def sideOffset (s : ℝ) : ℝ := s * (1 - s)

theorem IsHullSide.sideOffset_nonneg (h : IsHullSide S H) (hp : p ∈ H) :
    0 ≤ sideOffset (sideParam S H p) :=
  let hs := (h.param_spec hp).1
  mul_nonneg hs.1 (sub_nonneg.mpr hs.2)

theorem sideOffset_sub_linear (r s : ℝ) :
    sideOffset r - sideOffset s - (1 - 2 * s) * (r - s) = -(r - s) ^ 2 := by
  unfold sideOffset
  ring

end DelaunayChains.IntegerCoordinates
