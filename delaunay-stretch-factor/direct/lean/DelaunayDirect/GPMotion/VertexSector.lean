module

public import DelaunayDirect.GPMotion.VertexAngleSum
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter Topology

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle} {i u v : S}
    {d : Pt}

def vertexSector (T : Triangle) (i : S) : Set Pt :=
  {d | ∃ t : ℝ, 0 < t ∧ t • d + i.val ∈ T.region}

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T i.val)

include h

theorem coord_add_vertex {j : Fin 3} (hj : j ≠ 0) (d : Pt) :
    h.basis.coord j (d + i.val) = (h.basis.coord j).linear d := by
  change h.basis.coord j (d +ᵥ h.basis 0) = _
  rw [AffineMap.map_vadd, h.basis.coord_apply_ne hj, vadd_eq_add, add_zero]

theorem eventually_mem_region_iff_vertexCoords :
    ∀ᶠ d in 𝓝 (0 : Pt), d + i.val ∈ T.region ↔
      0 ≤ (h.basis.coord 1).linear d ∧ 0 ≤ (h.basis.coord 2).linear d := by
  have hp : 0 < h.basis.coord 0 ((0 : Pt) + i.val) := by
    rw [zero_add, h.coord_third]
    exact zero_lt_one
  have hc : Continuous fun d : Pt => h.basis.coord 0 (d + i.val) :=
    (continuous_barycentric_coord h.basis 0).comp (continuous_id.add continuous_const)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with d hd
  rw [h.mem_region_iff, Fin.forall_fin_succ, Fin.forall_fin_two, and_iff_right (le_of_lt hd)]
  change 0 ≤ h.basis.coord 1 (d + i.val) ∧ 0 ≤ h.basis.coord 2 (d + i.val) ↔ _
  rw [h.coord_add_vertex (by decide : (1 : Fin 3) ≠ 0),
    h.coord_add_vertex (by decide : (2 : Fin 3) ≠ 0)]

theorem mem_vertexSector_iff_coord :
    d ∈ vertexSector T i ↔
      0 ≤ (h.basis.coord 1).linear d ∧ 0 ≤ (h.basis.coord 2).linear d := by
  have step (j : Fin 3) (hj : j ≠ 0) (t : ℝ) (ht : 0 < t) :
      0 ≤ h.basis.coord j (t • d + i.val) ↔ 0 ≤ (h.basis.coord j).linear d := by
    rw [h.coord_add_vertex hj, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left ht]
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨(step 1 (by decide) t ht).mp (h.mem_region_iff.mp hz 1),
      (step 2 (by decide) t ht).mp (h.mem_region_iff.mp hz 2)⟩
  · rintro ⟨hu, hv⟩
    have hc : Continuous fun t : ℝ => t • d := continuous_id.smul continuous_const
    have hs := hc.tendsto' 0 0 (zero_smul ℝ d)
    obtain ⟨t, ht, he⟩ := (hs.eventually h.eventually_mem_region_iff_vertexCoords).exists_gt
    exact ⟨t, ht, he.mpr (by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_nonneg ht.le hu, mul_nonneg ht.le hv⟩)⟩

theorem eventually_mem_region_iff_vertexSector :
    ∀ᶠ d in 𝓝 (0 : Pt), d + i.val ∈ T.region ↔ d ∈ vertexSector T i :=
  h.eventually_mem_region_iff_vertexCoords.mono fun _ hd =>
    hd.trans h.mem_vertexSector_iff_coord.symm

theorem vertexSector_eq :
    vertexSector T i = (h.basis.coord 1).linear ⁻¹' Set.Ici 0 ∩
      (h.basis.coord 2).linear ⁻¹' Set.Ici 0 :=
  Set.ext fun _ => h.mem_vertexSector_iff_coord

theorem isClosed_vertexSector : IsClosed (vertexSector T i) := by
  rw [h.vertexSector_eq]
  exact (isClosed_Ici.preimage (h.basis.coord 1).linear.continuous_of_finiteDimensional).inter
    (isClosed_Ici.preimage (h.basis.coord 2).linear.continuous_of_finiteDimensional)

theorem mem_interior_vertexSector_iff_coord :
    d ∈ interior (vertexSector T i) ↔
      0 < (h.basis.coord 1).linear d ∧ 0 < (h.basis.coord 2).linear d := by
  have he (j : Fin 3) := (AffineMap.isOpenMap_linear_iff.mpr
    (isOpenMap_barycentric_coord h.basis j)).preimage_interior_eq_interior_preimage
      (h.basis.coord j).linear.continuous_of_finiteDimensional (Set.Ici 0)
  rw [h.vertexSector_eq, interior_inter, ← he 1, ← he 2, interior_Ici]
  rfl

theorem eq_smul_add_smul_vertexCoords (d : Pt) :
    d = (h.basis.coord 1).linear d • (u.val - i.val) +
      (h.basis.coord 2).linear d • (v.val - i.val) := by
  have hs := h.basis.sum_coord_apply_eq_one (d + i.val)
  have he := h.basis.linear_combination_coord_eq_self (d + i.val)
  rw [Fin.sum_univ_three, add_assoc] at hs
  rw [Fin.sum_univ_three, eq_sub_of_add_eq hs,
    h.coord_add_vertex (by decide : (1 : Fin 3) ≠ 0),
    h.coord_add_vertex (by decide : (2 : Fin 3) ≠ 0)] at he
  rw [← add_left_inj i.val, ← he]
  change _ • i.val + _ • u.val + _ • v.val = _
  module

theorem vertexCoords_smul_add_smul (a b : ℝ) :
    let w := a • (u.val - i.val) + b • (v.val - i.val)
    (h.basis.coord 1).linear w = a ∧ (h.basis.coord 2).linear w = b := by
  have he (j k : Fin 3) : (h.basis.coord j).linear (h.basis k - h.basis 0) =
      (if j = k then 1 else 0) - (if j = 0 then 1 else 0) := by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, h.basis.coord_apply,
      h.basis.coord_apply]
  let w := a • (h.basis 1 - h.basis 0) + b • (h.basis 2 - h.basis 0)
  change (h.basis.coord 1).linear w = a ∧ (h.basis.coord 2).linear w = b
  simp only [w, map_add, map_smul, he]
  norm_num

private theorem exists_vertexCoords_iff (P : ℝ → Prop) :
    (∃ a b : ℝ, P a ∧ P b ∧ d = a • (u.val - i.val) + b • (v.val - i.val)) ↔
      P ((h.basis.coord 1).linear d) ∧ P ((h.basis.coord 2).linear d) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨he, hf⟩ := h.vertexCoords_smul_add_smul a b
    rw [he, hf]
    exact ⟨ha, hb⟩
  · exact fun hd => ⟨_, _, hd.1, hd.2, h.eq_smul_add_smul_vertexCoords d⟩

theorem mem_vertexSector_iff :
    d ∈ vertexSector T i ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      d = a • (u.val - i.val) + b • (v.val - i.val) :=
  h.mem_vertexSector_iff_coord.trans (h.exists_vertexCoords_iff (0 ≤ ·)).symm

theorem mem_interior_vertexSector_iff :
    d ∈ interior (vertexSector T i) ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      d = a • (u.val - i.val) + b • (v.val - i.val) :=
  h.mem_interior_vertexSector_iff_coord.trans (h.exists_vertexCoords_iff (0 < ·)).symm

theorem mem_frontier_vertexSector_iff :
    d ∈ frontier (vertexSector T i) ↔
      SameRay ℝ d (u.val - i.val) ∨ SameRay ℝ d (v.val - i.val) := by
  rw [h.isClosed_vertexSector.frontier_eq, Set.mem_sdiff, h.mem_vertexSector_iff_coord,
    h.mem_interior_vertexSector_iff_coord]
  constructor
  · rintro ⟨⟨hu, hv⟩, hn⟩
    rcases hu.eq_or_lt with he | hp
    · right
      have hd := h.eq_smul_add_smul_vertexCoords d
      rw [← he, zero_smul, zero_add] at hd
      exact hd.symm ▸ SameRay.sameRay_nonneg_smul_left _ hv
    · left
      have he := hv.eq_or_lt.resolve_right (fun hq => hn ⟨hp, hq⟩)
      have hd := h.eq_smul_add_smul_vertexCoords d
      rw [← he, zero_smul, add_zero] at hd
      exact hd.symm ▸ SameRay.sameRay_nonneg_smul_left _ hu
  · rintro (hr | hr)
    · obtain ⟨a, ha, rfl⟩ := hr.exists_nonneg_right
        (sub_ne_zero.mpr (Subtype.val_injective.ne h.rotate.ne.symm))
      have he := h.vertexCoords_smul_add_smul a 0
      simp only [zero_smul, add_zero] at he
      rw [he.1, he.2]
      simp [ha]
    · obtain ⟨b, hb, rfl⟩ := hr.exists_nonneg_right
        (sub_ne_zero.mpr (Subtype.val_injective.ne h.rotate.rotate.ne))
      have he := h.vertexCoords_smul_add_smul 0 b
      simp only [zero_smul, zero_add] at he
      rw [he.1, he.2]
      simp [hb]

end IncidentTriangle

end DelaunayDirect.GPMotion
