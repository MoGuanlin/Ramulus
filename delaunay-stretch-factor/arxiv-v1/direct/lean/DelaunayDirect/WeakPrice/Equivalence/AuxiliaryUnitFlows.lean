module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryFlowIncidence
public import Mathlib.LinearAlgebra.AffineSpace.Dimension

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Module

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

def unitFlows : AffineSubspace ℝ (B.H.edgeSet → ℝ) :=
  AffineSubspace.comap (B.netOutflow p).toAffineMap
    {Pi.single B.source 1 - Pi.single B.target 1}

theorem mem_unitFlows_iff (f : B.H.edgeSet → ℝ) :
    f ∈ B.unitFlows p ↔ B.netOutflow p f = Pi.single B.source 1 - Pi.single B.target 1 := by
  rw [unitFlows, AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff,
    LinearMap.coe_toAffineMap]

theorem unitFlows_nonempty : (B.unitFlows p : Set (B.H.edgeSet → ℝ)).Nonempty := by
  have hb : Pi.single B.source 1 - Pi.single B.target 1 ∈ LinearMap.range (B.netOutflow p) := by
    rw [mem_range_netOutflow_iff]
    simp [Pi.single_apply, Finset.sum_sub_distrib]
  obtain ⟨f, hf⟩ := hb
  exact ⟨f, (B.mem_unitFlows_iff p f).mpr hf⟩

theorem unitFlows_ne_bot : B.unitFlows p ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot _).mp (B.unitFlows_nonempty p)

theorem direction_unitFlows : (B.unitFlows p).direction = B.circulations p := by
  have h := B.unitFlows_ne_bot p
  unfold unitFlows at h ⊢
  rw [AffineSubspace.direction_comap h, AffineSubspace.direction_singleton,
    LinearMap.toAffineMap_linear, Submodule.comap_bot, circulations]

variable {f : B.H.edgeSet → ℝ}

theorem add_mem_unitFlows_iff (hf : f ∈ B.unitFlows p) (c : B.H.edgeSet → ℝ) :
    f + c ∈ B.unitFlows p ↔ c ∈ B.circulations p := by
  rw [add_comm, ← direction_unitFlows]
  exact AffineSubspace.vadd_mem_iff_mem_direction c hf

theorem sub_mem_circulations_iff (hf : f ∈ B.unitFlows p) (g : B.H.edgeSet → ℝ) :
    g - f ∈ B.circulations p ↔ g ∈ B.unitFlows p := by
  rw [← direction_unitFlows]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hf g

theorem unitFlows_apply_surjective_iff (e : B.H.edgeSet) :
    (∀ a : ℝ, ∃ g ∈ B.unitFlows p, g e = a) ↔ ∃ c ∈ B.circulations p, c e ≠ 0 := by
  obtain ⟨f, hf⟩ := B.unitFlows_nonempty p
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := h (f e + 1)
    exact ⟨g - f, (B.sub_mem_circulations_iff p hf g).mpr hg, by simp [he]⟩
  · rintro ⟨c, hc, hne⟩ a
    refine ⟨f + ((a - f e) / c e) • c, (B.add_mem_unitFlows_iff p hf _).mpr
      ((B.circulations p).smul_mem _ hc), ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne, add_sub_cancel]

theorem finrank_direction_unitFlows (hs : n = 0 → 3 ≤ B.L + B.U) :
    finrank ℝ (B.unitFlows p).direction = n + 1 := by
  rw [direction_unitFlows, B.finrank_circulations p hs]

theorem finDim_unitFlows (hs : n = 0 → 3 ≤ B.L + B.U) :
    (B.unitFlows p).finDim = ↑(n + 1) := by
  rw [AffineSubspace.finDim_eq_finrank (B.unitFlows_ne_bot p),
    B.finrank_direction_unitFlows p hs]

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem finDim_unitFlows : (D.boundary.unitFlows D.develop).finDim = ↑(n + 1) :=
  D.boundary.finDim_unitFlows D.develop fun _ => D.three_le_size

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
