module

public import DelaunayStretch.Criticality.EndpointExclusion

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set
open scoped Topology

theorem dist_axis_projection (p : Pt) : dist p !₂[x p, 0] = |y p| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq_coordinates, sq_abs]
  change (x p - x p) ^ 2 + (y p - 0) ^ 2 = _
  simp

namespace DiskChain

variable {n : ℕ} {i : Fin (n + 1)} {C : ℕ → DiskChain n} {A : AxialData n}
  {O : Fin (n + 1) → Disk} {r : ℝ} {o : Pt}

theorem exists_incident_gate (hn : 0 < n) (i : Fin (n + 1)) :
    ∃ j : Fin n, i = j.castSucc ∨ i = j.succ := by
  cases i using Fin.cases with
  | zero => exact ⟨⟨0, hn⟩, Or.inl rfl⟩
  | succ j => exact ⟨j, Or.inr rfl⟩

namespace IsNormalized

variable {D : DiskChain n} (h : D.IsNormalized)
include h

theorem shortSide_gate_bounds (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) :
    let p := D.pos (.gate j (D.disk i).shortSide)
    x p ∈ Icc (0 : ℝ) 1 ∧ |y p| ≤ (D.disk i).radius - |y (D.disk i).center| := by
  have hs := D.tag_height_nonneg j.castSucc.succ (D.disk i).shortSide
  rw [tag_gate] at hs
  obtain ⟨hx, hy⟩ := (D.disk i).shortSide_bounds
    (Metric.sphere_subset_closedBall (D.gate_on_incident j hi _)) hs
  exact ⟨Icc_subset_Icc (h.axial_mem i).1.1 (h.axial_mem i).2.2 hx, hy⟩

theorem radius_le_of_gap {δ : ℝ} (hδ : 0 < δ)
    (hg : δ ≤ (D.disk i).radius - |y (D.disk i).center|) :
    (D.disk i).radius ≤ 1 / 4 / δ := by
  have hy := D.abs_y_center_lt_radius i
  have hw := (D.disk i).axialLeft_lt_axialRight_iff.mpr hy
  have hw₂ := (sq_le_sq₀ (sub_nonneg.mpr hw.le) zero_le_one).mpr
    ((D.axial_width_le_L i).trans_eq h.L_eq_one)
  rw [one_pow] at hw₂
  rw [(D.disk i).radius_sub_abs_y_center_eq hy.le,
    le_div_iff₀ (add_pos_of_pos_of_nonneg (D.disk i).radius_pos (abs_nonneg _))] at hg
  rw [le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hδ.le).trans
    (hg.trans (div_le_div_of_nonneg_right hw₂ (by norm_num)))

end IsNormalized

structure HasDiskLimits (C : ℕ → DiskChain n) (A : AxialData n) (O : Fin (n + 1) → Disk) :
    Prop extends axial : HasAxialLimit C A where
  finite : ∀ i, FiniteDiskLimit C A i (O i).radius (O i).center
  abs_y_center_lt_radius : ∀ i, |y (O i).center| < (O i).radius

namespace HasDiskLimits

variable (h : HasDiskLimits C A O)
include h

theorem subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) : HasDiskLimits (C ∘ φ) A O :=
  ⟨h.axial.subseq hφ, fun i => (h.finite i).subseq hφ, h.abs_y_center_lt_radius⟩

theorem tendsto_center (i : Fin (n + 1)) :
    Tendsto (fun k => ((C k).disk i).center) atTop (𝓝 (O i).center) :=
  (h.finite i).tendsto_center

theorem tendsto_radius (i : Fin (n + 1)) :
    Tendsto (fun k => ((C k).disk i).radius) atTop (𝓝 (O i).radius) :=
  (h.finite i).tendsto_radius

theorem axial_ends (i : Fin (n + 1)) :
    (O i).axialLeft = A.left i ∧ (O i).axialRight = A.right i := by
  obtain ⟨hx, hy⟩ := tendsto_pt_iff.mp (h.tendsto_center i)
  have hw := (((h.tendsto_radius i).pow 2).sub (hy.pow 2)).sqrt
  exact ⟨tendsto_nhds_unique (hx.sub hw) (h.tendsto_left i),
    tendsto_nhds_unique (hx.add hw) (h.tendsto_right i)⟩

theorem axial_lt (i : Fin (n + 1)) : A.left i < A.right i := by
  rw [← (h.axial_ends i).1, ← (h.axial_ends i).2]
  exact (O i).axialLeft_lt_axialRight_iff.mpr (h.abs_y_center_lt_radius i)

theorem mem_circle {p : ℕ → Pt} {q : Pt} (hp : Tendsto p atTop (𝓝 q))
    (hon : ∀ k, p k ∈ ((C k).disk i).circle) : q ∈ (O i).circle :=
  ((O i).mem_circle q).mpr ((h.finite i).dist_eq_radius hp hon)

end HasDiskLimits

end DiskChain
end DelaunayStretch
