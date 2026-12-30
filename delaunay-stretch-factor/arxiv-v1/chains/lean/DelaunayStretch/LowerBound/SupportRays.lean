module

public import DelaunayStretch.LowerBound.TerminalChords
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Side
open scoped InnerProductSpace

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {p q z w : Pt} {a b : ℝ}

def supportNormal : Fin 5 → Pt :=
  [railNormal upper (π / 2), railNormal upper 0.60, railNormal lower 1.08,
    railNormal lower (π - 1.08), railNormal upper (π - 0.60)].get

theorem norm_supportNormal (i : Fin 5) : ‖supportNormal i‖ = 1 := by
  fin_cases i <;> exact norm_railNormal _ _

theorem supportPoint_mem_railCurve (i : Fin 5) : supportPoint C hn i ∈ railCurve C n :=
  railPortion_subset C hn i ((supportPoint_mem_railPortion_iff C hn i i).mpr (Or.inl rfl))

theorem supportPoint_mem_diskUnion (i : Fin 5) :
    supportPoint C hn i ∈ (twoWingChain C n).diskUnion :=
  railCurve_subset_diskUnion C n (supportPoint_mem_railCurve C hn i)

theorem supportPoint_halfplane (i : Fin 5) (hp : p ∈ (twoWingChain C n).diskUnion) :
    0 ≤ ⟪supportPoint C hn i - p, supportNormal i⟫_ℝ := by
  have hs {s : Side} {B : ℝ} {x : Pt}
      (h : IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion x) :
      0 ≤ ⟪x - p, railNormal s B⟫_ℝ :=
    (isMaxOn_normalValue_iff_inner R s B).mp h p hp
  fin_cases i
  · exact hs (rootTop_support C hn).2
  · exact hs (upperRight_support C hn).2
  · exact hs (lowerRight_support C hn).2
  · exact hs (lowerLeft_support C hn).2
  · exact hs (upperLeft_support C hn).2

def supportRayPoint (i : Fin 5) (b : ℝ) : Pt :=
  supportPoint C hn i + b • supportNormal i

def supportRay (i : Fin 5) : Set Pt := supportRayPoint C hn i '' Ici 0

@[simp] theorem supportRayPoint_zero (i : Fin 5) :
    supportRayPoint C hn i 0 = supportPoint C hn i := by
  rw [supportRayPoint, zero_smul, add_zero]

theorem supportRayPoint_isometry (i : Fin 5) : Isometry (supportRayPoint C hn i) := by
  refine isometry_iff_dist_eq.mpr fun a b => ?_
  rw [supportRayPoint, supportRayPoint, dist_add_left, dist_eq_norm, ← sub_smul,
    norm_smul, norm_supportNormal, mul_one, Real.norm_eq_abs, Real.dist_eq]

theorem dist_supportRayPoint_base (i : Fin 5) (hb : 0 ≤ b) :
    dist (supportRayPoint C hn i b) (supportPoint C hn i) = b := by
  rw [← supportRayPoint_zero C hn i, (supportRayPoint_isometry C hn i).dist_eq,
    Real.dist_eq, sub_zero, abs_of_nonneg hb]

theorem supportRayPoint_mem_supportRay (i : Fin 5) (hb : 0 ≤ b) :
    supportRayPoint C hn i b ∈ supportRay C hn i :=
  mem_image_of_mem _ hb

def IsRayBase (p z : Pt) : Prop :=
  (p ∈ (twoWingChain C n).diskUnion ∧ z = p) ∨
    ∃ i, p = supportPoint C hn i ∧ z ∈ supportRay C hn i

namespace IsRayBase

variable {C hn}

theorem fixed (hp : p ∈ (twoWingChain C n).diskUnion) : IsRayBase C hn p p :=
  Or.inl ⟨hp, rfl⟩

theorem of_mem_supportRay {i : Fin 5} (hz : z ∈ supportRay C hn i) :
    IsRayBase C hn (supportPoint C hn i) z :=
  Or.inr ⟨i, rfl, hz⟩

theorem mem_diskUnion (h : IsRayBase C hn p z) : p ∈ (twoWingChain C n).diskUnion := by
  rcases h with ⟨hp, _⟩ | ⟨i, rfl, _⟩
  · exact hp
  · exact supportPoint_mem_diskUnion C hn i

theorem inner_nonneg (h : IsRayBase C hn p z) (hq : q ∈ (twoWingChain C n).diskUnion) :
    0 ≤ ⟪p - q, z - p⟫_ℝ := by
  rcases h with ⟨_, rfl⟩ | ⟨i, rfl, b, hb, rfl⟩
  · rw [sub_self, inner_zero_right]
  · rw [supportRayPoint, add_sub_cancel_left, real_inner_smul_right]
    exact mul_nonneg hb (supportPoint_halfplane C hn i hq)

theorem dist_sq_le (hp : IsRayBase C hn p z) (hq : IsRayBase C hn q w) :
    dist p q ^ 2 + ‖(z - p) - (w - q)‖ ^ 2 ≤ dist z w ^ 2 := by
  have hc : 0 ≤ ⟪p - q, (z - p) - (w - q)⟫_ℝ := by
    have h := hq.inner_nonneg hp.mem_diskUnion
    rw [← neg_sub p q, inner_neg_left] at h
    rw [inner_sub_right, sub_nonneg]
    exact (neg_nonneg.mp h).trans (hp.inner_nonneg hq.mem_diskUnion)
  have he : z - w = (p - q) + ((z - p) - (w - q)) := by
    rw [sub_sub_sub_comm z p w q, add_sub_cancel]
  rw [dist_eq_norm, dist_eq_norm, he, norm_add_sq_real]
  exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg zero_le_two hc)) _

theorem dist_le (hp : IsRayBase C hn p z) (hq : IsRayBase C hn q w) :
    dist p q ≤ dist z w :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (hp.dist_sq_le hq))

theorem unique (hp : IsRayBase C hn p z) (hq : IsRayBase C hn q z) : p = q :=
  dist_le_zero.mp ((hp.dist_le hq).trans_eq (dist_self z))

end IsRayBase

theorem isRayBase_supportRayPoint (i : Fin 5) (hb : 0 ≤ b) :
    IsRayBase C hn (supportPoint C hn i) (supportRayPoint C hn i b) :=
  .of_mem_supportRay (supportRayPoint_mem_supportRay C hn i hb)

theorem supportRayPoint_dist_sq_le (i : Fin 5) (hb : 0 ≤ b)
    (hp : p ∈ (twoWingChain C n).diskUnion) :
    dist (supportPoint C hn i) p ^ 2 + b ^ 2 ≤ dist (supportRayPoint C hn i b) p ^ 2 := by
  have h := (isRayBase_supportRayPoint C hn i hb).dist_sq_le (.fixed hp)
  rwa [sub_self, sub_zero, ← dist_eq_norm, dist_supportRayPoint_base C hn i hb] at h

end DelaunayStretch.LowerBound.TwoWingChain
