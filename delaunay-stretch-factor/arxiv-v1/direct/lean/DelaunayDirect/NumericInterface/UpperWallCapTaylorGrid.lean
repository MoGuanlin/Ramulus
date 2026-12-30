module

public import DelaunayDirect.NumericInterface.UpperWallCapTaylor
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Data.Fin.SuccPred

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODE.TaylorGrid

variable {n : ℕ} {z : Fin (n + 1) → ℝ} {i : Fin n} {l r x : ℝ}

def cell (z : Fin (n + 1) → ℝ) (i : Fin n) : Set ℝ :=
  Icc (z i.castSucc) (z i.succ)

theorem cell_subset (hz : Monotone z) (i : Fin n) :
    cell z i ⊆ Icc (z 0) (z (Fin.last n)) :=
  Icc_subset_Icc (hz (Fin.zero_le _)) (hz (Fin.le_last _))

theorem iUnion_cell [NeZero n] (hz : Monotone z) :
    (⋃ i, cell z i) = Icc (z 0) (z (Fin.last n)) := by
  refine subset_antisymm (iUnion_subset (cell_subset hz)) ?_
  suffices ∀ j, Icc (z 0) (z j) ⊆ ⋃ i, cell z i from this _
  intro j
  induction j using Fin.induction with
  | zero =>
    exact (Icc_subset_Icc_right (hz (Fin.zero_le (0 : Fin n).succ))).trans
      (subset_iUnion (cell z) 0)
  | succ i ih =>
    exact Icc_subset_Icc_union_Icc.trans (union_subset ih (subset_iUnion (cell z) i))

def offsets (z : Fin (n + 1) → ℝ) (i : Fin n) (l r : ℝ) : Set ℝ :=
  Icc (max l (z i.castSucc) - z i.castSucc) (min r (z i.succ) - z i.castSucc)

theorem offsets_subset (z : Fin (n + 1) → ℝ) (i : Fin n) (l r : ℝ) :
    offsets z i l r ⊆ Icc 0 (z i.succ - z i.castSucc) :=
  Icc_subset_Icc (sub_nonneg.mpr (le_max_right _ _)) (sub_le_sub (min_le_right _ _) le_rfl)

theorem image_offsets (z : Fin (n + 1) → ℝ) (i : Fin n) (l r : ℝ) :
    (fun δ => z i.castSucc + δ) '' offsets z i l r = Icc l r ∩ cell z i := by
  rw [offsets, image_const_add_Icc, add_sub_cancel, add_sub_cancel, cell, Icc_inter_Icc]

theorem iUnion_image_offsets [NeZero n] (hz : Monotone z) (l r : ℝ) :
    (⋃ i, (fun δ => z i.castSucc + δ) '' offsets z i l r) =
      Icc l r ∩ Icc (z 0) (z (Fin.last n)) := by
  simp_rw [image_offsets]
  rw [← inter_iUnion, iUnion_cell hz]

def active (z : Fin (n + 1) → ℝ) (l r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => max l (z i.castSucc) ≤ min r (z i.succ)

theorem mem_active : i ∈ active z l r ↔ (offsets z i l r).Nonempty := by
  rw [active, Finset.mem_filter, and_iff_right (Finset.mem_univ _), offsets, nonempty_Icc,
    sub_le_sub_iff_right]

def BoundsAt (lo hi M : ℝ) (lower upper : ℕ → ℝ) (δ L H : ℝ) : Prop :=
  L ≤ taylorSum 13 lower δ - exp (M * δ) * ((hi - lo) / 2) ∧
    taylorSum 13 upper δ + exp (M * δ) * ((hi - lo) / 2) ≤ H

theorem BoundsAt.subset {lo hi M δ L H : ℝ} {lower upper : ℕ → ℝ}
    (h : BoundsAt lo hi M lower upper δ L H) :
    taylorEnclosure lo hi M lower upper δ ⊆ Icc L H :=
  Icc_subset_Icc h.1 h.2

def StepTest (U a b lo hi m M : ℝ) (lower upper : ℕ → ℝ) : Prop :=
  (∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, |G U t w| < 1) ∧
  (∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, denom U t w ≠ 0) ∧
  (∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, Gw U t w ∈ Icc m M) ∧
  (∀ k ≤ 12, flowCoeff U k (a, (lo + hi) / 2) ∈ Icc (lower k) (upper k)) ∧
  ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi,
    flowCoeff U 13 (t, w) ∈ Icc (lower 13) (upper 13)

def Tests (U : ℝ) (z lo hi : Fin (n + 1) → ℝ) (m M : Fin n → ℝ)
    (lower upper : Fin n → ℕ → ℝ) : Prop :=
  ∀ i : Fin n,
    StepTest U (z i.castSucc) (z i.succ) (lo i.castSucc) (hi i.castSucc)
      (m i) (M i) (lower i) (upper i) ∧
    BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i)
      (z i.succ - z i.castSucc) (lo i.succ) (hi i.succ)

def query (z lo hi : Fin (n + 1) → ℝ) (M : Fin n → ℝ) (lower upper : Fin n → ℕ → ℝ)
    (l r : ℝ) : Set ℝ :=
  ⋃ i : Fin n, ⋃ δ ∈ offsets z i l r,
    taylorEnclosure (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ

variable {lo hi : Fin (n + 1) → ℝ} {M : Fin n → ℝ} {lower upper : Fin n → ℕ → ℝ}

theorem query_subset_Icc {L H : ℝ}
    (hb : ∀ i : Fin n, ∀ δ ∈ offsets z i l r,
      BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ L H) :
    query z lo hi M lower upper l r ⊆ Icc L H :=
  iUnion_subset fun i => iUnion₂_subset fun δ hδ => (hb i δ hδ).subset

end ODE.TaylorGrid

namespace ODERootData

open ODE.TaylorGrid

variable (R : ODERootData)

theorem sigma_0_mem_rootBox :
    R.sigma_0 ∈ Icc (0.87683692369486865 - 1 / 10 ^ 11)
      (0.87683692369486865 + 1 / 10 ^ 11) := by
  rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq]
  exact R.box.2.1

variable {n : ℕ} {z lo hi : Fin (n + 1) → ℝ} {m M : Fin n → ℝ}
  {lower upper : Fin n → ℕ → ℝ} {δ l r : ℝ}
  (hz : Monotone z) (hf : z 0 = -R.D) (hl : z (Fin.last n) = R.p)
  (h₀ : R.sigma_0 ∈ Icc (lo 0) (hi 0)) (ht : Tests R.U_star z lo hi m M lower upper)
include hz hf hl ht

private theorem sigma_mem_taylorGrid_of_node (i : Fin n)
    (hs : R.sigma (z i.castSucc) ∈ Icc (lo i.castSucc) (hi i.castSucc))
    (hδ : δ ∈ Icc 0 (z i.succ - z i.castSucc)) :
    R.sigma (z i.castSucc + δ) ∈
      ODE.taylorEnclosure (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ := by
  have hcell := cell_subset hz i
  rw [hf, hl] at hcell
  obtain ⟨hv, hd, hb, hc, hr⟩ := (ht i).1
  exact R.sigma_mem_of_taylor hcell hs hv hd hb hc hr hδ

include h₀

theorem sigma_mem_taylorGrid_node (j : Fin (n + 1)) :
    R.sigma (z j) ∈ Icc (lo j) (hi j) := by
  induction j using Fin.induction with
  | zero =>
    rw [hf, R.initial]
    exact h₀
  | succ i ih =>
    have h := R.sigma_mem_taylorGrid_of_node hz hf hl ht i ih
      (right_mem_Icc.mpr (sub_nonneg.mpr (hz i.castSucc_le_succ)))
    rw [add_sub_cancel] at h
    exact (ht i).2.subset h

theorem sigma_mem_taylorGrid_offset (i : Fin n) (hδ : δ ∈ Icc 0 (z i.succ - z i.castSucc)) :
    R.sigma (z i.castSucc + δ) ∈
      ODE.taylorEnclosure (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ :=
  R.sigma_mem_taylorGrid_of_node hz hf hl ht i
    (R.sigma_mem_taylorGrid_node hz hf hl h₀ ht i.castSucc) hδ

variable [NeZero n]

theorem sigma_image_subset_taylorGrid_query (l r : ℝ) :
    R.sigma '' (Icc l r ∩ Icc (-R.D) R.p) ⊆ query z lo hi M lower upper l r := by
  have hcover := iUnion_image_offsets hz l r
  rw [hf, hl] at hcover
  rw [← hcover]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, δ, hδ, rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨δ, hδ,
    R.sigma_mem_taylorGrid_offset hz hf hl h₀ ht i (offsets_subset z i l r hδ)⟩⟩

theorem sigma_mapsTo_taylorGrid_query {L H : ℝ}
    (hb : ∀ i : Fin n, ∀ δ ∈ offsets z i l r,
      BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ L H) :
    MapsTo R.sigma (Icc l r ∩ Icc (-R.D) R.p) (Icc L H) :=
  mapsTo_iff_image_subset.mpr ((R.sigma_image_subset_taylorGrid_query hz hf hl h₀ ht l r).trans
    (query_subset_Icc hb))

end ODERootData

end DelaunayDirect
