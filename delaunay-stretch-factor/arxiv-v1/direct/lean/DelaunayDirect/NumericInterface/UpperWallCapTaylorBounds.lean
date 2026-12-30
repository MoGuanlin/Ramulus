module

public import DelaunayDirect.NumericInterface.UpperWallCapTaylorGrid

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODE.TaylorGrid

section Interval

variable {u v δ lo hi M L H : ℝ} {lower upper : ℕ → ℝ}

private theorem mul_mem_endpoints (hδ : δ ∈ Icc u v) (c : ℝ) :
    δ * c ∈ Icc (min (u * c) (v * c)) (max (u * c) (v * c)) := by
  rcases le_total 0 c with hc | hc
  · exact mem_uIcc_of_le (mul_le_mul_of_nonneg_right hδ.1 hc)
      (mul_le_mul_of_nonneg_right hδ.2 hc)
  · exact mem_uIcc_of_ge (mul_le_mul_of_nonpos_right hδ.2 hc)
      (mul_le_mul_of_nonpos_right hδ.1 hc)

theorem pow_mul_mem_endpoints (hu : 0 ≤ u) (hδ : δ ∈ Icc u v) (k : ℕ) (c : ℝ) :
    δ ^ k * c ∈ Icc (min (u ^ k * c) (v ^ k * c)) (max (u ^ k * c) (v ^ k * c)) :=
  mul_mem_endpoints ⟨pow_le_pow_left₀ hu hδ.1 k, pow_le_pow_left₀ (hu.trans hδ.1) hδ.2 k⟩ c

theorem taylorSum_mem_endpoints (hu : 0 ≤ u) (hδ : δ ∈ Icc u v) (n : ℕ) (c : ℕ → ℝ) :
    taylorSum n c δ ∈ Icc
      (∑ k ∈ Finset.range (n + 1), min (u ^ k * c k) (v ^ k * c k))
      (∑ k ∈ Finset.range (n + 1), max (u ^ k * c k) (v ^ k * c k)) :=
  ⟨Finset.sum_le_sum fun k _ => (pow_mul_mem_endpoints hu hδ k (c k)).1,
   Finset.sum_le_sum fun k _ => (pow_mul_mem_endpoints hu hδ k (c k)).2⟩

theorem exp_error_le_endpoints (hlo : lo ≤ hi) (hδ : δ ∈ Icc u v) (M : ℝ) :
    exp (M * δ) * ((hi - lo) / 2) ≤ exp (max (M * u) (M * v)) * ((hi - lo) / 2) := by
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    (div_nonneg (sub_nonneg.mpr hlo) zero_le_two)
  simpa only [mul_comm M] using (mul_mem_endpoints hδ M).2

def intervalBounds (lo hi M : ℝ) (lower upper : ℕ → ℝ) (u v : ℝ) : ℝ × ℝ :=
  let e := exp (max (M * u) (M * v)) * ((hi - lo) / 2)
  ((∑ k ∈ Finset.range 14, min (u ^ k * lower k) (v ^ k * lower k)) - e,
   (∑ k ∈ Finset.range 14, max (u ^ k * upper k) (v ^ k * upper k)) + e)

theorem boundsAt_intervalBounds (hlo : lo ≤ hi) (hu : 0 ≤ u) (hδ : δ ∈ Icc u v) :
    BoundsAt lo hi M lower upper δ (intervalBounds lo hi M lower upper u v).1
      (intervalBounds lo hi M lower upper u v).2 := by
  have he := exp_error_le_endpoints hlo hδ M
  exact ⟨sub_le_sub (taylorSum_mem_endpoints hu hδ 13 lower).1 he,
    add_le_add (taylorSum_mem_endpoints hu hδ 13 upper).2 he⟩

theorem BoundsAt.mono {L' H' : ℝ} (h : BoundsAt lo hi M lower upper δ L H)
    (hL : L' ≤ L) (hH : H ≤ H') : BoundsAt lo hi M lower upper δ L' H' :=
  ⟨hL.trans h.1, h.2.trans hH⟩

end Interval

variable {n : ℕ} {z lo hi : Fin (n + 1) → ℝ} {M : Fin n → ℝ}
  {lower upper : Fin n → ℕ → ℝ} {l r x δ L H : ℝ} {i : Fin n}

def cellBounds (z lo hi : Fin (n + 1) → ℝ) (M : Fin n → ℝ) (lower upper : Fin n → ℕ → ℝ)
    (l r : ℝ) (i : Fin n) : ℝ × ℝ :=
  intervalBounds (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i)
    (max l (z i.castSucc) - z i.castSucc) (min r (z i.succ) - z i.castSucc)

theorem boundsAt_cellBounds (hlo : lo i.castSucc ≤ hi i.castSucc) (hδ : δ ∈ offsets z i l r) :
    BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ
      (cellBounds z lo hi M lower upper l r i).1 (cellBounds z lo hi M lower upper l r i).2 :=
  boundsAt_intervalBounds hlo (sub_nonneg.mpr (le_max_right _ _)) hδ

def CellTest (z lo hi : Fin (n + 1) → ℝ) (M : Fin n → ℝ) (lower upper : Fin n → ℕ → ℝ)
    (l r : ℝ) (i : Fin n) (L H : ℝ) : Prop :=
  L ≤ (cellBounds z lo hi M lower upper l r i).1 ∧
    (cellBounds z lo hi M lower upper l r i).2 ≤ H

theorem CellTest.boundsAt (h : CellTest z lo hi M lower upper l r i L H)
    (hlo : lo i.castSucc ≤ hi i.castSucc) (hδ : δ ∈ offsets z i l r) :
    BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ L H :=
  (boundsAt_cellBounds hlo hδ).mono h.1 h.2

theorem boundsAt_of_cellTests {L H : Fin n → ℝ} (hnode : ∀ j, lo j ≤ hi j)
    (hb : ∀ i ∈ active z l r, CellTest z lo hi M lower upper l r i (L i) (H i)) :
    ∀ i : Fin n, ∀ δ ∈ offsets z i l r,
      BoundsAt (lo i.castSucc) (hi i.castSucc) (M i) (lower i) (upper i) δ (L i) (H i) :=
  fun i δ hδ => (hb i (mem_active.mpr ⟨δ, hδ⟩)).boundsAt (hnode i.castSucc) hδ

end ODE.TaylorGrid

namespace ODERootData

open ODE.TaylorGrid

variable (R : ODERootData) {n : ℕ} {z lo hi : Fin (n + 1) → ℝ} {m M : Fin n → ℝ}
  {lower upper : Fin n → ℕ → ℝ} {l r : ℝ}
  (hz : Monotone z) (hf : z 0 = -R.D) (hl : z (Fin.last n) = R.p)
  (h₀ : R.sigma_0 ∈ Icc (lo 0) (hi 0)) (ht : Tests R.U_star z lo hi m M lower upper)
include hz hf hl h₀ ht

theorem taylorGrid_lo_le_hi (j : Fin (n + 1)) : lo j ≤ hi j := by
  have hj := R.sigma_mem_taylorGrid_node hz hf hl h₀ ht j
  exact hj.1.trans hj.2

variable [NeZero n]

theorem sigma_mapsTo_taylorGrid_query_of_cellTests {L H : ℝ}
    (hb : ∀ i ∈ active z l r, CellTest z lo hi M lower upper l r i L H) :
    MapsTo R.sigma (Icc l r ∩ Icc (-R.D) R.p) (Icc L H) :=
  R.sigma_mapsTo_taylorGrid_query hz hf hl h₀ ht
    (boundsAt_of_cellTests (L := fun _ => L) (H := fun _ => H)
      (R.taylorGrid_lo_le_hi hz hf hl h₀ ht) hb)

end ODERootData

end DelaunayDirect
