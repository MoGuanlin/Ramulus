module

public import DelaunayStretch.UpperBound.SignedCircleCosts.ParallelDerivatives
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Filter
open scoped InnerProductSpace Topology

variable {L p h ρ : ℝ}

theorem norm_horizontal (hL : 0 ≤ L) : ‖(!₂[L, 0] : Pt)‖ = L := by
  apply (sq_eq_sq₀ (norm_nonneg _) hL).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem hasDerivAt_norm_of_horizontal {Z : ℝ → Pt} {V : Pt} {t : ℝ}
    (hd : HasDerivAt Z V t) (hz : Z t = !₂[L, 0]) (hL : 0 < L) :
    HasDerivAt (fun s => ‖Z s‖) (x V) t := by
  have hn : ‖Z t‖ = L := by rw [hz, norm_horizontal hL.le]
  have hi : ⟪Z t, V⟫_ℝ = L * x V := by
    simp [hz, PiLp.inner_apply, Fin.sum_univ_two, x, mul_comm]
  have hs := hd.norm_sq.sqrt (show ‖Z t‖ ^ 2 ≠ 0 by rw [hn]; positivity)
  simp only [sqrt_sq (norm_nonneg _)] at hs
  rw [hi, hn, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos zero_lt_two hL).ne'] at hs
  exact hs

def insertionLength (L p ℓ : ℝ) : ℝ :=
  ‖(!₂[L, 0] : Pt) + ℓ • (!₂[cos p, sin p] : Pt)‖

@[simp] theorem insertionLength_zero (hL : 0 ≤ L) (p : ℝ) :
    insertionLength L p 0 = L := by
  simp [insertionLength, norm_horizontal hL]

theorem hasDerivAt_insertionLength_zero (hL : 0 < L) (p : ℝ) :
    HasDerivAt (insertionLength L p) (cos p) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (!₂[cos p, sin p] : Pt)).const_add
    (!₂[L, 0] : Pt)
  rw [one_smul] at hd
  exact hasDerivAt_norm_of_horizontal hd (by simp) hL

theorem hasDerivAt_insertionExcess_zero (hh : 0 < h) (hL : 0 < L) (ρ p : ℝ) :
    HasDerivAt (fun ℓ => parallelRail h ℓ / ρ - insertionLength L p ℓ)
      (1 / ρ - cos p) 0 := by
  have hf := (hasDerivAt_parallelRail hh 0).differentiableAt.hasDerivAt
  rw [deriv_parallelRail_zero hh] at hf
  exact (hf.div_const ρ).fun_sub (hasDerivAt_insertionLength_zero hL p)

theorem insertion_max_iff {P : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hP : P = ρ * L) :
    IsLocalMaxOn (fun ℓ => parallelRail h ℓ / ρ - insertionLength L p ℓ) (Ici 0) 0 ↔
      ∀ᶠ ℓ in 𝓝[>] 0, P + parallelRail h ℓ ≤ ρ * insertionLength L p ℓ := by
  rw [IsLocalMaxOn, IsMaxFilter, ← insert_Ioi, nhdsWithin_insert, eventually_sup,
    eventually_pure, and_iff_right le_rfl]
  apply eventually_congr
  filter_upwards with ℓ
  rw [parallelRail_zero, zero_div, insertionLength_zero hL.le, zero_sub, sub_le_iff_le_add,
    div_le_iff₀ hρ, hP]
  constructor <;> intro hle <;> linarith only [hle]

theorem one_div_le_cos_of_insertion_max (hh : 0 < h) (hL : 0 < L)
    (hmax : IsLocalMaxOn (fun ℓ => parallelRail h ℓ / ρ - insertionLength L p ℓ)
      (Ici 0) 0) : 1 / ρ ≤ cos p := by
  have ht : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
    mem_posTangentConeAt_of_segment_subset ((convex_Ici _).segment_subset le_rfl (by simp))
  have hd := (hasDerivAt_insertionExcess_zero hh hL ρ p).hasDerivWithinAt (s := Ici 0)
  apply sub_nonpos.mp
  simpa using hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt ht

end DelaunayStretch.SignedCircleCosts
