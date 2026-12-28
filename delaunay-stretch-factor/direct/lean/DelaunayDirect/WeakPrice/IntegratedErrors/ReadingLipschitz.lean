module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Trilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set
open scoped NNReal

namespace Secants

variable {g : ℝ → ℝ} {a b lo hi x y : ℝ}

theorem dist_le_mul (hs : Secants g a b lo hi) (hl : -hi ≤ lo)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (g x) (g y) ≤ hi * dist x y := by
  wlog hyx : y ≤ x generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this hy hx (le_of_not_ge hyx)
  obtain ⟨hlower, hupper⟩ := hs hy hx hyx
  have hd := sub_nonneg.mpr hyx
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hd, abs_le, ← neg_mul]
  exact ⟨(mul_le_mul_of_nonneg_right hl hd).trans hlower, hupper⟩

theorem lipschitzOnWith (hs : Secants g a b lo hi) (hl : -hi ≤ lo) :
    LipschitzOnWith hi.toNNReal g (Icc a b) :=
  LipschitzOnWith.of_dist_le' fun _ hx _ hy => hs.dist_le_mul hl hx hy

end Secants

variable {f : Params → ℝ} {V t k z ρ : ℝ}

namespace ReadingLaws

theorem lipschitzOnWith_k (hl : ReadingLaws f V) (ht : t ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    LipschitzOnWith 1 (fun k => f (t, k, z)) (Icc (-1) 1) := by
  simpa only [Real.toNNReal_one] using (hl.k_secants ht hz).lipschitzOnWith (by norm_num)

theorem lipschitzOnWith_z (hl : ReadingLaws f V) (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    LipschitzOnWith V.toNNReal (fun z => f (t, k, z)) (Icc 0 1) :=
  (hl.z_secants ht hk).lipschitzOnWith le_rfl

theorem lipschitzOnWith_of_angular (hl : ReadingLaws f V) {s : Set ℝ} {K : ℝ≥0}
    (hs : s ⊆ Icc 0 1)
    (ht : ∀ ⦃k z⦄, k ∈ Icc (-1) 1 → z ∈ Icc 0 1 →
      LipschitzOnWith K (fun t => f (t, k, z)) s) :
    LipschitzOnWith (K + 1 + V.toNNReal) f (s ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun P hP R hR => ?_
  have h₁ := (ht hP.2.1 hP.2.2).dist_le_mul _ hP.1 _ hR.1
  have h₂ := (hl.lipschitzOnWith_k (hs hR.1) hP.2.2).dist_le_mul _ hP.2.1 _ hR.2.1
  have h₃ := (hl.lipschitzOnWith_z (hs hR.1) hR.2.1).dist_le_mul _ hP.2.2 _ hR.2.2
  refine (dist_triangle4 (f P) (f (R.1, P.2)) (f (R.1, R.2.1, P.2.2)) (f R)).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  rw [NNReal.coe_add, NNReal.coe_add, add_mul, add_mul, Prod.dist_eq, Prod.dist_eq]
  gcongr
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

end ReadingLaws

open Grid

theorem NodalLaws.abs_tSlope_le {n : ℕ} {F : Node n → ℝ} (hf : NodalLaws F V)
    (i : Fin n) (j h : Fin (n + 1)) : |tSlope F i j h| ≤ 4 * n := by
  rw [tSlope, forwardSlope, unitNode_step, div_div_eq_mul_div, div_one, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg n)
  exact (add_le_add (hf.abs_le_two i.pos _) (hf.abs_le_two i.pos _)).trans (by norm_num)

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem interpolant_t_secants (hp : p.Feasible) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    Secants (fun t => p.interpolant (t, k, z)) 0 1 (-(4 * (m : ℝ) ^ 2)) (4 * (m : ℝ) ^ 2) := by
  refine trilinear_t_secants hp.grid_pos (fun i j h => abs_le.mp ?_) hk hz
  simpa only [Nat.cast_pow] using hp.toNodalLaws.abs_tSlope_le i j h

theorem abs_dt_interpolant_le (hp : p.Feasible) {P : Params} (hP : P ∈ Q) :
    |dt p.interpolant P| ≤ 4 * (m : ℝ) ^ 2 := by
  have hm : 0 ≤ 4 * (m : ℝ) ^ 2 := by positivity
  exact abs_le.mpr ((hp.interpolant_t_secants hP.2.1 hP.2.2).lineDeriv_mem
    ⟨neg_nonpos.mpr hm, hm⟩ _)

theorem lipschitzOnWith_interpolant_t (hp : p.Feasible) (hk : k ∈ Icc (-1) 1)
    (hz : z ∈ Icc 0 1) :
    LipschitzOnWith (4 * (m : ℝ) ^ 2).toNNReal (fun t => p.interpolant (t, k, z)) (Icc 0 1) :=
  (hp.interpolant_t_secants hk hz).lipschitzOnWith le_rfl

theorem absolutelyContinuousOnInterval_interpolant_t (hp : p.Feasible) (hk : k ∈ Icc (-1) 1)
    (hz : z ∈ Icc 0 1) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun t => p.interpolant (t, k, z)) a b :=
  ((hp.lipschitzOnWith_interpolant_t hk hz).mono
    (uIcc_subset_Icc ha hb)).absolutelyContinuousOnInterval

theorem lipschitzOnWith_interpolant (hp : p.Feasible) :
    LipschitzOnWith ((4 * (m : ℝ) ^ 2).toNNReal + 1 + p.V.toNNReal) p.interpolant Q :=
  hp.readingLaws.lipschitzOnWith_of_angular Subset.rfl
    (fun _ _ => hp.lipschitzOnWith_interpolant_t)

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
