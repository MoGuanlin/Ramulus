import DelaunayDirect.SaturatedTrials.SlackVariation
import DelaunayDirect.SaturatedTrials.NormDerivatives

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology

noncomputable section

variable {m : ℕ}

namespace Pattern

variable (P : Pattern m) (b : Fin (m + 2) → ℝ)

def affineSinRate (t : ℝ) :=
  ∑ i, P.coeff i * cos (P.φ i + t * b i) * b i

def affineCosRate (t : ℝ) :=
  -∑ i, P.coeff i * sin (P.φ i + t * b i) * b i

theorem hasDerivAt_affineVector_fst (t : ℝ) :
    HasDerivAt (fun s => (P.affineVector b s).1) (P.affineSinRate b t) t := by
  simp only [affineVector, vectorSum, affineSinRate]
  refine HasDerivAt.fun_sum (A := fun i s => P.coeff i * sin (P.φ i + s * b i)) ?_
  intro i _
  have hd := (hasDerivAt_mul_const (x := t) (b i)).const_add (P.φ i)
  exact (hd.sin.const_mul _).congr_deriv (mul_assoc _ _ _).symm

theorem hasDerivAt_affineVector_snd (t : ℝ) :
    HasDerivAt (fun s => (P.affineVector b s).2) (P.affineCosRate b t) t := by
  simp only [affineVector, vectorSum, affineCosRate, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i s => P.coeff i * cos (P.φ i + s * b i)) ?_
  intro i _
  have hd := (hasDerivAt_mul_const (x := t) (b i)).const_add (P.φ i)
  refine (hd.cos.const_mul _).congr_deriv ?_
  ring

theorem hasDerivAt_affineSinRate :
    HasDerivAt (P.affineSinRate b) (-(∑ i, P.coeff i * sin (P.φ i) * (b i) ^ 2)) 0 := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => P.coeff i * cos (P.φ i + t * b i) * b i) ?_
  intro i _
  have hd := (hasDerivAt_mul_const (x := 0) (b i)).const_add (P.φ i)
  refine ((hd.cos.const_mul _).mul_const _).congr_deriv ?_
  rw [zero_mul, add_zero]
  ring

theorem hasDerivAt_affineCosRate :
    HasDerivAt (P.affineCosRate b) (-(∑ i, P.coeff i * cos (P.φ i) * (b i) ^ 2)) 0 := by
  unfold affineCosRate
  refine HasDerivAt.fun_neg (HasDerivAt.fun_sum
    (A := fun i t => P.coeff i * sin (P.φ i + t * b i) * b i) ?_)
  intro i _
  have hd := (hasDerivAt_mul_const (x := 0) (b i)).const_add (P.φ i)
  refine ((hd.sin.const_mul _).mul_const _).congr_deriv ?_
  rw [zero_mul, add_zero]
  ring

def velocityMean := (∑ i, P.coeff i * sin (P.φ i) * b i) / P.X

variable {P}

theorem Strict.affineX_derivatives (hp : P.Strict) :
    HasDerivAt (P.affineX b) (∑ i, P.coeff i * cos (P.φ i) * b i) 0 ∧
    HasDerivAt (deriv (P.affineX b))
      (-(∑ i, P.coeff i * sin (P.φ i) * (b i) ^ 2) +
        (∑ i, P.coeff i * sin (P.φ i) * b i) ^ 2 / P.X) 0 := by
  have h₁ : 0 < (P.affineVector b 0).1 := by rw [hp.affineVector_zero]; exact hp.X_pos
  have h₂ : (P.affineVector b 0).2 = 0 := by rw [hp.affineVector_zero]
  have hd := balanced_norm_derivatives
    (Eventually.of_forall (P.hasDerivAt_affineVector_fst b))
    (Eventually.of_forall (P.hasDerivAt_affineVector_snd b))
    (P.hasDerivAt_affineSinRate b) (P.hasDerivAt_affineCosRate b) h₁ h₂
  unfold affineX
  simpa only [hp.affineVector_zero, affineSinRate, affineCosRate, zero_mul, add_zero,
    neg_sq] using hd

theorem Strict.velocity_variance (hp : P.Strict) :
    (∑ i, P.coeff i * sin (P.φ i) * (b i - P.velocityMean b) ^ 2) =
      (∑ i, P.coeff i * sin (P.φ i) * (b i) ^ 2) -
        (∑ i, P.coeff i * sin (P.φ i) * b i) ^ 2 / P.X := by
  let q := fun i => P.coeff i * sin (P.φ i)
  let a := P.velocityMean b
  calc
    _ = ∑ i, (q i * (b i) ^ 2 - q i * b i * (2 * a) + q i * a ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [q, a]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      dsimp only [q, a, velocityMean]
      rw [P.sin_sum]
      have hx := hp.X_pos
      field_simp
      ring

theorem Strict.hasDerivAt_deriv_affineX (hp : P.Strict) :
    HasDerivAt (deriv (P.affineX b))
      (-(∑ i, P.coeff i * sin (P.φ i) * (b i - P.velocityMean b) ^ 2)) 0 := by
  refine (hp.affineX_derivatives b).2.congr_deriv ?_
  rw [hp.velocity_variance]
  ring

theorem Strict.affineX_second_neg (hp : P.Strict) {i j : Fin (m + 2)} (hne : b i ≠ b j) :
    deriv (deriv (P.affineX b)) 0 < 0 := by
  rw [(hp.hasDerivAt_deriv_affineX b).deriv, neg_lt_zero]
  have hex : ∃ l, b l ≠ P.velocityMean b := by
    by_contra! he
    exact hne ((he i).trans (he j).symm)
  obtain ⟨l, hl⟩ := hex
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp.coeff_sin_pos k).le (sq_nonneg _))
    ⟨l, Finset.mem_univ _, mul_pos (hp.coeff_sin_pos l) (sq_pos_of_ne_zero (sub_ne_zero.mpr hl))⟩

end Pattern

namespace SlackVariation

variable {P : Pattern m} (j : P.FreeTrial)

theorem affineX_second_neg (hp : P.Strict) :
    deriv (deriv (P.affineX (velocity j))) 0 < 0 :=
  hp.affineX_second_neg (velocity j) (velocity_lt j hp).ne

theorem objective_second_pos (hp : P.Strict) {v : ℝ} (hv : 0 < v) :
    0 < deriv (deriv (fun t => P.D - v * P.affineX (velocity j) t)) 0 := by
  rw [deriv_const_sub', deriv_const_mul_field', deriv.fun_neg, deriv_const_mul_field]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hv (affineX_second_neg j hp))

end SlackVariation

namespace Attainment

open SlackVariation

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}

theorem free_trial_tight_neighbor (h : Attainment V k v P W) (lo : 159 / 100 ≤ V)
    (j : P.FreeTrial) : P.Tight j.val.castSucc ∨ P.Tight j.val.succ := by
  by_contra! hs
  have hm := h.slack_local_max j hs.1 hs.2
  have hd := (h.strict.affineX_derivatives (velocity j)).1
  have hn := second_deriv_nonpos_of_local_max hm ((hd.const_mul v).const_sub P.D).continuousAt
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  exact (objective_second_pos j h.strict hv).not_ge hn

theorem saturated_of_slack_neighbors (h : Attainment V k v P W) (lo : 159 / 100 ≤ V)
    (j : Fin (k - 1)) (hl : ¬P.Tight j.castSucc) (hr : ¬P.Tight j.succ) :
    (P j.castSucc).dst.IsSaturated ∧ (P j.succ).src.IsSaturated := by
  apply (h.strict.saturated_iff j).mp
  refine (h.strict.z_bound _).eq_of_not_lt fun hz => ?_
  exact (h.free_trial_tight_neighbor lo ⟨j, hz⟩).elim hl hr

end Attainment

end

end DelaunayDirect.SaturatedTrials
