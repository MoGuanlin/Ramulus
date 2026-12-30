import DelaunayDirect.MinimalFailure.OneSidedTest
import DelaunayDirect.MinimalFailure.TightResidual

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations DirectionVariation IncrementVariation
open scoped Topology
noncomputable section

variable {V σ : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

def IncrementVariation.penalizedBranch (V δ : ℝ) (u : Row p) (i : Fin p.length)
    (σ t : ℝ) : ℝ :=
  totalFaceGain (moves p u) - δ * S (start u) (moves p u) (finish u) +
    t * (-(u i.castSucc).1) - V * horizontal (velocities u i) (σ * t)

namespace ProjectedMaximum

section

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true)
include h hV hi

theorem increment_penalty (τ : ℝ) :
    totalFaceGain (moves p (shift i τ u)) =
      totalFaceGain (moves p u) - (u i.castSucc).1 * |τ| := by
  rw [gain_shift u i hi, h.face_alpha_at hV hi, sub_self, zero_add, abs_zero, sub_zero]

theorem increment_branch (δ : ℝ) (hσ : |σ| = 1) :
    Set.EqOn (fun t => objective V δ p (shift i (σ * t) u))
      (penalizedBranch V δ u i σ) (Set.Ici 0) := by
  intro t ht
  dsimp only
  rw [objective_affine V δ (directions_shift u i hi _), h.increment_penalty hV hi,
    abs_mul, hσ, one_mul, abs_of_nonneg ht, velocities_base u i hi, penalizedBranch, S]
  ring

theorem increment_branch_derivatives (δ : ℝ) (hσ : σ ≠ 0) :
    let w := (u i.castSucc).1
    let H := V * (decode (u i.castSucc)).2.h
    let g := penalizedBranch V δ u i σ
    HasDerivAt g (w * (-1 - σ * H)) 0 ∧ 0 < deriv (deriv g) 0 := by
  intro w H g
  have pos : 0 < moment sin ((velocities u i).map Prod.fst) := by
    rw [velocities_base u i hi]
    exact h.rotation_base.1
  obtain ⟨hd, hxx⟩ := h.increment_derivatives i hi
  obtain ⟨hd', hp⟩ := affine_ray_derivatives (show 0 < V by linarith only [hV]) hσ hd
    (horizontal_differentiable_near pos) hxx
    (totalFaceGain (moves p u) - δ * S (start u) (moves p u) (finish u)) (-w)
  exact ⟨hd'.congr_deriv (by dsimp only [w, H]; ring), hp⟩

variable (hs : |(base p u).inc i| < (base p u).t i.castSucc - (base p u).t i.succ)
include hs

theorem slack_increment_ray (hσ : |σ| = 1) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let d := (u i.castSucc).1 * (-1 - σ * (V * (decode (u i.castSucc)).2.h))
    HasDerivWithinAt (fun t => objective V δ p (shift i (σ * t) u)) d (Set.Ici 0) 0 ∧
      d < 0 := by
  intro δ d
  have ne : σ ≠ 0 := abs_ne_zero.mp (hσ.trans_ne one_ne_zero)
  obtain ⟨hd, hp⟩ := h.increment_branch_derivatives hV hi δ ne
  refine right_branch (h.increment_branch hV hi δ hσ) hd hp ?_
  have hm : IsLocalMax (fun τ => objective V δ p (shift i τ u)) (σ * 0) := by
    rw [mul_zero]
    exact h.increment_max hV i hi hs
  exact (hm.comp_continuous (hasDerivAt_const_mul (x := 0) σ).continuousAt).isLocalMaxOn _

theorem slack_increment_slopes :
    let w := (u i.castSucc).1
    let H := V * (decode (u i.castSucc)).2.h
    w * (-1 - H) < 0 ∧ w * (-1 + H) < 0 := by
  constructor
  · simpa only [one_mul] using (h.slack_increment_ray hV hi hs (σ := 1) abs_one).2
  · simpa only [neg_one_mul, sub_neg_eq_add] using
      (h.slack_increment_ray hV hi hs (σ := -1) (by simp)).2

theorem slack_height_at : |V * (decode (u i.castSucc)).2.h| < 1 := by
  obtain ⟨right, left⟩ := h.slack_increment_slopes hV hi hs
  have hw := (h.cut_weight_pos i.castSucc).le
  rw [abs_lt]
  constructor
  · linarith only [neg_of_mul_neg_right right hw]
  · linarith only [neg_of_mul_neg_right left hw]

end

variable {a c : Endpoint} {l : List MoveStep} (h : ProjectedMaximum V p a l c)
  (hV : 159 / 100 ≤ V)
include h hV

theorem slack_height {w : ℝ} {s r : PhysState} (hm : MoveStep.face w s r ∈ l)
    (hs : |r.φ - s.φ| < s.t - r.t) : |V * s.h| < 1 := by
  obtain ⟨u, rfl, rfl, rfl⟩ := represent h.path h.pattern
  obtain ⟨i, hi, _, rfl, rfl⟩ := face_occurrence hm
  exact h.slack_height_at hV hi hs

theorem outer_heights : |V * a.2.h| < 1 ∧ |V * c.2.h| < 1 := by
  obtain ⟨w, s, r, q, v, b, t, rfl, first, last⟩ := h.slack
  obtain ⟨ha, _, tail⟩ := h.shortest.path
  obtain ⟨_, _, _, hf, hc⟩ := runs_append.mp tail
  change a = (w, s) at ha
  change (v, t) = c at hc
  have hh : b.h = t.h := hf.2.2.2.1
  rw [ha, ← hc]
  have ht := h.slack_height hV (w := v) (by simp) last
  rw [hh] at ht
  exact ⟨h.slack_height hV (List.mem_cons_self ..) first, ht⟩

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
