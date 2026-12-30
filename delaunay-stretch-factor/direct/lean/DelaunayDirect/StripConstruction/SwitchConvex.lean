module

public import DelaunayDirect.StripConstruction.SwitchExpansion
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction.SwitchRun

open Real

def knotProfile (b ρ u v : ℝ) : ℝ :=
  ρ * cos (b - v) + if v < u then (1 - ρ * cos b) * sin (u - v) / sin u else 0

theorem knotProfile_zero {u : ℝ} (hu : 0 < u) (hs : 0 < sin u) (b ρ : ℝ) :
    knotProfile b ρ u 0 = 1 := by
  rw [knotProfile, ite_eq_left hu, sub_zero, sub_zero, mul_div_cancel_right₀ _ hs.ne',
    add_sub_cancel]

theorem knotProfile_before {u v : ℝ} (h : v ≤ u) (b ρ : ℝ) :
    knotProfile b ρ u v = ρ * cos (b - v) + (1 - ρ * cos b) * sin (u - v) / sin u := by
  rcases h.eq_or_lt with rfl | hlt
  · simp [knotProfile]
  · rw [knotProfile, ite_eq_left hlt]

theorem knotProfile_after {u v : ℝ} (h : u ≤ v) (b ρ : ℝ) :
    knotProfile b ρ u v = ρ * cos (b - v) := by
  rw [knotProfile, ite_eq_right (not_lt.mpr h), add_zero]

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

def knotRadius (j : Fin m) (i : Fin (m + 1)) : ℝ :=
  knotProfile w.b (w.ratio e) (w.state e j.succ).u (w.state e i).u

theorem knotRadius_zero (j : Fin m) : w.knotRadius e j 0 = 1 :=
  knotProfile_zero (w.knot_mem e j).1 (w.sin_knot_pos e j) _ _

theorem knotRadius_last (j : Fin m) : w.knotRadius e j (Fin.last m) = w.ratio e := by
  have hu : (w.state e (Fin.last m)).u = w.b := w.finish_u e
  rw [knotRadius, hu, knotProfile_after (w.knot_mem e j).2, sub_self, cos_zero, mul_one]

private theorem weight_mul_knotRadius (j : Fin m) (i : Fin (m + 1)) :
    w.weight e j * w.knotRadius e j i =
      w.weight e j * (w.ratio e * cos (w.b - (w.state e i).u)) +
        if i < j.succ then w.jump e j * sin ((w.state e j.succ).u - (w.state e i).u)
        else 0 := by
  simp only [knotRadius, knotProfile, (w.u_strictMono e).lt_iff_lt, mul_add, add_right_inj]
  split_ifs
  · have hd := w.weight_denom_pos e
    have hs := w.sin_knot_pos e j
    rw [weight]
    field_simp
  · rw [mul_zero]

theorem radius_eq_sum :
    w.radius e = ∑ j : Fin m, w.weight e j • w.knotRadius e j := by
  funext i
  rw [w.radius_expansion, Finset.sum_filter, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, w.weight_mul_knotRadius, Finset.sum_add_distrib,
    ← Finset.sum_mul, w.weight_sum, one_mul]

theorem radius_mem_convexHull :
    w.radius e ∈ convexHull ℝ (Set.range (w.knotRadius e)) := by
  rw [w.radius_eq_sum]
  exact (convex_convexHull ..).sum_mem (fun j _ => w.weight_nonneg e j) (w.weight_sum e)
    fun j _ => subset_convexHull _ _ (Set.mem_range_self j)

def stepMap (i : Fin m) : (Fin (m + 1) → ℝ) →ₗ[ℝ] Pt :=
  (LinearMap.proj i.castSucc).smulRight (ray 1 (w.state e i.castSucc).u) -
    (LinearMap.proj i.succ).smulRight (ray 1 (w.state e i.succ).u)

private theorem smul_unit_ray (D v : ℝ) : D • ray 1 v = ray D v := by
  ext i
  fin_cases i <;> simp [ray]

theorem stepMap_apply (i : Fin m) (r : Fin (m + 1) → ℝ) :
    w.stepMap e i r =
      ray (r i.castSucc) (w.state e i.castSucc).u - ray (r i.succ) (w.state e i.succ).u := by
  simp only [stepMap, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    smul_unit_ray]

def pathLength (r : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, ‖w.stepMap e i r‖

theorem pathLength_eq_dist_sum (r : Fin (m + 1) → ℝ) :
    w.pathLength e r = ∑ i : Fin m,
      dist (ray (r i.castSucc) (w.state e i.castSucc).u) (ray (r i.succ) (w.state e i.succ).u) := by
  simp only [pathLength, w.stepMap_apply, dist_eq_norm]

theorem stepMap_radius (i : Fin m) :
    w.stepMap e i (w.radius e) =
      ray (w.radius e i.castSucc * (w.q i).s) ((w.state e i.succ).u - (w.q i).θ) := by
  rw [w.stepMap_apply, w.radius_succ, w.state_succ]
  simpa only [SwitchState.step, add_sub_cancel_right] using
    (w.q i).moving_vector (w.radius e i.castSucc) ((w.state e i.castSucc).u + (w.q i).δ)

theorem pathLength_radius : w.pathLength e (w.radius e) = w.length e / e.D := by
  rw [pathLength, w.length_normalized]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w.stepMap_radius, norm_ray (mul_pos (w.radius_pos e _) (w.q i).s_pos)]

theorem pathLength_sum_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j)
    (R : ι → Fin (m + 1) → ℝ) :
    w.pathLength e (∑ j, p j • R j) ≤ ∑ j, p j * w.pathLength e (R j) := by
  simp only [pathLength, map_sum, map_smul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (hp j)]

theorem length_div_le_weighted :
    w.length e / e.D ≤ ∑ j : Fin m, w.weight e j * w.pathLength e (w.knotRadius e j) := by
  rw [← w.pathLength_radius, w.radius_eq_sum]
  exact w.pathLength_sum_le e (w.weight e) (w.weight_nonneg e) (w.knotRadius e)

theorem length_div_lt_of_knot_lt {a : ℝ}
    (h : ∀ j : Fin m, w.pathLength e (w.knotRadius e j) < a) :
    w.length e / e.D < a := by
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w.weight_sum e).trans_ne one_ne_zero)
  have hpos := lt_of_le_of_ne (w.weight_nonneg e k) hne.symm
  calc
    w.length e / e.D ≤ _ := w.length_div_le_weighted e
    _ < ∑ j : Fin m, w.weight e j * a := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (h j).le (w.weight_nonneg e j))
      ⟨k, hk, mul_lt_mul_of_pos_left (h k) hpos⟩
    _ = a := by rw [← Finset.sum_mul, w.weight_sum, one_mul]

end DelaunayDirect.StripConstruction.SwitchRun
