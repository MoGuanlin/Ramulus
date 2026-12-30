module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ChordSectors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open Real FanCap Finset

variable {b n m : ℕ} {C : Core b n} {x y : Vertex n} {D : ℝ}

namespace BoundaryArc

variable (B : C.BoundaryArc x y (m + 1))

theorem sum_deficit_le (S : Finset (Fin m)) :
    ∑ k ∈ S, B.deficit k ≤ (m : ℝ) * (4 / R b) := by
  calc
    _ ≤ ∑ _k ∈ S, 4 / R b := sum_le_sum fun k _ => B.deficit_le k
    _ ≤ ∑ _k : Fin m, 4 / R b :=
      sum_le_univ_sum_of_nonneg fun _ => div_nonneg (by norm_num) (R_pos b).le
    _ = _ := by simp [nsmul_eq_mul]

theorem abs_sum_deficit_le (hm : 0 < m) (h : C.InteriorLift x y D) (S : Finset (Fin m)) :
    |∑ k ∈ S, B.deficit k| ≤ (m : ℝ) * (4 / R b) := by
  have hpos := B.sum_deficit_pos hm h
  rw [← S.sum_add_sum_compl] at hpos
  refine abs_le.mpr ⟨?_, B.sum_deficit_le S⟩
  linarith only [hpos, B.sum_deficit_le Sᶜ]

theorem abs_direction_sub_eq {i j : Fin m} (hij : i ≤ j) :
    |B.direction j.succ - B.direction i.castSucc| = |∑ k ∈ Icc i j, B.deficit k| := by
  rw [← Fin.sum_Icc_sub hij B.direction]
  simp_rw [B.direction_succ_sub]
  rw [sum_ite_irrel, sum_neg_distrib]
  split
  · rfl
  · exact abs_neg _

theorem abs_direction_sub_le (hm : 0 < m) (h : C.InteriorLift x y D)
    (i j : Fin (m + 1)) : |B.direction i - B.direction j| ≤ (m : ℝ) * (4 / R b) := by
  have ordered (p q : Fin (m + 1)) (hpq : p < q) :
      |B.direction q - B.direction p| ≤ (m : ℝ) * (4 / R b) := by
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hpq)
    obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hpq)
    rw [B.abs_direction_sub_eq (Fin.castSucc_lt_succ_iff.mp hpq)]
    exact B.abs_sum_deficit_le hm h (Icc k l)
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [abs_sub_comm]
    exact ordered i j hij
  · simpa using B.abs_sum_deficit_le hm h ∅
  · exact ordered j i hji

theorem direction_variation (hm : 0 < m) (h : C.InteriorLift x y D)
    (hlen : (m : ℝ) + 1 ≤ 2 * D) (hD : D < R b / 100) (i j : Fin (m + 1)) :
    |B.direction i - B.direction j| < 2 / 25 := by
  refine (B.abs_direction_sub_le hm h i j).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (R_pos b)]
  linarith only [hlen, hD]

theorem exists_middle_direction (hm : 0 < m) (h : C.InteriorLift x y D)
    (hlen : (m : ℝ) + 1 ≤ 2 * D) (hD : D < R b / 100) :
    ∃ θ : ℝ, ∀ i, |B.direction i - θ| < 1 / 25 := by
  obtain ⟨lo, hlo⟩ := Finite.exists_min B.direction
  obtain ⟨hi, hhi⟩ := Finite.exists_max B.direction
  have width := (abs_lt.mp (B.direction_variation hm h hlen hD hi lo)).2
  refine ⟨(B.direction lo + B.direction hi) / 2, fun i => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [width, hlo i]
  · linarith only [width, hhi i]

theorem projection_le_dist (A : C.BoundaryArc x y m) {θ δ : ℝ} (hδ : δ ≤ π)
    (hθ : ∀ i, |A.direction i - θ| ≤ δ) :
    (m : ℝ) * cos δ ≤ dist (C.develop x) (C.develop y) := by
  calc
    (m : ℝ) * cos δ = ∑ _i : Fin m, cos δ := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, cos (A.direction i - θ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← cos_abs (A.direction i - θ)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ (hθ i)
    _ = inner ℝ (ray θ) (C.develop y - C.develop x) := by
      rw [← A.sum_ray, inner_sum]
      simp_rw [inner_ray]
    _ ≤ ‖ray θ‖ * ‖C.develop y - C.develop x‖ := real_inner_le_norm _ _
    _ = _ := by rw [norm_ray, one_mul, dist_eq_norm']

include B in
theorem short_projection (hm : 0 < m) (h : C.InteriorLift x y D)
    (hlen : (m : ℝ) + 1 ≤ 2 * D) (hD : D < R b / 100) :
    ((m : ℝ) + 1) * cos (1 / 25) ≤ D := by
  obtain ⟨θ, hθ⟩ := B.exists_middle_direction hm h hlen hD
  have hπ : (1 : ℝ) / 25 ≤ π := le_trans (by norm_num) two_le_pi
  have hp := B.projection_le_dist hπ (fun i => (hθ i).le)
  rw [Nat.cast_succ] at hp
  exact hp.trans (C.vertex_dist_le_travel h.2.2.travel)

theorem two_thirds_lt_projection (m : ℕ) :
    2 * ((m : ℝ) + 1) / 3 < ((m : ℝ) + 1) * cos (1 / 25) := by
  have hc : (2 : ℝ) / 3 < cos (1 / 25) :=
    lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos
  rw [show 2 * ((m : ℝ) + 1) / 3 = ((m : ℝ) + 1) * (2 / 3) by ring]
  exact mul_lt_mul_of_pos_left hc (by positivity)

end BoundaryArc

theorem short_chord (C : Core b n) {V : ℝ} (bound : LiftBound b) (hV : 3 / 2 ≤ V)
    (h : C.InteriorLift x y D) (hD : D < R b / 100) : C.d_G x y ≤ V * D := by
  have hV₁ : 1 ≤ V := le_trans (by norm_num) hV
  rcases C.short_chord_cases bound hV₁ h hD with paid | ⟨u, v, k, _, huv, _, hk, hg, hlen, ⟨B⟩⟩
  · exact paid
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.cast_succ] at hg hlen
  have hp := B.short_projection (by omega) huv hlen hD
  have hlt := (BoundaryArc.two_thirds_lt_projection m).trans_le hp
  calc
    C.d_G x y = (m : ℝ) + 1 := hg
    _ ≤ 3 / 2 * D := by linarith only [hlt]
    _ ≤ V * D := mul_le_mul_of_nonneg_right hV (Faces.travel_nonneg h.2.2.travel)

end DelaunayDirect.WeakPrice.UnitPolygon.Core
