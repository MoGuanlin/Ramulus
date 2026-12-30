module

public import DelaunayChains.Basic
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

namespace DelaunayChains.ExactValue

open Filter
open scoped Topology

variable {X : Finset Pt}

def roundedEdge (m : ℕ) (u v : X) : ℝ :=
  ⌊Real.sqrt ((2 : ℝ) ^ (2 * m) * dist u v ^ 2)⌋₊

theorem roundedEdge_eq (m : ℕ) (u v : X) :
    roundedEdge m u v = ⌊(2 : ℝ) ^ m * dist u v⌋₊ := by
  unfold roundedEdge
  rw [pow_mul', ← mul_pow, Real.sqrt_sq (by positivity)]

private theorem roundedEdge_nonneg (m : ℕ) (u v : X) : 0 ≤ roundedEdge m u v :=
  Nat.cast_nonneg _

private theorem rounded_walk (m : ℕ) {D : DelaunayTriangulation X} {u v : X}
    (p : D.graph.Walk u v) :
    ∃ d : ℕ, walkCost (roundedEdge m) p = d ∧
      (d : ℝ) ≤ 2 ^ m * walkCost dist p ∧ 2 ^ m * walkCost dist p ≤ d + (p.length : ℝ) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨d, hd, hlo, hhi⟩ := ih
    refine ⟨⌊(2 : ℝ) ^ m * dist a b⌋₊ + d, ?_⟩
    simp only [walkCost_cons, roundedEdge_eq, hd, SimpleGraph.Walk.length_cons,
      Nat.cast_add, Nat.cast_one, mul_add, true_and]
    exact ⟨add_le_add (Nat.floor_le (by positivity)) hlo,
      by linarith only [hhi, Nat.lt_floor_add_one ((2 : ℝ) ^ m * dist a b)]⟩

theorem rounded_minimum (D : DelaunayTriangulation X) (u v : X) (m : ℕ) :
    ∃ d : ℕ, pathDist D.graph (roundedEdge m) u v = d ∧
      (d : ℝ) ≤ 2 ^ m * d_D D u v ∧
      2 ^ m * d_D D u v ≤ d + ((X.card - 1 : ℕ) : ℝ) := by
  obtain ⟨p, hp⟩ := exists_shortest_path _ (roundedEdge_nonneg m) (D.reachable u v)
  obtain ⟨d, hd, _, herror⟩ := rounded_walk m p.val
  refine ⟨d, hp.symm.trans hd, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := exists_shortest_d_D D u v
    obtain ⟨e, he, hle, _⟩ := rounded_walk m q.val
    rw [← hd, hp, ← hq]
    exact (pathDist_le_walkCost _ (roundedEdge_nonneg m) q.val).trans (he.trans_le hle)
  · have hlen := p.property.length_lt
    rw [Fintype.card_coe] at hlen
    have hcard : p.val.length ≤ X.card - 1 := Nat.le_sub_one_of_lt hlen
    exact (mul_le_mul_of_nonneg_left (d_D_le_walkCost D u v p.val) (by positivity)).trans
      (herror.trans (add_le_add_right (Nat.cast_le.mpr hcard) _))

theorem tendsto_rounded_distance (D : DelaunayTriangulation X) (u v : X) :
    Tendsto (fun m : ℕ => pathDist D.graph (roundedEdge m) u v / 2 ^ m)
      atTop (𝓝 (d_D D u v)) := by
  have herror : Tendsto (fun m : ℕ => ((X.card - 1 : ℕ) : ℝ) / 2 ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlo := herror.const_sub (d_D D u v)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro m
    dsimp only
    obtain ⟨d, hd, _, h⟩ := rounded_minimum D u v m
    rw [hd, sub_le_iff_le_add, ← add_div, le_div_iff₀' (by positivity)]
    exact h
  · intro m
    dsimp only
    obtain ⟨d, hd, h, _⟩ := rounded_minimum D u v m
    rw [hd, div_le_iff₀' (by positivity)]
    exact h

structure RoundedCertificate (D : DelaunayTriangulation X) (u v : X)
    (a : ℝ) (m d : ℕ) : Prop where
  minimum : pathDist D.graph (roundedEdge m) u v = d
  test : 2 ^ (2 * m) * a ^ 2 * dist u v ^ 2 < (d : ℝ) ^ 2

variable {D : DelaunayTriangulation X} {u v : X} {a : ℝ} {m d : ℕ}

private theorem test_iff (ha : 0 < a) :
    2 ^ (2 * m) * a ^ 2 * dist u v ^ 2 < (d : ℝ) ^ 2 ↔
      2 ^ m * (a * dist u v) < (d : ℝ) := by
  rw [pow_mul', mul_assoc, ← mul_pow, ← mul_pow, sq_lt_sq₀ (by positivity) (by positivity)]

theorem RoundedCertificate.sound (h : RoundedCertificate D u v a m d)
    (hne : u ≠ v) (ha : 0 < a) : a < d_D D u v / dist u v := by
  obtain ⟨e, he, hle, _⟩ := rounded_minimum D u v m
  rw [← he, h.minimum] at hle
  exact (lt_div_iff₀ (dist_pos.mpr hne)).mpr
    ((mul_lt_mul_iff_right₀ (by positivity)).mp (((test_iff ha).mp h.test).trans_le hle))

theorem eventually_rounded_certificate (hne : u ≠ v) (ha : 0 < a)
    (h : a < d_D D u v / dist u v) :
    ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, RoundedCertificate D u v a m d := by
  have hgap := (lt_div_iff₀ (dist_pos.mpr hne)).mp h
  filter_upwards [(tendsto_rounded_distance D u v).eventually_const_lt hgap] with m hm
  obtain ⟨d, hd, _⟩ := rounded_minimum D u v m
  rw [hd, lt_div_iff₀' (by positivity)] at hm
  exact ⟨d, hd, (test_iff ha).mpr hm⟩

end DelaunayChains.ExactValue
