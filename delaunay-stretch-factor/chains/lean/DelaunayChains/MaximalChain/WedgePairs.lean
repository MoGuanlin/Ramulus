module

public import DelaunayChains.MaximalChain.WedgeRails
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

theorem two_mul_radius_abs_sin_half_lt {r ω : ℝ} (hr : 0 < r) (hω : 0 < ω) :
    2 * r * |Real.sin (ω / 2)| < r * ω := by
  have hs := sq_lt_sq.mp (Real.sin_sq_lt_sq (half_pos hω).ne')
  rw [abs_of_pos (half_pos hω)] at hs
  exact (mul_lt_mul_of_pos_left hs (mul_pos zero_lt_two hr)).trans_eq (by ring)

theorem chord_eq_abs_sin_half {O : Disk} (b : Side) {p q : Pt} (hp : p ∈ O.circle)
    (hq : q ∈ O.circle) :
    dist p q = 2 * O.radius * |Real.sin ((O.arcPos b q - O.arcPos b p) / 2)| := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_pos zero_lt_two O.radius_pos).le
    (abs_nonneg _))).mp
  rw [dist_comm, ← O.norm_radial_sub b q p, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
    O.norm_radial b p hp, O.norm_radial b q hq, mul_pow, sq_abs]
  unfold Disk.arcPos
  ring

theorem chord_lt_arc {O : Disk} {b : Side} {p q : Pt} (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (h : 0 < O.radius * (O.arcPos b q - O.arcPos b p)) :
    dist p q < O.radius * (O.arcPos b q - O.arcPos b p) := by
  rw [chord_eq_abs_sin_half b hp hq]
  exact two_mul_radius_abs_sin_half_lt O.radius_pos ((mul_pos_iff_of_pos_left O.radius_pos).mp h)

variable {n : ℕ}

theorem dist_lt_rail {C : DiskChain n} {i : Fin (n + 1)} {b : Side} (h : 0 < C.rail i b) :
    dist (C.pos (tag i.castSucc b)) (C.pos (tag i.succ b)) < C.rail i b :=
  chord_lt_arc (b := b) (C.entrance_on i b) (C.exit_on i b) h

theorem VariationData.rail_add_rung_lt {C : DiskChain n} {D : VariationData n}
    {i : Fin (n + 1)} {k : Fin n} (ha : D.pos (.gate k upper) = C.pos (.gate k upper))
    (hm : dist (C.pos (.gate k lower)) (D.pos (.gate k lower)) < D.rail i lower - C.rail i lower) :
    C.weight (.rail i lower) + C.weight (.rung k) <
      D.weight (.rail i lower) + D.weight (.rung k) := by
  simp only [DiskChain.weight, DiskChain.g, tag_gate, VariationData.weight, ha]
  have ht := dist_triangle (C.pos (.gate k upper)) (D.pos (.gate k lower)) (C.pos (.gate k lower))
  rw [dist_comm (D.pos (.gate k lower))] at ht
  linarith only [ht, hm]

namespace wedgeVariation

variable {C : DiskChain (n + 1)} {j : Fin n} (h : UpperWedge C j)
include h

theorem eventually_lower_motion :
    ∀ᶠ s in 𝓝[>] 0,
      dist (C.pos (.gate j.castSucc lower)) ((wedgeVariation C j s).pos (.gate j.castSucc lower)) <
        (wedgeVariation C j s).rail j.castSucc.castSucc lower - C.rail j.castSucc.castSucc lower ∧
      dist (C.pos (.gate j.succ lower)) ((wedgeVariation C j s).pos (.gate j.succ lower)) <
        (wedgeVariation C j s).rail j.succ.succ lower - C.rail j.succ.succ lower := by
  filter_upwards [eventually_contacts C j, eventually_lower_increase h] with s hc hi
  constructor
  · have hp := (hc.toHasLabeledGates.gate_on j.castSucc lower).1
    rw [disk_eq C j s j.castSucc.castSucc_lt_succ.ne] at hp
    have hpos := sub_pos.mpr hi.1
    rw [left_increment] at hpos ⊢
    exact chord_lt_arc (C.gate_on j.castSucc lower).1 hp hpos
  · have hp := (hc.toHasLabeledGates.gate_on j.succ lower).2
    rw [disk_eq C j s j.succ.castSucc_lt_succ.ne'] at hp
    have hpos := sub_pos.mpr hi.2
    rw [right_increment] at hpos ⊢
    rw [dist_comm]
    exact chord_lt_arc hp (C.gate_on j.succ lower).2 hpos

theorem eventually_pair_increase :
    ∀ᶠ s in 𝓝[>] 0,
      C.weight (.rail j.castSucc.castSucc lower) + C.weight (.rung j.castSucc) <
        (wedgeVariation C j s).weight (.rail j.castSucc.castSucc lower) +
          (wedgeVariation C j s).weight (.rung j.castSucc) ∧
      C.weight (.rail j.succ.succ lower) + C.weight (.rung j.succ) <
        (wedgeVariation C j s).weight (.rail j.succ.succ lower) +
          (wedgeVariation C j s).weight (.rung j.succ) := by
  filter_upwards [eventually_upper h, eventually_lower_motion h] with s hu hm
  exact ⟨VariationData.rail_add_rung_lt (hu j.castSucc) hm.1,
    VariationData.rail_add_rung_lt (hu j.succ) hm.2⟩

end wedgeVariation
end DelaunayChains.MaximalChain
