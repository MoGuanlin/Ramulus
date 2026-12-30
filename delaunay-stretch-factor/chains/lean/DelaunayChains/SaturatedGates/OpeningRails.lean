module

public import DelaunayChains.SaturatedGates.WedgeTurns
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped Real

variable {n : ℕ}

section Arc

variable {O : Disk} {p q : Pt}

theorem chord_lt_arc (a : Side) (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (ha : O.arcPos a p < O.arcPos a q) :
    dist p q < O.radius * (O.arcPos a q - O.arcPos a p) := by
  have hw := sub_pos.mpr ha
  apply (sq_lt_sq₀ dist_nonneg (mul_pos O.radius_pos hw).le).mp
  rw [dist_comm, ← O.norm_radial_sub a q p, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
    O.norm_radial a p hp, O.norm_radial a q hq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hs := Real.sin_sq_lt_sq (half_pos hw).ne'
  refine (mul_lt_mul_of_pos_left hs (mul_pos (mul_pos (by norm_num) O.radius_pos)
    O.radius_pos)).trans_eq ?_
  ring

theorem dist_lt_rail {C : DiskChain n} {i : Fin (n + 1)} {a : Side} (h : 0 < C.rail i a) :
    dist (C.pos (tag i.castSucc a)) (C.pos (tag i.succ a)) < C.rail i a := by
  rw [DiskChain.rail, mul_pos_iff_of_pos_left (C.disk i).radius_pos, sub_pos] at h
  exact chord_lt_arc a (C.entrance_on i a) (C.exit_on i a) h

theorem rotateAt_mem_circle (hp : p ∈ O.circle) (t : ℝ) :
    rotateAt O.center t p ∈ O.circle := by
  have hd := dist_rotateAt O.center p O.center t
  rw [rotateAt_self] at hd
  exact (O.mem_circle _).mpr (hd.trans ((O.mem_circle _).mp hp))

theorem eventually_arcPos_rotate_lower (hs : O.radial lower p ∈ Complex.slitPlane) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      O.arcPos lower (rotateAt O.center t p) = O.arcPos lower p + t := by
  obtain ⟨hπ, hn⟩ := Complex.mem_slitPlane_iff_arg.mp hs
  have ht : Tendsto (fun t : ℝ => t + O.arcPos lower p) (𝓝 0) (𝓝 (O.arcPos lower p)) := by
    have hc : Continuous (fun t : ℝ => t + O.arcPos lower p) := by fun_prop
    simpa only [zero_add] using hc.tendsto 0
  have hm := Ioc_mem_nhds (Complex.neg_pi_lt_arg _) (lt_of_le_of_ne (Complex.arg_le_pi _) hπ)
  filter_upwards [Ioc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos, ht hm] with t h₁ h₂
  have he := (rotateAt_direct O.center t).sub p O.center
  rw [rotateAt_self] at he
  have hx := Circle.arg_exp h₁.1 h₁.2
  rw [Disk.arcPos, radial_of_similarity (O := O) (O' := O) lower he, radialFactor,
    Complex.arg_mul (Circle.coe_ne_zero _) hn (by rw [hx]; exact h₂), hx, add_comm]
  rfl

end Arc

structure LowerRailOpening (C : DiskChain n) (G : GateData n) (i : Fin (n + 1))
    (k : Fin (n + 2)) (δ : ℝ) : Prop where
  rail : G.rail i lower = C.rail i lower + δ
  fixed : G.pos (tag k upper) = C.pos (tag k upper)
  motion : dist (C.pos (tag k lower)) (G.pos (tag k lower)) < δ

namespace LowerRailOpening

section Comparison

variable {C : DiskChain n} {G : GateData n} {i : Fin (n + 1)} {k : Fin (n + 2)} {δ : ℝ}
    (h : LowerRailOpening C G i k δ)
include h

theorem increment_pos : 0 < δ := dist_nonneg.trans_lt h.motion

theorem rail_lt : C.rail i lower < G.rail i lower := by
  rw [h.rail]
  exact lt_add_of_pos_right _ h.increment_pos

theorem pos : 0 < G.rail i lower := (C.weight_nonneg (.rail i lower)).trans_lt h.rail_lt

theorem strict_order :
    (G.disk i).arcPos lower (G.pos (tag i.castSucc lower)) <
      (G.disk i).arcPos lower (G.pos (tag i.succ lower)) := by
  simpa only [GateData.rail, mul_pos_iff_of_pos_left (G.disk i).radius_pos, sub_pos] using h.pos

theorem add_gate_lt : C.rail i lower + C.g k < G.rail i lower + G.g k := by
  rw [h.rail, add_assoc, add_lt_add_iff_left, GateData.g, h.fixed, DiskChain.g, add_comm δ]
  exact (dist_triangle_right _ _ _).trans_lt (add_lt_add_right h.motion _)

end Comparison

variable (C : DiskChain n) (i : Fin (n + 1))

theorem eventually_of_exit :
    let O := C.disk i
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ G : GateData n, G.disk i = O →
      G.pos (tag i.castSucc lower) = C.pos (tag i.castSucc lower) →
      G.pos (tag i.succ upper) = C.pos (tag i.succ upper) →
      G.pos (tag i.succ lower) = rotateAt O.center t (C.pos (tag i.succ lower)) →
      LowerRailOpening C G i i.succ (O.radius * t) := by
  have he := eventually_arcPos_rotate_lower (exit_mem_slitPlane C i lower)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
    with t ht hpos G hd hin hu hout
  refine ⟨?_, hu, ?_⟩
  · rw [GateData.rail, hd, hin, hout, ht, DiskChain.rail, add_sub_right_comm, mul_add]
  · rw [hout]
    have hp := C.exit_on i lower
    have h := chord_lt_arc lower hp (rotateAt_mem_circle hp t) (by
      rw [ht]
      exact lt_add_of_pos_right _ hpos)
    rwa [ht, add_sub_cancel_left] at h

theorem eventually_of_entrance :
    let O := C.disk i
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ G : GateData n, G.disk i = O →
      G.pos (tag i.succ lower) = C.pos (tag i.succ lower) →
      G.pos (tag i.castSucc upper) = C.pos (tag i.castSucc upper) →
      G.pos (tag i.castSucc lower) = rotateAt O.center t (C.pos (tag i.castSucc lower)) →
      LowerRailOpening C G i i.castSucc (-O.radius * t) := by
  have he := eventually_arcPos_rotate_lower (entrance_mem_slitPlane C i lower)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
    with t ht hneg G hd hout hu hin
  refine ⟨?_, hu, ?_⟩
  · rw [GateData.rail, hd, hout, hin, ht, DiskChain.rail, sub_add_eq_sub_sub, mul_sub,
      neg_mul, sub_eq_add_neg]
  · rw [hin, dist_comm]
    have hp := C.entrance_on i lower
    have h := chord_lt_arc lower (rotateAt_mem_circle hp t) hp (by
      rw [ht]
      exact add_lt_of_neg_right _ hneg)
    rwa [ht, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg, ← neg_mul] at h

end LowerRailOpening

variable (C : DiskChain n)

def raisedGates (i : Fin (n + 1)) (s : ℝ) : GateData n :=
  GateData.ofDisks (Function.update C.disk i (raisedDisk C i s)) (C.pos .source) (C.pos .sink)

namespace raisedGates

variable {i k : Fin (n + 1)} (s : ℝ)

@[simp] theorem disk_self : (raisedGates C i s).disk i = raisedDisk C i s :=
  Function.update_self _ _ _

theorem disk_of_ne (hk : k ≠ i) : (raisedGates C i s).disk k = C.disk k :=
  Function.update_of_ne hk _ _

theorem gate (j : Fin n) (a : Side) :
    (raisedGates C i s).pos (.gate j a) =
      circlePoint ((raisedGates C i s).disk j.castSucc) ((raisedGates C i s).disk j.succ) a := rfl

theorem gate_of_ne {j : Fin n} (hl : j.castSucc ≠ i) (hr : j.succ ≠ i) (a : Side) :
    (raisedGates C i s).pos (.gate j a) = C.pos (.gate j a) := by
  rw [gate, disk_of_ne C s hl, disk_of_ne C s hr, circlePoint_initial]

theorem entrance_of_lt (hk : k < i) (a : Side) :
    (raisedGates C i s).pos (tag k.castSucc a) = C.pos (tag k.castSucc a) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate]
    exact gate_of_ne C s (j.castSucc_lt_succ.trans hk).ne hk.ne a

theorem exit_of_gt (hk : i < k) (a : Side) :
    (raisedGates C i s).pos (tag k.succ a) = C.pos (tag k.succ a) := by
  cases k using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last]; rfl
  | cast j =>
    rw [tag_gate]
    exact gate_of_ne C s hk.ne' (hk.trans j.castSucc_lt_succ).ne' a

end raisedGates

theorem eventually_left_opening (j : Fin n) :
    let L := C.disk j.castSucc
    let O := C.disk j.succ
    ∀ᶠ s in 𝓝[>] 0, LowerRailOpening C (raisedGates C j.succ s) j.castSucc j.castSucc.succ
      (L.radius * leftExitTurn L.center O.center s) := by
  have ht := tendsto_leftExitTurn (C.centers j.castSucc_lt_succ)
  filter_upwards [ht.eventually (LowerRailOpening.eventually_of_exit C j.castSucc),
    (eventually_raised_left_gate C j).filter_mono nhdsWithin_le_nhds] with s hopen ⟨hu, hl⟩
  have hd := raisedGates.disk_of_ne C s j.castSucc_lt_succ.ne
  refine hopen _ hd (raisedGates.entrance_of_lt C s j.castSucc_lt_succ lower) ?_ ?_
  · rw [tag_gate, raisedGates.gate, hd, raisedGates.disk_self, hu]
  · rw [tag_gate, raisedGates.gate, hd, raisedGates.disk_self, hl]

theorem Wedge.eventually_right_opening {C : DiskChain n} {j : Fin n}
    (hw : Wedge C j.castSucc upper) :
    let O := C.disk j.castSucc
    let R := C.disk j.succ
    ∀ᶠ s in 𝓝[>] 0, LowerRailOpening C (raisedGates C j.castSucc s) j.succ j.castSucc.succ
      (-R.radius * rightEntranceTurn O.center R.center s) := by
  have ht := tendsto_rightEntranceTurn (C.centers j.castSucc_lt_succ)
  filter_upwards [ht.eventually (LowerRailOpening.eventually_of_entrance C j.succ),
    hw.eventually_raised_right_gate.filter_mono nhdsWithin_le_nhds] with s hopen ⟨hu, hl⟩
  have hd := raisedGates.disk_of_ne C s j.castSucc_lt_succ.ne'
  rw [← Fin.castSucc_succ]
  refine hopen _ hd (raisedGates.exit_of_gt C s j.castSucc_lt_succ lower) ?_ ?_
  · rw [Fin.castSucc_succ, tag_gate, raisedGates.gate, raisedGates.disk_self, hd, hu]
  · rw [Fin.castSucc_succ, tag_gate, raisedGates.gate, raisedGates.disk_self, hd, hl]

theorem Wedge.exists_openings {C : DiskChain n} {i : Fin (n + 1)} (hw : Wedge C i upper) :
    ∃ l r : Fin n, l.succ = i ∧ r.castSucc = i ∧
      ∀ᶠ s in 𝓝[>] 0,
        let G := raisedGates C i s
        let L := C.disk l.castSucc
        let R := C.disk r.succ
        LowerRailOpening C G l.castSucc i.castSucc
            (L.radius * leftExitTurn L.center (C.disk i).center s) ∧
          LowerRailOpening C G r.succ i.succ
            (-R.radius * rightEntranceTurn (C.disk i).center R.center s) := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hw.internal.1
  obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hw.internal.2
  have hw' : Wedge C r.castSucc upper := hr.symm ▸ hw
  have hL := eventually_left_opening C l
  have hR := hw'.eventually_right_opening
  rw [← Fin.castSucc_succ, hl] at hL
  rw [hr] at hR
  exact ⟨l, r, hl, hr, hL.and hR⟩

end DelaunayChains.SaturatedGates
