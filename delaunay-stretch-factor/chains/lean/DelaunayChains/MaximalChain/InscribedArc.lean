module

public import DelaunayChains.MaximalChain.AlignedOrder
public import DelaunayChains.MaximalChain.WedgePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open EuclideanGeometry Ladder Side Set
open scoped Real

theorem chord_direction (O : Disk) (a s : ℝ) :
    O.arcPoint upper s - O.arcPoint upper a =
      (2 * Real.sin ((s - a) / 2)) •
        (O.arcPoint upper ((s + a) / 2 + π / 2) - O.center) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [Disk.arcPoint, x, y, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      ← mul_sub, Real.sin_sub_sin, Real.cos_sub_cos] <;> ring

theorem inscribed_angle_of_lifts (O : Disk) {a s t : ℝ}
    (has : a < s) (hst : s < t) (hta : t < a + 2 * π) :
    ∠ (O.arcPoint upper s) (O.arcPoint upper a) (O.arcPoint upper t) = (t - s) / 2 := by
  have pos {u : ℝ} (hl : a < u) (hr : u < a + 2 * π) : 0 < 2 * Real.sin ((u - a) / 2) :=
    mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr hl))
      (by linarith only [hr]))
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, chord_direction, chord_direction O a t,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (pos has (hst.trans hta)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (pos (has.trans hst) hta)]
  change ∠ (O.arcPoint upper ((s + a) / 2 + π / 2)) O.center
    (O.arcPoint upper ((t + a) / 2 + π / 2)) = _
  rw [angle_of_lifts O (by linarith only [hst]) (by linarith only [has, hst, hta]),
    min_eq_left (by linarith only [has, hta])]
  ring

variable {n : ℕ}

def wedgeAngle (C : DiskChain (n + 1)) (j : Fin n) : ℝ :=
  ∠ (C.pos (.gate j.castSucc lower)) (C.pos (.gate j.castSucc upper)) (C.pos (.gate j.succ lower))

namespace UpperWedge

variable {C : DiskChain (n + 1)} {j : Fin n} (h : UpperWedge C j)
include h

theorem angle_sweep :
    wedgeAngle C j ∈ Ioo 0 π ∧
      railSweep C j.castSucc.succ lower lower lower = 2 * wedgeAngle C j := by
  let i := j.castSucc.succ
  have entry (b : Side) :
      (C.disk i).arcPoint upper (entryArg C i b) = C.pos (.gate j.castSucc b) := by
    rw [entry_point, show i = j.castSucc.succ from rfl, Fin.castSucc_succ, tag_gate]
  have exit (b : Side) :
      (C.disk i).arcPoint upper (exitArg C i b) = C.pos (.gate j.succ b) := by
    rw [exit_point, show i = j.succ.castSucc from rfl, tag_gate]
  have ne (k : Fin (n + 1)) := (isChord_of_incident C _ k (Or.inl rfl)).ne
  obtain ⟨hl, hl', hu, hr, hr', _⟩ := circular_order C i
  have has : entryArg C i upper < exitArg C i lower := by
    refine lt_of_le_of_ne (hu.trans (hr.trans hr')) fun he => ne j.succ ?_
    rw [← show C.pos (.gate j.castSucc upper) = C.pos (.gate j.succ upper) from h,
      ← entry, ← exit, he]
  have hst : exitArg C i lower < entryArg C i lower + 2 * π := by
    have hp : 0 < C.rail i lower := h.lower_pos
    rw [rail_eq_radius_mul_railSweep, railSweep] at hp
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (C.disk i).radius_pos).mp hp)
  have hta : entryArg C i lower + 2 * π < entryArg C i upper + 2 * π := by
    refine add_lt_add_left (lt_of_le_of_ne (hl.trans hl') fun he => ne j.castSucc ?_) _
    rw [← entry, ← entry, he]
  have he := inscribed_angle_of_lifts (C.disk i) has hst hta
  rw [arcPoint_add_turn, entry upper, entry lower, exit, EuclideanGeometry.angle_comm] at he
  change wedgeAngle C j = _ at he
  rw [he, railSweep]
  exact ⟨⟨half_pos (sub_pos.mpr hst), by linarith only [has, hta]⟩, by ring⟩

theorem lower_length :
    C.rail j.castSucc.succ lower =
      dist (C.pos (.gate j.castSucc lower)) (C.pos (.gate j.succ lower)) *
        wedgeAngle C j / Real.sin (wedgeAngle C j) := by
  obtain ⟨⟨hp, hπ⟩, hs⟩ := h.angle_sweep
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp hπ
  have hc := chord_eq_abs_sin_half lower (C.entrance_on j.castSucc.succ lower)
    (C.exit_on j.castSucc.succ lower)
  have hhalf : ((C.disk j.castSucc.succ).arcPos lower (C.pos (tag j.castSucc.succ.succ lower)) -
      (C.disk j.castSucc.succ).arcPos lower (C.pos (tag j.castSucc.succ.castSucc lower))) / 2 =
      wedgeAngle C j := by
    rw [railSweep, entryArg, exitArg] at hs
    linarith only [hs]
  rw [hhalf, abs_of_pos hsin, Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate,
    Fin.castSucc_succ] at hc
  rw [rail_eq_radius_mul_railSweep, hs, hc, eq_div_iff hsin.ne']
  ring

end UpperWedge
end DelaunayChains.MaximalChain
