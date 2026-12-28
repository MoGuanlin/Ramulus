module

public import DelaunayStretch.Shape.OutwardSimilarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set Side SignedCircleCosts
open scoped Topology

theorem Disk.arcPos_sub_map_of_lifts (O : Disk) (s : Side) {e : Pt ≃ᵃⁱ[ℝ] Pt}
    (he : LinearEquiv.det e.linear = 1) {u v : ℝ} (huv : v - u ∈ Ico 0 (2 * π))
    (ho : (O.map e).arcPos s (e (O.arcPoint s u)) ≤ (O.map e).arcPos s (e (O.arcPoint s v))) :
    (O.map e).arcPos s (e (O.arcPoint s v)) - (O.map e).arcPos s (e (O.arcPoint s u)) =
      v - u := by
  have lift (t : ℝ) : (↑(O.arcPos s (O.arcPoint s t)) : Real.Angle) = ↑t :=
    O.angle_eq_of_arcPoint_eq s (O.arcPoint_arcPos s (O.arcPoint_mem_circle s t))
  apply AddCircle.injOn_coe_Ico (2 * π) 0
  · rw [zero_add]
    exact (O.map e).arcPos_sub_mem_Ico s ho
  · rwa [zero_add]
  · refine (O.coe_arcPos_sub_map s he (O.arcPoint_mem_circle s u)
      (O.arcPoint_mem_circle s v)).trans ?_
    rw [Real.Angle.coe_sub, lift, lift, ← Real.Angle.coe_sub]
    rfl

namespace DiskChain

variable {n : ℕ} {C D : DiskChain n} {i : Fin (n + 1)} {a : ℝ} {e : Pt ≃ᵃⁱ[ℝ] Pt}

theorem rail_of_mapped_tips (D : DiskChain n) (i : Fin (n + 1)) (s : Side)
    {O : Disk} {φ b ψ : ℝ} (he : LinearEquiv.det e.linear = 1) (hd : D.disk i = O.map e)
    (hin : D.pos (tag i.castSucc s) = e (tip O a φ s))
    (hout : D.pos (tag i.succ s) = e (tip O b ψ s))
    (hw : tipAngle b ψ s - tipAngle a φ s ∈ Ico 0 (2 * π)) :
    D.rail i s = (D.disk i).radius * (tipAngle b ψ s - tipAngle a φ s) := by
  have ho := D.ordered i s
  rw [hd, hin, hout, tip_eq_arcPoint, tip_eq_arcPoint] at ho
  rw [rail, hd, hin, hout, tip_eq_arcPoint, tip_eq_arcPoint, O.arcPos_sub_map_of_lifts s he hw ho]

section Entrance

variable (C) (hi : i ≠ 0) (ha : a ∈ Ioo 0 π)
include hi ha

theorem stumpScale_pos : 0 < C.stumpScale i a :=
  div_pos (C.sin_thetaIn_pos hi) (sin_pos_of_mem_Ioo ha)

theorem stumpSimilarity_width :
    halfWidth ((C.stumpSimilarity i a).disk (C.disk i)) a = C.h i.castSucc := by
  rw [halfWidth, C.stumpSimilarity_radius (C.stumpScale_pos hi ha),
    div_mul_cancel₀ _ (sin_pos_of_mem_Ioo ha).ne']

theorem stumpSimilarity_chordPoint (u : ℝ) :
    chordPoint ((C.stumpSimilarity i a).disk (C.disk i)) a (C.phiIn i) u =
      chordPoint (C.disk i) (C.thetaIn i) (C.phiIn i) u := by
  have g := (C.diskGates i).entrance
  have hr : ((C.stumpSimilarity i a).disk (C.disk i)).radius * cos a =
      C.h i.castSucc * cot a := by
    rw [C.stumpSimilarity_radius (C.stumpScale_pos hi ha), cot_eq_cos_div_sin,
      div_mul_eq_mul_div, mul_div_assoc]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [chordPoint, C.stumpSimilarity_width hi ha, g.width_eq, hr,
      C.stumpSimilarity_center, stumpCenter, g.midpoint_eq_sub,
      g.normal_eq_of_width_pos (C.h_entrance_pos hi)] <;>
    simp [x, y]

theorem stumpSimilarity_entrance (s : Side) :
    tip ((C.stumpSimilarity i a).disk (C.disk i)) a (C.phiIn i) s =
      C.pos (tag i.castSucc s) :=
  (C.stumpSimilarity_chordPoint hi ha _).trans ((C.diskGates i).entrance.tips s)

theorem stumpSimilarity_on (s : Side) :
    let S := C.stumpSimilarity i a
    C.pos (tag i.castSucc s) ∈ (S.disk (C.disk i)).circle ∧
      S.point (C.pos (tag i.succ s)) ∈ (S.disk (C.disk i)).circle := by
  dsimp only
  rw [← C.stumpSimilarity_entrance hi ha, DirectSimilarity.mem_circle]
  exact ⟨tip_mem_circle _ _ _ _, C.exit_on i s⟩

end Entrance

def stumpDomain (C : DiskChain n) (i : Fin (n + 1)) : Set ℝ :=
  Ioo 0 π ∩ {a | |C.phiOut i + C.stumpTurn i a - C.phiIn i| < C.thetaOut i - a}

theorem IsStump.eventually_stumpDomain (hs : C.IsStump i) (hi : i ≠ 0) :
    ∀ᶠ a in 𝓝 (C.thetaIn i), a ∈ C.stumpDomain i :=
  (isOpen_Ioo.eventually_mem (C.thetaIn_mem hi)).and hs.eventually_stump_rails

theorem stump_advance_mem (ha : a ∈ C.stumpDomain i) (s : Side) :
    tipAngle (C.thetaOut i) (C.phiOut i + C.stumpTurn i a) s -
      tipAngle a (C.phiIn i) s ∈ Ioo 0 (2 * π) := by
  have ht : |C.phiOut i + C.stumpTurn i a - C.phiIn i| < C.thetaOut i - a := ha.2
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have hb := (C.diskGates i).exit.gate.angle.2
  cases s <;> simp only [tipAngle, mem_Ioo] <;> constructor <;>
    linarith only [hl, hu, ha.1.1, hb]

structure OutwardStumpRedraw (C D : DiskChain n) (i : Fin (n + 1))
    (a : ℝ) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  entrance : ∀ s, D.pos (tag i.castSucc s) = e (C.pos (tag i.castSucc s))
  incident : D.disk i = ((C.stumpSimilarity i a).disk (C.disk i)).map e
  exterior : C.OutwardSimilarity D i.succ (C.stumpSimilarity i a) e

namespace OutwardStumpRedraw

variable (hr : C.OutwardStumpRedraw D i a e)
include hr

theorem h_entrance : D.h i.castSucc = C.h i.castSucc := by
  rw [h, h, g, g, hr.entrance, hr.entrance, e.dist_map]

theorem h_exit : D.h i.succ = (D.disk i).radius * sin (C.thetaOut i) := by
  rw [hr.exterior.h_eq _ le_rfl, ← (C.diskGates i).exit.width_eq, halfWidth,
    ← mul_assoc, hr.incident]
  rfl

theorem exit (s : Side) :
    D.pos (tag i.succ s) = e (tip ((C.stumpSimilarity i a).disk (C.disk i))
      (C.thetaOut i) (C.phiOut i + C.stumpTurn i a) s) := by
  rw [hr.exterior.pos _ le_rfl, C.stumpSimilarity_exit]

variable (hi : i ≠ 0) (ha : a ∈ C.stumpDomain i)
include hi ha

theorem radius : (D.disk i).radius = C.h i.castSucc / sin a := by
  rw [hr.incident]
  exact C.stumpSimilarity_radius (C.stumpScale_pos hi ha.1)

theorem rail_eq (s : Side) :
    D.rail i s = (D.disk i).radius *
      (tipAngle (C.thetaOut i) (C.phiOut i + C.stumpTurn i a) s - tipAngle a (C.phiIn i) s) := by
  refine D.rail_of_mapped_tips i s hr.exterior.direct hr.incident ?_ (hr.exit s)
    (Ioo_subset_Ico_self (stump_advance_mem ha s))
  rw [C.stumpSimilarity_entrance hi ha.1, hr.entrance]

theorem meanRailAngle : D.meanRailAngle i = C.thetaOut i - a := by
  apply mul_left_cancel₀ (D.disk i).radius_pos.ne'
  rw [← D.mean_rail_eq, hr.rail_eq hi ha, hr.rail_eq hi ha, mean_eq]

theorem turn :
    D.phiOut i - D.phiIn i = C.phiOut i + C.stumpTurn i a - C.phiIn i := by
  have hf := D.rail_sub_eq i
  rw [hr.rail_eq hi ha, hr.rail_eq hi ha] at hf
  simp only [tipAngle] at hf
  apply mul_left_cancel₀ (D.disk i).radius_pos.ne'
  linarith only [hf]

theorem angles : D.thetaIn i = a ∧ D.thetaOut i = C.thetaOut i := by
  have hw : D.thetaOut i - D.thetaIn i = C.thetaOut i - a := hr.meanRailAngle hi ha
  have hs : 0 < sin (C.thetaOut i - a) :=
    sin_pos_of_pos_of_lt_pi (hw ▸ D.meanRailAngle_pos i)
      (sub_lt_self _ ha.1.1 |>.trans_le (C.diskGates i).exit.gate.angle.2)
  have hin : sin (D.thetaIn i) = sin a := by
    apply mul_left_cancel₀ (D.disk i).radius_pos.ne'
    rw [← halfWidth, (D.diskGates i).entrance.width_eq, hr.h_entrance, hr.radius hi ha,
      div_mul_cancel₀ _ (sin_pos_of_mem_Ioo ha.1).ne']
  have hout : sin (D.thetaIn i + (C.thetaOut i - a)) = sin (a + (C.thetaOut i - a)) := by
    rw [← hw, add_sub_cancel, hw, add_sub_cancel]
    apply mul_left_cancel₀ (D.disk i).radius_pos.ne'
    rw [← halfWidth, (D.diskGates i).exit.width_eq, hr.h_exit]
  rw [sin_add, sin_add, hin, add_right_inj, mul_left_inj' hs.ne'] at hout
  have he := injOn_cos (D.diskGates i).entrance.gate.angle (Ioo_subset_Icc_self ha.1) hout
  exact ⟨he, by rwa [he, sub_left_inj] at hw⟩

theorem incident_turn (hc : C.HasPureLabels) :
    D.phiOut i - D.phiIn i =
      levelSign C i.castSucc * sin (D.thetaIn i) - levelSign C i.succ * sin (D.thetaOut i) := by
  obtain ⟨hin, hout⟩ := hr.angles hi ha
  rw [hr.turn hi ha, hin, hout]
  exact (hc.stumpTurn_iff i a _).mpr rfl

theorem outwardTurns (hc : C.HasPureLabels) :
    D.OutwardTurns (levelSign C) i.castSucc :=
  (hr.exterior.stump_turns_iff (hc.fractionTurns.outwardTurns _)).mpr
    ((D.diskGates i).turn_iff_rail_difference.mp (hr.incident_turn hi ha hc))

theorem outwardMean : D.outwardMean i.castSucc = (C.outwardStump hi).H a := by
  apply (hr.exterior.stump_mean_iff hi (C.stumpScale_pos hi ha.1)).mpr
  rw [D.mean_rail_eq, hr.meanRailAngle hi ha, hr.radius hi ha]

theorem realizes (hc : C.HasPureLabels) :
    (C.outwardStump hi).Realizes D a e.linearIsometryEquiv :=
  ⟨hr.outwardTurns hi ha hc, hr.outwardMean hi ha,
    hr.exterior.stump_outwardVector hi (C.stumpScale_pos hi ha.1) hr.entrance⟩

end OutwardStumpRedraw

namespace Motion.CarriesExterior

variable {T : Type*} [TopologicalSpace T] [Zero T] {M : C.Motion T} {t : T}
  (hs : M.CarriesExterior t i.succ (C.stumpSimilarity i a))
  (hin : M.MovesGate t i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
  (hd : M.disk t i = (C.stumpSimilarity i a).disk (C.disk i))
include hs hin hd

theorem stump_incident (hi : i ≠ 0) (ha : a ∈ Ioo 0 π) (s : Side) :
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
      M.pos t (tag i.succ s) ∈ (M.disk t i).circle := by
  rw [hd, hin s, hs.pos _ le_rfl]
  exact C.stumpSimilarity_on hi ha s

end Motion.CarriesExterior

end DiskChain
end DelaunayStretch
