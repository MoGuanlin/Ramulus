module

public import DelaunayStretch.Criticality.StumpCriticality
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Side Set
open scoped ContDiff Real Topology

namespace Wedge

def increment (a b w t : ℝ) : ℝ := f a b (w + t) - f a b w

variable {a b w : ℝ}

theorem contDiffAt_f (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (f a b) w := by
  rw [show f a b = fun u => 2 * radius a b u * u from funext (f_eq_two_mul_radius a b)]
  exact (contDiffAt_const.mul (contDiffAt_radius ha hb hw)).mul contDiffAt_id

theorem contDiffAt_increment (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (increment a b w) 0 := by
  have hf := contDiffAt_f ha hb (show w + 0 ∈ Ioo 0 π by rwa [add_zero])
  exact (hf.fun_comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

theorem deriv_increment (a b w : ℝ) :
    deriv (increment a b w) = fun t => deriv (f a b) (w + t) := by
  funext t
  unfold increment
  rw [deriv_sub_const, deriv_comp_const_add]

theorem deriv2_increment (a b w : ℝ) :
    deriv (deriv (increment a b w)) = fun t => deriv (deriv (f a b)) (w + t) := by
  rw [deriv_increment]
  exact funext (deriv_comp_const_add _ w)

end Wedge

namespace DiskChain

variable {n : ℕ}

theorem Motion.chain_wedge_angle {T : Type*} [TopologicalSpace T] [Zero T]
    {C : DiskChain n} (M : C.Motion T) {t : T} (ha : M.Admissible t)
    (i : Fin (n + 1)) {s : Side} (hz : (M.chain ha).rail i s = 0) :
    (M.chain ha).meanRailAngle i =
      ∠ (M.pos t (tag i.castSucc s.opposite)) (M.pos t (tag i.castSucc s))
        (M.pos t (tag i.succ s.opposite)) := by
  rw [← (M.chain ha).wedge_tip_angle i hz]
  exact (M.axis t).toAffineIsometry.angle_map _ _ _

variable (C : DiskChain n) (i : Fin (n + 1)) (hz : C.rail i upper = 0) {t : ℝ}

def wedgeTipMotion : C.Motion ℝ :=
  C.suffixRotation i (C.pos (tag i.castSucc upper)) (C.wedgeDisk i hz)
    (C.wedgeDisk_zero i hz) (C.wedgeRotation i hz).1.continuousAt

theorem wedgeTipMotion_rotatesSuffix :
    (C.wedgeTipMotion i hz).RotatesSuffix i (C.pos (tag i.castSucc upper)) :=
  C.suffixRotation_rotatesSuffix i _ _ _ _

@[simp] theorem wedgeTipMotion_disk_self (t : ℝ) :
    (C.wedgeTipMotion i hz).disk t i = C.wedgeDisk i hz t := by
  simp only [wedgeTipMotion, suffixRotation_disk_self]

theorem wedgeTipMotion_tie (t : ℝ) :
    (C.wedgeTipMotion i hz).pos t (tag i.castSucc upper) =
      (C.wedgeTipMotion i hz).pos t (tag i.succ upper) := by
  have h := C.wedgeTipMotion_rotatesSuffix i hz
  rw [h.entrance, h.exit]
  exact (C.tipRotation_upper i hz t).symm

theorem wedgeTipMotion_incident (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    (C.wedgeTipMotion i hz).Incident t := by
  rw [(C.wedgeTipMotion_rotatesSuffix i hz).incident_iff, C.wedgeTipMotion_disk_self]
  exact C.wedgeDisk_on i hz ht

theorem eventually_admissible_wedgeTipMotion :
    ∀ᶠ t in 𝓝 0, (C.wedgeTipMotion i hz).Admissible t := by
  filter_upwards [C.eventually_wedge_angle i hz,
    (C.wedgeTipMotion i hz).eventually_admissible_of_rigidExcept i] with t ht ha
  refine ha ((C.wedgeTipMotion_rotatesSuffix i hz).rigidExcept t)
    (C.wedgeTipMotion_incident i hz ht i) ?_
  rintro (_ | _) he
  · exact Or.inl (C.wedgeTipMotion_tie i hz t)
  · exact ((C.rail_opposite_pos i hz).ne' he).elim

theorem wedgeTipMotion_chain_upper (ha : (C.wedgeTipMotion i hz).Admissible t) :
    ((C.wedgeTipMotion i hz).chain ha).rail i upper = 0 :=
  ((C.wedgeTipMotion i hz).chain_rail_eq_zero_iff ha i upper).mpr (C.wedgeTipMotion_tie i hz t)

theorem wedgeTipMotion_chain_angle (ha : (C.wedgeTipMotion i hz).Admissible t)
    (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ((C.wedgeTipMotion i hz).chain ha).meanRailAngle i = C.meanRailAngle i + t := by
  have h := C.wedgeTipMotion_rotatesSuffix i hz
  rw [Motion.chain_wedge_angle _ ha i (C.wedgeTipMotion_chain_upper i hz ha),
    h.entrance, h.entrance, h.exit]
  exact C.tipRotation_angle i hz ht

theorem wedgeTipMotion_chain_lower (ha : (C.wedgeTipMotion i hz).Admissible t)
    (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ((C.wedgeTipMotion i hz).chain ha).rail i lower =
      Wedge.f (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i + t) := by
  have h := C.wedgeTipMotion_rotatesSuffix i hz
  have he := ((C.wedgeTipMotion i hz).chain ha).rail_opposite_eq_f i
    (C.wedgeTipMotion_chain_upper i hz ha)
  rwa [opposite_upper, h.chain_g ha, h.chain_g ha, C.wedgeTipMotion_chain_angle i hz ha ht] at he

theorem wedgeTipMotion_weight_eq (ha : (C.wedgeTipMotion i hz).Admissible t)
    (e : Edge n) (he : e ≠ .rail i lower) :
    (C.wedgeTipMotion i hz).weight t e = C.weight e := by
  by_cases hu : e = .rail i upper
  · rw [hu, ← Motion.chain_weight _ ha, weight, weight, C.wedgeTipMotion_chain_upper i hz ha, hz]
  apply ((C.wedgeTipMotion_rotatesSuffix i hz).rigidExcept t).weight_eq ha e
  rintro (_ | _)
  · exact hu
  · exact he

theorem eventually_wedgeTipMotion_weights :
    ∀ᶠ t in 𝓝 0,
      (C.wedgeTipMotion i hz).weight t (.rail i lower) - C.rail i lower =
        Wedge.increment (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) t ∧
      ∀ e, e ≠ .rail i lower → (C.wedgeTipMotion i hz).weight t e = C.weight e := by
  filter_upwards [C.eventually_admissible_wedgeTipMotion i hz, C.eventually_wedge_angle i hz]
    with t ha ht
  refine ⟨?_, C.wedgeTipMotion_weight_eq i hz ha⟩
  rw [← Motion.chain_weight _ ha, weight, C.wedgeTipMotion_chain_lower i hz ha ht, Wedge.increment]
  exact congrArg (_ - ·) (C.rail_opposite_eq_f i hz)

theorem eventually_wedgeTipMotion_pathIncrement :
    ∀ᶠ t in 𝓝 0, ∀ q : TerminalPath n,
      pathIncrement C.weight ((C.wedgeTipMotion i hz).weight t) q =
        if Edge.rail i lower ∈ usedEdges q.val then
          Wedge.increment (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) t
        else 0 := by
  filter_upwards [C.eventually_wedgeTipMotion_weights i hz] with t ht q
  split
  next he => exact (pathIncrement_eq_single he (fun e _ => ht.2 e)).trans ht.1
  next he =>
    apply pathIncrement_eq_zero
    exact fun e hem => ht.2 e (fun h => he (h ▸ hem))

theorem eventuallyEq_wedgeTipMotion_P_of_not_critical_lower
    (hn : ¬ Critical C.weight (.rail i lower)) :
    (C.wedgeTipMotion i hz).P =ᶠ[𝓝 0] fun _ => C.P := by
  have h := (C.wedgeTipMotion i hz).eventuallyEq_P_sub (Δ := fun _ => 0) le_rfl
    (C.eventually_admissible_wedgeTipMotion i hz) (by
      filter_upwards [C.eventually_wedgeTipMotion_pathIncrement i hz] with t ht q hq
      rw [ht, ite_eq_right (not_critical_iff.mp hn q hq)])
  filter_upwards [h] with t ht using sub_eq_zero.mp ht

theorem eventuallyEq_wedgeTipMotion_P_of_not_critical_upper
    (hn : ¬ Critical C.weight (.rail i upper)) :
    (C.wedgeTipMotion i hz).P =ᶠ[𝓝 0] fun t =>
      C.P + Wedge.increment (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) t := by
  have h := (C.wedgeTipMotion i hz).eventuallyEq_P_sub
    (Δ := Wedge.increment (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i)) le_rfl
    (C.eventually_admissible_wedgeTipMotion i hz) (by
      filter_upwards [C.eventually_wedgeTipMotion_pathIncrement i hz] with t ht q hq
      rw [ht, ite_eq_left (hq.rail_mem_of_not_critical (s := lower) hn)])
  filter_upwards [h] with t ht using sub_eq_iff_eq_add'.mp ht

theorem wedgeTipMotion_P_derivatives (hn : ¬ Critical C.weight (.rail i upper)) :
    let P := (C.wedgeTipMotion i hz).P
    let F := Wedge.f (C.g i.castSucc) (C.g i.succ)
    ContDiffAt ℝ ∞ P 0 ∧ deriv P 0 = deriv F (C.meanRailAngle i) ∧
      deriv (deriv P) 0 = deriv (deriv F) (C.meanRailAngle i) := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  have hc := Wedge.contDiffAt_increment hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem
  have he := C.eventuallyEq_wedgeTipMotion_P_of_not_critical_upper i hz hn
  refine ⟨(contDiffAt_const.add hc).congr_of_eventuallyEq he, ?_, ?_⟩
  · simp only [he.deriv_eq, deriv_const_add', Wedge.deriv_increment, add_zero]
  · simp only [he.deriv.deriv_eq, deriv_const_add', Wedge.deriv2_increment, add_zero]

end DiskChain
end DelaunayStretch
