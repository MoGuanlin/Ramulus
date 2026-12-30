module

public import DelaunayStretch.Criticality.RailTraversal
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side Set
open scoped ComplexConjugate Real Topology

variable {e : Pt ≃ᵃⁱ[ℝ] Pt}

theorem exists_queryAxis_of_det_eq_one (he : LinearEquiv.det e.linear = 1) (o : Pt) :
    ∃ (d : Pt) (hd : ‖d‖ = 1), e =
      (queryAxis o hd).trans (AffineIsometryEquiv.vaddConst ℝ (e o)) := by
  let b := Complex.orthonormalBasisOneI.repr
  let f := (b.trans e.linearIsometryEquiv).trans b.symm
  have hf : LinearEquiv.det f.toLinearEquiv = 1 :=
    (LinearEquiv.det_conj e.linear b.symm.toLinearEquiv).trans he
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex f
  · let d := b (conj (a : ℂ))
    have hd : ‖d‖ = 1 := by simp [d]
    refine ⟨d, hd, AffineIsometryEquiv.ext fun p => ?_⟩
    change e p = queryAxis o hd p + e o
    have hp : e.linearIsometryEquiv (p - o) = e p - e o := e.map_vsub p o
    rw [← sub_eq_iff_eq_add, ← hp, queryAxis_apply]
    change _ = b (conj (b.symm (b (conj (a : ℂ)))) * b.symm (p - o))
    rw [b.symm_apply_apply, Complex.conj_conj, ← rotation_apply, ← ha]
    simp only [f, LinearIsometryEquiv.trans_apply, b.apply_symm_apply]
  · rw [ha, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans,
      linearEquiv_det_rotation, Complex.linearEquiv_det_conjLIE, one_mul] at hf
    have : (-1 : ℝ) = 1 := congrArg Units.val hf
    norm_num at this

namespace Disk

theorem exists_arcPoint_shift (he : LinearEquiv.det e.linear = 1) (s : Side) :
    ∃ δ : ℝ, ∀ (O : Disk) (θ : ℝ),
      e (O.arcPoint s θ) = (O.map e).arcPoint s (θ + δ) := by
  obtain ⟨d, hd, heq⟩ := exists_queryAxis_of_det_eq_one he 0
  have hu (O : Disk) (θ : ℝ) :
      e (O.arcPoint upper θ) = (O.map e).arcPoint upper (θ + directionAngle d) := by
    rw [heq]
    change queryAxis 0 hd (O.arcPoint upper θ) + e 0 = _
    rw [queryAxis_arcPoint]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp [arcPoint, map, x, y, add_right_comm]
  cases s with
  | upper => exact ⟨_, hu⟩
  | lower =>
    refine ⟨-directionAngle d, fun O θ => ?_⟩
    rw [← O.arcPoint_pi_sub, hu, ← (O.map e).arcPoint_pi_sub,
      show π - θ + directionAngle d = π - (θ + -directionAngle d) by ring]

variable (O : Disk) (s : Side) {p q : Pt}

theorem coe_arcPos_sub_map (he : LinearEquiv.det e.linear = 1)
    (hp : p ∈ O.circle) (hq : q ∈ O.circle) :
    (↑((O.map e).arcPos s (e q) - (O.map e).arcPos s (e p)) : Real.Angle) =
      ↑(O.arcPos s q - O.arcPos s p) := by
  obtain ⟨δ, hδ⟩ := exists_arcPoint_shift he s
  have h (z : Pt) (hz : z ∈ O.circle) :
      ((O.map e).arcPos s (e z) : Real.Angle) = ↑(O.arcPos s z + δ) := by
    apply (O.map e).angle_eq_of_arcPoint_eq s
    rw [(O.map e).arcPoint_arcPos s ((O.mem_circle_map e z).mpr hz), ← hδ,
      O.arcPoint_arcPos s hz]
  rw [Real.Angle.coe_sub, h q hq, h p hp, ← Real.Angle.coe_sub, add_sub_add_right_eq_sub]

theorem arcPos_sub_mem_Ico (h : O.arcPos s p ≤ O.arcPos s q) :
    O.arcPos s q - O.arcPos s p ∈ Ico 0 (2 * π) :=
  ⟨sub_nonneg.mpr h, (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)⟩

theorem arcPos_sub_map (he : LinearEquiv.det e.linear = 1)
    (hp : p ∈ O.circle) (hq : q ∈ O.circle) (h : O.arcPos s p ≤ O.arcPos s q)
    (h' : (O.map e).arcPos s (e p) ≤ (O.map e).arcPos s (e q)) :
    (O.map e).arcPos s (e q) - (O.map e).arcPos s (e p) = O.arcPos s q - O.arcPos s p := by
  apply AddCircle.injOn_coe_Ico (2 * π) 0
  · rw [zero_add]
    exact (O.map e).arcPos_sub_mem_Ico s h'
  · rw [zero_add]
    exact O.arcPos_sub_mem_Ico s h
  · exact O.coe_arcPos_sub_map s he hp hq

end Disk

namespace DiskChain

variable {n m : ℕ}

theorem rail_eq_of_rigid (C : DiskChain n) (D : DiskChain m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (s : Side)
    (he : LinearEquiv.det e.linear = 1) (hd : D.disk j = (C.disk i).map e)
    (ha : D.pos (tag j.castSucc s) = e (C.pos (tag i.castSucc s)))
    (hb : D.pos (tag j.succ s) = e (C.pos (tag i.succ s))) :
    D.rail j s = C.rail i s := by
  have ho := D.ordered j s
  rw [hd, ha, hb] at ho
  rw [rail, rail, hd, ha, hb, (C.disk i).arcPos_sub_map s he
    (C.entrance_on i s) (C.exit_on i s) (C.ordered i s) ho]
  rfl

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] {C : DiskChain n}
  (M : C.Motion T) {t : T}

theorem weight_rail_of_rigid (h : M.Admissible t) (i : Fin (n + 1)) (s : Side)
    (he : LinearEquiv.det e.linear = 1) (hd : M.disk t i = (C.disk i).map e)
    (ha : M.pos t (tag i.castSucc s) = e (C.pos (tag i.castSucc s)))
    (hb : M.pos t (tag i.succ s) = e (C.pos (tag i.succ s))) :
    M.weight t (.rail i s) = C.weight (.rail i s) := by
  rw [← M.chain_weight h]
  apply C.rail_eq_of_rigid (M.chain h) i i s (e := e.trans (M.axis t))
  · change LinearEquiv.det (e.linear.trans (M.axis t).linear) = 1
    rw [LinearEquiv.det_trans, M.det_axis, he, one_mul]
  · rw [M.chain_disk, alignedDisk, hd]
    rfl
  · rw [M.chain_pos, alignedPos, ha]
    rfl
  · rw [M.chain_pos, alignedPos, hb]
    rfl

def MovesGate (t : T) (k : Fin (n + 2)) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop :=
  ∀ s, M.pos t (tag k s) = e (C.pos (tag k s))

structure RigidAt (t : T) (i : Fin (n + 1)) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  direct : LinearEquiv.det e.linear = 1
  disk : M.disk t i = (C.disk i).map e
  entrance : M.MovesGate t i.castSucc e
  exit : M.MovesGate t i.succ e

variable {M} {k : Fin (n + 2)} {i : Fin (n + 1)}

theorem MovesGate.dist_eq (hg : M.MovesGate t k e) :
    dist (M.pos t (tag k upper)) (M.pos t (tag k lower)) = C.g k := by
  rw [hg upper, hg lower, e.dist_map]
  rfl

theorem MovesGate.g_eq (hg : M.MovesGate t k e) (h : M.Admissible t) :
    (M.chain h).g k = C.g k :=
  (M.chain_g h k).trans hg.dist_eq

theorem MovesGate.weight_rung {j : Fin n} (hg : M.MovesGate t j.castSucc.succ e) :
    M.weight t (.rung j) = C.weight (.rung j) := by
  simpa only [tag_gate, weight, DiskChain.weight] using hg.dist_eq

theorem RigidAt.incident (hr : M.RigidAt t i e) (s : Side) :
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
      M.pos t (tag i.succ s) ∈ (M.disk t i).circle := by
  rw [hr.disk, hr.entrance s, hr.exit s, Disk.mem_circle_map, Disk.mem_circle_map]
  exact ⟨C.entrance_on i s, C.exit_on i s⟩

theorem RigidAt.preserves_tie (hr : M.RigidAt t i e) (s : Side) (hz : C.rail i s = 0) :
    M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s) := by
  rw [hr.entrance s, hr.exit s, (C.rail_eq_zero_iff i s).mp hz]

theorem RigidAt.weight_rail (hr : M.RigidAt t i e) (h : M.Admissible t) (s : Side) :
    M.weight t (.rail i s) = C.weight (.rail i s) :=
  M.weight_rail_of_rigid h i s hr.direct hr.disk (hr.entrance s) (hr.exit s)

def RigidExcept (M : C.Motion T) (t : T) (i : Fin (n + 1)) : Prop :=
  ∀ j, j ≠ i → ∃ e, M.RigidAt t j e

theorem eventually_admissible_of_rigidExcept (M : C.Motion T) (i : Fin (n + 1)) :
    ∀ᶠ t in 𝓝 0, M.RigidExcept t i →
      (∀ s, M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
        M.pos t (tag i.succ s) ∈ (M.disk t i).circle) →
      (∀ s, C.rail i s = 0 →
        M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s) ∨
        M.entranceArcPos t i s < M.exitArcPos t i s) →
      M.Admissible t := by
  filter_upwards [M.eventually_admissible] with t ht hr hon htie
  apply ht
  · intro j s
    by_cases hj : j = i
    · exact hj.symm ▸ hon s
    obtain ⟨_, h⟩ := hr j hj
    exact h.incident s
  · intro j s hz
    by_cases hj : j = i
    · subst j
      exact htie s hz
    obtain ⟨_, h⟩ := hr j hj
    exact Or.inl (h.preserves_tie s hz)

theorem RigidExcept.movesGate (hr : M.RigidExcept t i) (j : Fin n) :
    ∃ e, M.MovesGate t j.castSucc.succ e := by
  by_cases hj : j.castSucc = i
  · obtain ⟨e, h⟩ := hr j.succ (j.castSucc_lt_succ.ne'.trans_eq hj)
    rw [← Fin.castSucc_succ]
    exact ⟨e, h.entrance⟩
  · obtain ⟨e, h⟩ := hr j.castSucc hj
    exact ⟨e, h.exit⟩

theorem RigidExcept.weight_eq (hr : M.RigidExcept t i) (h : M.Admissible t) :
    ∀ f, (∀ s, f ≠ .rail i s) → M.weight t f = C.weight f := by
  rintro (⟨j, s⟩ | ⟨j⟩) hf
  · obtain ⟨_, hj⟩ := hr j (fun he => hf s (he ▸ rfl))
    exact hj.weight_rail h s
  · obtain ⟨_, hg⟩ := hr.movesGate j
    exact hg.weight_rung

end Motion
end DiskChain
end DelaunayStretch
