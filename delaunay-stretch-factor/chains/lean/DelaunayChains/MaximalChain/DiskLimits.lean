module

public import DelaunayChains.MaximalChain.EndpointLift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.LiminfLimsup

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ} {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n}

def centerHeightFrom (l r : ℝ) (p : Pt) : ℝ :=
  ((x p - l) * (x p - r) + y p ^ 2) / (2 * y p)

theorem tendsto_pt {ι : Type*} {l : Filter ι} {p : ι → Pt} {q : Pt}
    (hx : Tendsto (fun k => x (p k)) l (𝓝 (x q)))
    (hy : Tendsto (fun k => y (p k)) l (𝓝 (y q))) : Tendsto p l (𝓝 q) := by
  have hp : Tendsto (fun k => (p k).ofLp) l (𝓝 q.ofLp) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hp

structure IsDiskLimit (C : ℕ → DiskChain n) (ε : ℝ) (D : GateData n)
    (O : Fin (n + 1) → Disk) : Prop extends IsGateLimit C ε D where
  tendsto_center : ∀ i, Tendsto (fun k => ((C k).disk i).center) atTop (𝓝 (O i).center)
  tendsto_radius : ∀ i, Tendsto (fun k => ((C k).disk i).radius) atTop (𝓝 (O i).radius)

namespace IsGateLimit

variable (h : IsGateLimit C ε D) (i : Fin (n + 1))
include h

theorem tendsto_centerY_of_incident (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    Tendsto (fun k => y ((C k).disk i).center) atTop
      (𝓝 (centerHeightFrom (D.leftX i) (D.rightX i) (D.pos (.gate j s)))) := by
  have hx := h.tendsto_pos_x (.gate j s)
  have hy := h.tendsto_pos_y (.gate j s)
  have hne : y (D.pos (.gate j s)) ≠ 0 := by
    cases s
    · exact (h.straddle j).1.ne'
    · exact (h.straddle j).2.ne
  have num := ((hx.sub (h.tendsto_leftX i)).mul (hx.sub (h.tendsto_rightX i))).add (hy.pow 2)
  have den := hy.const_mul 2
  have hd := mul_ne_zero two_ne_zero hne
  refine (num.div den hd).congr' ?_
  filter_upwards [den.eventually_ne hd] with k hk
  rw [Pi.div_apply, div_eq_iff hk, circle_coordinates _ _ (gate_on_incident (C k) i j hi s),
    mul_comm 2 (y ((C k).disk i).center), mul_assoc]

theorem tendsto_centerX_midpoint :
    Tendsto (fun k => x ((C k).disk i).center) atTop (𝓝 ((D.leftX i + D.rightX i) / 2)) :=
  (((h.tendsto_leftX i).add (h.tendsto_rightX i)).div_const 2).congr
    fun k => (centerX_eq (C k) i).symm

theorem tendsto_radius_sq_of_centerY {Y : ℝ}
    (hy : Tendsto (fun k => y ((C k).disk i).center) atTop (𝓝 Y)) :
    Tendsto (fun k => ((C k).disk i).radius ^ 2) atTop
      (𝓝 (Y ^ 2 + (D.rightX i - D.leftX i) ^ 2 / 4)) := by
  have hw := (h.tendsto_rightX i).sub (h.tendsto_leftX i)
  exact ((hy.pow 2).add ((hw.pow 2).div_const 4)).congr fun k => (radius_sq_eq (C k) i).symm

theorem exists_disk :
    ∃ O : Disk, Tendsto (fun k => ((C k).disk i).center) atTop (𝓝 O.center) ∧
      Tendsto (fun k => ((C k).disk i).radius) atTop (𝓝 O.radius) := by
  obtain ⟨j, hi⟩ := exists_incident_gate h.seq.one_le i
  let Y := centerHeightFrom (D.leftX i) (D.rightX i) (D.pos (.gate j upper))
  have hy := h.tendsto_centerY_of_incident i j hi upper
  have hw := sub_pos.mpr (h.axis_bounds i).2.1
  have hr : 0 < Y ^ 2 + (D.rightX i - D.leftX i) ^ 2 / 4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg Y) (div_pos (sq_pos_of_pos hw) (by norm_num))
  refine ⟨⟨!₂[(D.leftX i + D.rightX i) / 2, Y], _, Real.sqrt_pos.mpr hr⟩,
    tendsto_pt (h.tendsto_centerX_midpoint i) hy, ?_⟩
  exact (h.tendsto_radius_sq_of_centerY i hy).sqrt.congr fun k =>
    Real.sqrt_sq ((C k).disk i).radius_pos.le

theorem exists_diskLimit : ∃ O, IsDiskLimit C ε D O := by
  choose O hc hr using h.exists_disk
  exact ⟨O, h, hc, hr⟩

end IsGateLimit

theorem IsMaximizingSequence.exists_diskLimit (h : IsMaximizingSequence C ε) :
    ∃ (φ : ℕ → ℕ) (D : GateData n) (O : Fin (n + 1) → Disk),
      StrictMono φ ∧ IsDiskLimit (C ∘ φ) ε D O := by
  obtain ⟨φ, D, hφ, hg⟩ := h.exists_gateLimit
  obtain ⟨O, ho⟩ := hg.exists_diskLimit
  exact ⟨φ, D, O, hφ, ho⟩

namespace IsDiskLimit

variable {O : Fin (n + 1) → Disk} (h : IsDiskLimit C ε D O) (i : Fin (n + 1))
include h

theorem tendsto_centerX :
    Tendsto (fun k => x ((C k).disk i).center) atTop (𝓝 (x (O i).center)) :=
  (continuous_x.tendsto _).comp (h.tendsto_center i)

theorem tendsto_centerY :
    Tendsto (fun k => y ((C k).disk i).center) atTop (𝓝 (y (O i).center)) :=
  (continuous_y.tendsto _).comp (h.tendsto_center i)

theorem centerY_eq_of_incident (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    y (O i).center = centerHeightFrom (D.leftX i) (D.rightX i) (D.pos (.gate j s)) :=
  tendsto_nhds_unique (h.tendsto_centerY i) (h.tendsto_centerY_of_incident i j hi s)

theorem centerX_eq : x (O i).center = (D.leftX i + D.rightX i) / 2 :=
  tendsto_nhds_unique (h.tendsto_centerX i) (h.tendsto_centerX_midpoint i)

theorem radius_sq_eq :
    (O i).radius ^ 2 = y (O i).center ^ 2 + (D.rightX i - D.leftX i) ^ 2 / 4 :=
  tendsto_nhds_unique ((h.tendsto_radius i).pow 2)
    (h.tendsto_radius_sq_of_centerY i (h.tendsto_centerY i))

theorem centers : Monotone fun i => x (O i).center :=
  fun a b hab => le_of_tendsto_of_tendsto' (h.tendsto_centerX a) (h.tendsto_centerX b)
    fun k => (C k).centers.monotone hab

theorem centerX_between : 0 < x (O i).center ∧ x (O i).center < 1 := by
  obtain ⟨hl, hw, hr⟩ := h.axis_bounds i
  rw [h.centerX_eq i]
  exact ⟨hl.trans_lt (left_lt_add_div_two.mpr hw), (add_div_two_lt_right.mpr hw).trans_le hr⟩

theorem axis_width : |y (O i).center| < (O i).radius := by
  apply abs_lt_of_sq_lt_sq _ (O i).radius_pos.le
  rw [h.radius_sq_eq i]
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (sub_pos.mpr (h.axis_bounds i).2.1))
    (by norm_num))

theorem radius_ge : gateDistLowerBound n ε ≤ (O i).radius := by
  apply (sq_le_sq₀ h.seq.lowerBound_pos.le (O i).radius_pos.le).mp
  rw [h.radius_sq_eq i]
  have hw := (sq_le_sq₀ (mul_nonneg zero_le_two h.seq.lowerBound_pos.le)
    (sub_nonneg.mpr (h.axis_bounds i).2.1.le)).mpr (h.axis_width_ge i)
  linarith only [hw, sq_nonneg (y (O i).center)]

theorem exists_radius_bound :
    ∃ B : ℝ, ∀ k i, |y ((C k).disk i).center| < ((C k).disk i).radius ∧
      ((C k).disk i).radius ≤ B := by
  have bounds (a : Fin (n + 1)) : ∃ b : ℝ, ∀ k, ((C k).disk a).radius ≤ b := by
    obtain ⟨b, hb⟩ := (h.tendsto_radius a).bddAbove_range
    exact ⟨b, fun k => hb ⟨k, rfl⟩⟩
  choose b hb using bounds
  obtain ⟨a, ha⟩ := Finite.exists_max b
  exact ⟨b a, fun k j => ⟨MaximalChain.axis_width (C k) j, (hb j k).trans (ha j)⟩⟩

end IsDiskLimit
end DelaunayChains.MaximalChain
