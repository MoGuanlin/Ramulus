module

public import DelaunayStretch.UpperBound.Projections.WedgeRedraw
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts Real Set Side Filter Ladder
open scoped ContDiff Topology

variable {O : Disk} {a φ b ψ θ : ℝ} {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)}

theorem contDiff_rotateAbout (P Q : Pt) :
    ContDiff ℝ ω (fun δ => rotateAbout P δ Q) := by
  apply contDiff_euclidean.mpr
  rw [Fin.forall_fin_two]
  exact ⟨contDiff_const.add ((contDiff_const.mul contDiff_cos).sub
    (contDiff_const.mul contDiff_sin)), contDiff_const.add
      ((contDiff_const.mul contDiff_sin).add (contDiff_const.mul contDiff_cos))⟩

def rotateDisk (P : Pt) (δ : ℝ) (O : Disk) : Disk :=
  ⟨rotateAbout P δ O.center, O.radius, O.radius_pos⟩

@[simp] theorem rotateDisk_zero (P : Pt) (O : Disk) : rotateDisk P 0 O = O := by
  simp [rotateDisk]

@[simp] theorem rotateDisk_center (O : Disk) (δ : ℝ) : rotateDisk O.center δ O = O := by
  have h : rotateAbout O.center δ O.center = O.center := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    constructor <;> simp [rotateAbout, frameVector, x, y]
  simp [rotateDisk, h]

@[simp] theorem halfWidth_rotateDisk (P : Pt) (δ : ℝ) (O : Disk) (θ : ℝ) :
    halfWidth (rotateDisk P δ O) θ = halfWidth O θ := rfl

theorem rotateDisk_chordPoint (P : Pt) (δ : ℝ) (O : Disk) (θ φ u : ℝ) :
    chordPoint (rotateDisk P δ O) θ (φ + δ) u = rotateAbout P δ (chordPoint O θ φ u) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [chordPoint, rotateDisk, rotateAbout, frameVector, halfWidth,
    x, y, cos_add, sin_add] <;> ring

theorem rotateDisk_tip (P : Pt) (δ : ℝ) (O : Disk) (θ φ : ℝ) (s : Side) :
    tip (rotateDisk P δ O) θ (φ + δ) s = rotateAbout P δ (tip O θ φ s) :=
  rotateDisk_chordPoint P δ O θ φ _

structure MovingGate (O : Disk) (θ φ : ℝ) : Prop where
  angle : θ ∈ Icc 0 π
  forward : |φ| < π / 2
  crossing : θ ∈ Ioo 0 π → Straddles O θ φ

namespace MovingGate

theorem of_gate (g : Gate O θ φ) (hf : |φ| < π / 2) : MovingGate O θ φ :=
  ⟨g.angle, hf, g.straddles⟩

theorem of_gateAt {j : Fin (n + 2)} (g : GateAt A j O θ φ) : MovingGate O θ φ :=
  of_gate g.gate g.forward

variable (g : MovingGate O θ φ)
include g

theorem arcPos_tip (s : Side) : O.arcPos s (tip O θ φ s) = tipAngle θ φ s := by
  rw [tip_eq_arcPoint]
  apply O.arcPos_arcPoint
  obtain ⟨hl, hr⟩ := abs_lt.mp g.forward
  cases s <;> simp only [tipAngle, mem_Ioc] <;> constructor <;>
    linarith only [hl, hr, g.angle.1, g.angle.2]

theorem rotate_near (P : Pt) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), MovingGate (rotateDisk P δ O) θ (φ + δ) := by
  have hf : ∀ᶠ δ in 𝓝 (0 : ℝ), |φ + δ| < π / 2 :=
    (continuous_const.add continuous_id).abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using g.forward)
  have hc : ∀ᶠ δ in 𝓝 (0 : ℝ), θ ∈ Ioo 0 π → Straddles (rotateDisk P δ O) θ (φ + δ) := by
    by_cases hθ : θ ∈ Ioo 0 π
    · have hy (s : Side) : Continuous (fun δ => y (rotateAbout P δ (tip O θ φ s))) :=
        (PiLp.continuous_apply _ _ _).comp (contDiff_rotateAbout _ _).continuous
      obtain ⟨hu, hl⟩ := g.crossing hθ
      have up : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < y (rotateAbout P δ (tip O θ φ upper)) :=
        continuousAt_const.eventually_lt (hy upper).continuousAt (by simpa using hu)
      have lo : ∀ᶠ δ in 𝓝 (0 : ℝ), y (rotateAbout P δ (tip O θ φ lower)) < 0 :=
        (hy lower).continuousAt.eventually_lt continuousAt_const (by simpa using hl)
      filter_upwards [up, lo] with δ hu' hl' _
      rw [Straddles, rotateDisk_tip, rotateDisk_tip]
      exact ⟨hu', hl'⟩
    · exact Eventually.of_forall fun _ h => (hθ h).elim
  filter_upwards [hf, hc] with δ hφ hs
  exact ⟨g.angle, hφ, hs⟩

end MovingGate

def gateRail (O : Disk) (a φ b ψ : ℝ) (s : Side) : ℝ :=
  O.radius * (O.arcPos s (tip O b ψ s) - O.arcPos s (tip O a φ s))

theorem gateRail_eq (ha : MovingGate O a φ) (hb : MovingGate O b ψ) (s : Side) :
    gateRail O a φ b ψ s = O.radius * (tipAngle b ψ s - tipAngle a φ s) := by
  rw [gateRail, ha.arcPos_tip, hb.arcPos_tip]

theorem gateRail_mean (ha : MovingGate O a φ) (hb : MovingGate O b ψ) :
    (gateRail O a φ b ψ upper + gateRail O a φ b ψ lower) / 2 = O.radius * (b - a) := by
  rw [gateRail_eq ha hb, gateRail_eq ha hb, mean_eq]

theorem rigid_transport (P : Pt) (hend : A.d (Fin.last (n + 1)) = 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i a φ b ψ, DiskGates A i a φ b ψ →
      let D := rotateDisk P δ (A.disk i)
      MovingGate D a (φ + δ) ∧ MovingGate D b (ψ + δ) ∧
      ψ + δ - (φ + δ) = levelSign A i.castSucc * sin a - levelSign A i.succ * sin b ∧
      ∀ s, tip D a (φ + δ) s = rotateAbout P δ (A.pos (tag i.castSucc s)) ∧
        tip D b (ψ + δ) s = rotateAbout P δ (A.pos (tag i.succ s)) ∧
        gateRail D a (φ + δ) b (ψ + δ) s = A.rail i s := by
  apply eventually_all.mpr
  intro i
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  filter_upwards [(MovingGate.of_gateAt g.entrance).rotate_near P,
    (MovingGate.of_gateAt g.exit).rotate_near P] with δ hin hout a' φ' b' ψ' g'
  obtain ⟨rfl, rfl⟩ := g'.entrance.unique g.entrance
  obtain ⟨rfl, rfl⟩ := g'.exit.unique g.exit
  refine ⟨hin, hout, (fraction_turn_rotate_iff δ).mpr (g.turn hend), fun s => ?_⟩
  rw [rotateDisk_tip, rotateDisk_tip, g.entrance.tips, g.exit.tips, gateRail_eq hin hout,
    DiskChain.rail, g.entrance.arcPos_eq, g.exit.arcPos_eq]
  refine ⟨rfl, rfl, ?_⟩
  cases s <;> simp only [rotateDisk, tipAngle] <;> ring

theorem center_between_terminals (A : DiskChain n) (i : Fin (n + 1)) :
    x (A.pos .source) < x (A.disk i).center ∧ x (A.disk i).center < x (A.pos .sink) := by
  have hl := (GateAt.source A).acute_iff.mp pi_div_two_pos
  have hr := (GateAt.sink A).reverse_acute_iff.mp (by simpa using pi_div_two_pos)
  rw [levelMidpoint_zero] at hl
  rw [levelMidpoint_last] at hr
  exact ⟨hl.trans_le (A.centers.monotone (Fin.zero_le _)),
    (A.centers.monotone (Fin.le_last _)).trans_lt hr⟩

theorem Rotation.rotate_terminal (P : Pt) {V : Pt} (hy : y V = 0) (f : ℝ → ℝ) (e t : ℝ) :
    rotateAbout P (f t - f e) V =
      V + (Rotation.mk (x V - x P) (y P) false f).shift e t := by
  have hxy (Q : Pt) : (!₂[x Q, y Q] : Pt) = Q := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have hv := hxy V
  rw [hy] at hv
  rw [Rotation.shift_eq_rotateAbout]
  simp only [hv, Bool.false_eq_true, ite_false, one_mul, hxy, add_sub_cancel]

structure TwoRails (O : Disk) (a φ b ψ : ℝ) (V : Pt) : Prop where
  entrance : MovingGate O a φ
  exit : MovingGate O b ψ
  inAngle : a ∈ Ioo 0 π
  strict : |ψ - φ| < b - a
  axis : y V = 0
  advance : x O.center < x V
  terminal : b = π → visit O b ψ = V

namespace TwoRails

private theorem strict_turn (g : DiskGates A i a φ b ψ) (hp : ∀ s, 0 < A.rail i s) :
    |ψ - φ| < b - a := by
  refine g.turn_bound.lt_of_ne fun he => ?_
  rcases g.tied_iff.mp he with hu | hl
  · exact (hp upper).ne' hu
  · exact (hp lower).ne' hl

private theorem proper_entrance (g : DiskGates A i a φ b ψ) (hi : i ≠ 0) : a ∈ Ioo 0 π := by
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero hi
  have hg := g.entrance
  rw [Fin.castSucc_succ] at hg
  exact hg.proper_angle

theorem of_diskGates (g : DiskGates A i a φ b ψ) (hi : i ≠ 0) (hp : ∀ s, 0 < A.rail i s) :
    TwoRails (A.disk i) a φ b ψ (A.pos .sink) := by
  refine ⟨.of_gateAt g.entrance, .of_gateAt g.exit, proper_entrance g hi, strict_turn g hp,
    by rw [← A.finish, A.axis], (center_between_terminals A i).2, fun hb => ?_⟩
  have hi' : i = Fin.last n := by
    by_contra hn
    obtain ⟨j, rfl⟩ := i.eq_castSucc_of_ne_last hn
    exact g.exit.proper_angle.2.ne hb
  rw [g.exit.visit_eq, hi', Fin.succ_last, A.finish]

theorem of_diskGates_reverse (g : DiskGates A i a φ b ψ) (hi : i ≠ Fin.last n)
    (hp : ∀ s, 0 < A.rail i s) :
    TwoRails (reversed (A.disk i)) (π - b) ψ (π - a) φ (-A.pos .source) := by
  have hb : b ∈ Ioo 0 π := by
    obtain ⟨j, rfl⟩ := i.eq_castSucc_of_ne_last hi
    exact g.exit.proper_angle
  have hy : y (-A.pos .source) = 0 := by
    change -y (A.pos .source) = 0
    rw [← A.start, A.axis, neg_zero]
  refine ⟨.of_gate g.exit.gate.reverse g.exit.forward,
    .of_gate g.entrance.gate.reverse g.entrance.forward,
    ⟨sub_pos.mpr hb.2, sub_lt_self _ hb.1⟩, ?_, hy, neg_lt_neg (center_between_terminals A i).1,
    fun ha => ?_⟩
  · rw [abs_sub_comm, sub_sub_sub_cancel_left]
    exact strict_turn g hp
  · have hi' : i = 0 := by
      by_contra hn
      exact (sub_lt_self π (proper_entrance g hn).1).ne ha
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    refine ⟨?_, g.entrance.gate.reverse.y_visit.trans hy.symm⟩
    change x (visit (reversed (A.disk i)) (π - a) φ) = -x (A.pos .source)
    rw [x_visit_reversed, g.entrance.visit_eq, hi', Fin.castSucc_zero, A.start]

variable {V : Pt} (g : TwoRails O a φ b ψ V)
include g

theorem rails_near :
    ∀ᶠ δ in 𝓝 (0 : ℝ), MovingGate O b (ψ + δ) ∧ |ψ + δ - φ| < b - a ∧
      (∀ s, 0 < gateRail O a φ b (ψ + δ) s) ∧
      (gateRail O a φ b (ψ + δ) upper + gateRail O a φ b (ψ + δ) lower) / 2 =
        O.radius * (b - a) := by
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), |ψ + δ - φ| < b - a :=
    ((continuous_const.add continuous_id).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simpa using g.strict)
  filter_upwards [g.exit.rotate_near O.center, hs] with δ he hd
  rw [rotateDisk_center] at he
  refine ⟨he, hd, fun s => ?_, gateRail_mean g.entrance he⟩
  rw [gateRail_eq g.entrance he]
  apply mul_pos O.radius_pos
  obtain ⟨hl, hr⟩ := abs_lt.mp hd
  cases s <;> simp only [tipAngle] <;> linarith only [hl, hr]

theorem terminal_motion (e t : ℝ) :
    rotateAbout O.center ((t - e) * sin a) V =
      V + (Rotation.twoRails (x V - x O.center) (y O.center) a).shift e t := by
  rw [sub_mul]
  exact Rotation.rotate_terminal O.center g.axis (fun u => u * sin a) e t

theorem variation {e ν : ℝ} (hturn : ψ - φ = e * sin a - ν * sin b) :
    let r := Rotation.twoRails (x V - x O.center) (y O.center) a
    ContDiffAt ℝ 2 r.angle e ∧ r.curvature e = (x V - x O.center) * sin a ^ 2 ∧
      0 < r.curvature e ∧
      ∀ᶠ t in 𝓝 e, let δ := (t - e) * sin a
        MovingGate O b (ψ + δ) ∧ ψ + δ - φ = t * sin a - ν * sin b ∧
        |ψ + δ - φ| < b - a ∧ (∀ s, 0 < gateRail O a φ b (ψ + δ) s) ∧
        (gateRail O a φ b (ψ + δ) upper + gateRail O a φ b (ψ + δ) lower) / 2 =
          O.radius * (b - a) ∧
        (∀ u, chordPoint O b (ψ + δ) u = rotateAbout O.center δ (chordPoint O b ψ u)) ∧
        rotateAbout O.center δ V = V + r.shift e t := by
  intro r
  obtain ⟨hs, hc, hp⟩ := Rotation.twoRails_curvature (sub_pos.mpr g.advance) g.inAngle
    (y O.center) e
  have hd : Tendsto (fun t => (t - e) * sin a) (𝓝 e) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (t - e) * sin a) :=
      (continuous_id.sub continuous_const).mul continuous_const
    simpa using h.tendsto e
  refine ⟨hs, hc, hp, ?_⟩
  filter_upwards [hd.eventually g.rails_near] with t ht
  obtain ⟨he, hstrict, hpos, hm⟩ := ht
  refine ⟨he, ?_, hstrict, hpos, hm, fun u => ?_, g.terminal_motion e t⟩
  · linarith only [hturn]
  · simpa only [rotateDisk_center] using rotateDisk_chordPoint O.center ((t - e) * sin a) O b ψ u

end TwoRails

end DelaunayStretch.MarkReduction
