module

public import DelaunayStretch.UpperBound.Projections.AxialOrder
public import DelaunayStretch.UpperBound.Projections.ExteriorRotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction.TaggedWedge
open SignedCircleCosts Real Set Side Filter Ladder
open scoped ContDiff Topology

variable {O : Disk} {a φ b ψ e ν : ℝ} {s : Side}
  {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)}

def opposite : Side → Side
  | upper => lower
  | lower => upper

def polarity : Side → ℝ
  | upper => 1
  | lower => -1

@[simp] theorem opposite_opposite (s : Side) : opposite (opposite s) = s := by
  cases s <;> rfl

@[simp] theorem polarity_opposite (s : Side) : polarity (opposite s) = -polarity s := by
  cases s <;> simp [opposite, polarity]

private def mirror (s : Side) (P : Pt) : Pt :=
  match s with
  | upper => P
  | lower => !₂[x P, -y P]

private def view (s : Side) (O : Disk) : Disk :=
  ⟨mirror s O.center, O.radius, O.radius_pos⟩

private theorem mirror_twice (s : Side) (P : Pt) : mirror s (mirror s P) = P := by
  cases s
  · rfl
  · apply PiLp.ext
    rw [Fin.forall_fin_two]
    constructor <;> simp [mirror, x, y]

private theorem mirror_chord (s : Side) (O : Disk) (a φ u : ℝ) :
    chordPoint (view s O) a (polarity s * φ) (polarity s * u) =
      mirror s (chordPoint O a φ u) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  cases s <;> constructor <;>
    simp [chordPoint, halfWidth, view, mirror, polarity, x, y]
  ring

private theorem mirror_rotation (s : Side) (P Q : Pt) (δ : ℝ) :
    mirror s (rotateAbout (mirror s P) δ (mirror s Q)) =
      rotateAbout P (polarity s * δ) Q := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  cases s <;> constructor <;>
    simp [rotateAbout, frameVector, mirror, polarity, x, y] <;> ring

private theorem reverse_tip (O : Disk) (a φ : ℝ) (s : Side) :
    tip (reversed O) (π - a) φ (opposite s) = -tip O a φ s := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  cases s <;> constructor <;> simp [tip, opposite, chordPoint, halfWidth, reversed,
    x, y, sin_pi_sub, cos_pi_sub] <;> ring

theorem reverse_rotation (P Q : Pt) (δ : ℝ) :
    rotateAbout (-P) δ (-Q) = -rotateAbout P δ Q := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [rotateAbout, frameVector, x, y] <;> ring

structure ProperGate (O : Disk) (a φ : ℝ) : Prop where
  angle : a ∈ Ioo 0 π
  forward : |φ| < π / 2
  crossing : Straddles O a φ

theorem ProperGate.moving (g : ProperGate O a φ) : MovingGate O a φ :=
  ⟨Ioo_subset_Icc_self g.angle, g.forward, fun _ => g.crossing⟩

theorem ProperGate.reverse (g : ProperGate O a φ) : ProperGate (reversed O) (π - a) φ := by
  have ha : π - a ∈ Ioo 0 π := ⟨sub_pos.mpr g.angle.2, sub_lt_self _ g.angle.1⟩
  exact ⟨ha, g.forward, (Gate.proper g.angle g.crossing).reverse.straddles ha⟩

private theorem ProperGate.orient (g : ProperGate O a φ) (s : Side) :
    ProperGate (view s O) a (polarity s * φ) := by
  cases s
  · rw [polarity, one_mul]; exact g
  · rw [polarity, neg_one_mul]
    exact ⟨g.angle, by simpa only [abs_neg] using g.forward,
      (Gate.proper g.angle g.crossing).reflect.straddles g.angle⟩

structure Tied (O : Disk) (a φ b ψ : ℝ) (s : Side) : Prop where
  entrance : ProperGate O a φ
  exit : ProperGate O b ψ
  lt : a < b
  turn : ψ - φ = polarity s * (b - a)

namespace Tied

theorem of_diskGates (g : DiskGates A i a φ b ψ) (hz : A.rail i s = 0) :
    Tied (A.disk i) a φ b ψ s := by
  have hn (hi : i = 0 ∨ i = Fin.last n) := (g.rail_pos_of_terminal hi s).ne' hz
  have ha : a ∈ Ioo 0 π := by
    obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero (fun h => hn (.inl h))
    have h := g.entrance
    rw [Fin.castSucc_succ] at h
    exact h.proper_angle
  have hb : b ∈ Ioo 0 π := by
    obtain ⟨j, rfl⟩ := i.eq_castSucc_of_ne_last (fun h => hn (.inr h))
    exact g.exit.proper_angle
  refine ⟨⟨ha, g.entrance.forward, g.entrance.gate.straddles ha⟩,
    ⟨hb, g.exit.forward, g.exit.gate.straddles hb⟩, g.lt, ?_⟩
  cases s <;> simp only [g.rail_upper, g.rail_lower, mul_eq_zero,
    or_iff_right (A.disk i).radius_pos.ne', polarity] at hz ⊢ <;> linarith only [hz]

variable (g : Tied O a φ b ψ s)
include g

theorem reverse : Tied (reversed O) (π - b) ψ (π - a) φ (opposite s) := by
  refine ⟨g.exit.reverse, g.entrance.reverse, sub_lt_sub_left g.lt π, ?_⟩
  rw [← neg_sub ψ φ, g.turn, sub_sub_sub_cancel_left, polarity_opposite, neg_mul]

theorem bound : |ψ - φ| = b - a := by
  rw [g.turn, abs_mul, abs_of_pos (sub_pos.mpr g.lt)]
  cases s <;> simp [polarity]

theorem rails :
    tip O b ψ s = tip O a φ s ∧ gateRail O a φ b ψ s = 0 ∧
      gateRail O a φ b ψ (opposite s) = 2 * O.radius * (b - a) ∧
      0 < gateRail O a φ b ψ (opposite s) := by
  have ht := g.turn
  have he : tipAngle b ψ s = tipAngle a φ s := by
    cases s <;> simp only [polarity, tipAngle] at ht ⊢ <;> linarith only [ht]
  have hp : tipAngle b ψ (opposite s) - tipAngle a φ (opposite s) = 2 * (b - a) := by
    cases s <;> simp only [polarity, opposite, tipAngle] at ht ⊢ <;> linarith only [ht]
  rw [gateRail_eq g.entrance.moving g.exit.moving, gateRail_eq g.entrance.moving g.exit.moving,
    he, hp, sub_self, mul_zero, tip_eq_arcPoint, tip_eq_arcPoint, he]
  exact ⟨rfl, rfl, by ring, mul_pos O.radius_pos (mul_pos two_pos (sub_pos.mpr g.lt))⟩

private theorem normalize :
    polarity s * φ + (b - a) = polarity s * ψ ∧
      UpperWedge (view s O) a (polarity s * φ) (b - a) := by
  have ht := g.turn
  have he : polarity s * φ + (b - a) = polarity s * ψ := by
    cases s <;> simp only [polarity] at ht ⊢ <;> linarith only [ht]
  have hi := g.entrance.orient s
  have ho := g.exit.orient s
  refine ⟨he, sub_pos.mpr g.lt, hi.angle, ?_, hi.forward, ?_, hi.crossing, ?_⟩
  · simpa only [add_sub_cancel] using ho.angle
  · simpa only [he] using ho.forward
  · simpa only [add_sub_cancel, he] using ho.crossing

end Tied

private theorem polarity_twice (s : Side) (u : ℝ) : polarity s * (polarity s * u) = u := by
  cases s <;> simp [polarity]

private theorem restore_chord (s : Side) (O : Disk) (a φ u : ℝ) :
    chordPoint (view s O) a φ u =
      mirror s (chordPoint O a (polarity s * φ) (polarity s * u)) := by
  conv => lhs; rw [← polarity_twice s φ, ← polarity_twice s u, mirror_chord]

private theorem mirror_tip (s : Side) (O : Disk) (a φ : ℝ) :
    tip (view s O) a (polarity s * φ) upper = mirror s (tip O a φ s) := by
  have h := mirror_chord s O a φ (polarity s)
  rw [show polarity s * polarity s = 1 by cases s <;> simp [polarity]] at h
  cases s <;> exact h

private theorem restore_terminal (s : Side) (P V : Pt) (hy : y V = 0) (f : ℝ → ℝ) (e t : ℝ) :
    rotateAbout P (polarity s * (f t - f e)) V = V +
      (Rotation.mk (x V - x (mirror s P)) (y (mirror s P)) (decide (s = lower)) f).shift e t := by
  have hv : (!₂[x V, 0] : Pt) = V := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    exact ⟨rfl, hy.symm⟩
  have hm : mirror s V = V := by
    cases s
    · rfl
    · rw [mirror, hy, neg_zero, hv]
  rw [← mirror_rotation, hm, Rotation.shift_eq_rotateAbout, hv]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  change V 1 = 0 at hy
  cases s <;> constructor <;> simp [mirror, x, y, hy]

structure Motion (O : Disk) (a b e : ℝ) where
  D : ℝ → Disk
  α : ℝ → ℝ
  β : ℝ → ℝ
  δ : ℝ → ℝ
  r : Rotation
  base : D e = O ∧ α e = a ∧ β e = b ∧ δ e = 0
  center : ContDiffAt ℝ ω (fun t => (D t).center) e
  radius : ContDiffAt ℝ ω (fun t => (D t).radius) e
  inAngle : ContDiffAt ℝ ω α e
  outAngle : ContDiffAt ℝ ω β e
  rotation : ContDiffAt ℝ ω δ e
  smooth : ContDiffAt ℝ 2 r.angle e
  curvature : 0 < r.curvature e

theorem Tied.outward (g : Tied O a φ b ψ s) {V : Pt} (hy : y V = 0)
    (hx : AxialBound O (x V)) (ht : ψ - φ = e * sin a - ν * sin b) :
    let P := tip O a φ s
    ∃ m : Motion O a b e, (∀ t, rotateAbout P (m.δ t) V = V + m.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, let D := m.D t
        Tied D (m.α t) φ (m.β t) (ψ + m.δ t) s ∧
        ψ + m.δ t - φ = t * sin (m.α t) - ν * sin (m.β t) ∧
        halfWidth D (m.α t) = halfWidth O a ∧ halfWidth D (m.β t) = halfWidth O b ∧
        D.radius * (m.β t - m.α t) = O.radius * (b - a) + polarity s * halfWidth O a * (t - e) ∧
        ∀ u, chordPoint D (m.α t) φ u = chordPoint O a φ u ∧
          chordPoint D (m.β t) (ψ + m.δ t) u = rotateAbout P (m.δ t) (chordPoint O b ψ u) := by
  intro P
  obtain ⟨he, hu⟩ := g.normalize
  have hb : AxialBound (view s O) (x V) := by
    cases s
    · exact hx
    · exact hx.reflect
  have hs : (if decide (s = lower) then -1 else 1 : ℝ) = polarity s := by
    cases s <;> rfl
  have ht' : b - a = polarity s * e * sin a - polarity s * ν * sin (a + (b - a)) := by
    rw [add_sub_cancel, mul_assoc, mul_assoc, ← mul_sub, ← ht, g.turn, polarity_twice]
  obtain ⟨f, θ, D, hf, hθ, hD, df, dθ, dc, dr, hc, hnear⟩ :=
    hu.exists_redraw (e := e) (ν := polarity s * ν) (decide (s = lower))
      hb.angle hb.height hb.endpoint (by rwa [hs])
  simp only [mirror_tip, hs, add_sub_cancel, he] at hc hnear
  let δ := fun t => polarity s * (f t - (b - a))
  have hd (t : ℝ) : polarity s * (ψ + δ t) = polarity s * φ + f t := by
    rw [mul_add, polarity_twice, ← he, add_assoc, add_sub_cancel]
  have hbase : view s (D e) = O := by rw [hD, view, view, mirror_twice]
  have hcenter : ContDiffAt ℝ ω (fun t => mirror s (D t).center) e := by
    cases s
    · exact dc
    · apply contDiffAt_euclidean.mpr
      rw [Fin.forall_fin_two]
      exact ⟨contDiffAt_euclidean.mp dc 0, (contDiffAt_euclidean.mp dc 1).neg⟩
  refine ⟨⟨fun t => view s (D t), θ, fun t => θ t + f t, δ,
    ⟨x V - x (mirror s P), y (mirror s P), decide (s = lower), f⟩,
    ⟨hbase, hθ, by rw [hθ, hf, add_sub_cancel], by simp [δ, hf]⟩, hcenter, dr, dθ, dθ.add df,
    contDiffAt_const.mul (df.sub contDiffAt_const), df.of_le (by simp), hc⟩, ?_, ?_⟩
  · intro t
    simpa only [hf] using restore_terminal s P V hy f e t
  filter_upwards [hnear] with t h
  obtain ⟨hw, hi, ho, hfix, hrot, hturn, hmean⟩ := h
  have hin := (ProperGate.mk hw.inAngle hw.inForward hw.inCrossing).orient s
  have hout := (ProperGate.mk hw.outAngle hw.outForward hw.outCrossing).orient s
  rw [polarity_twice] at hin
  rw [← hd, polarity_twice] at hout
  refine ⟨⟨hin, hout, lt_add_of_pos_right _ hw.positive, ?_⟩, ?_, hi, ho, ?_, fun u => ?_⟩
  · rw [add_sub_cancel_left, ← polarity_twice s (ψ + δ t - φ), mul_sub, hd, add_sub_cancel_left]
  · rw [← hd, ← mul_sub, mul_assoc, mul_assoc, ← mul_sub] at hturn
    exact mul_left_cancel₀ (by cases s <;> simp [polarity] : polarity s ≠ 0) hturn
  · rw [add_sub_cancel_left]
    exact hmean
  · rw [restore_chord, hfix, mirror_chord, mirror_twice, restore_chord, hd, hrot,
      mirror_chord, mirror_rotation]
    exact ⟨rfl, rfl⟩

structure Step (A : DiskChain n) (i : Fin (n + 1)) (s : Side) (D : Disk)
    (a φ b ψ μ ν d : ℝ) : Prop where
  tied : Tied D a φ b ψ s
  turn : ψ - φ = μ * sin a - ν * sin b
  inWidth : halfWidth D a = A.h i.castSucc
  outWidth : halfWidth D b = A.h i.succ
  mean : (gateRail D a φ b ψ upper + gateRail D a φ b ψ lower) / 2 =
    (A.rail i upper + A.rail i lower) / 2 + d

theorem right (g : DiskGates A i a φ b ψ) (hend : A.d (Fin.last (n + 1)) = 0)
    (hz : A.rail i s = 0) :
    let e := levelSign A i.castSucc
    let P := A.pos (tag i.castSucc s)
    ∃ m : Motion (A.disk i) a b e,
      (∀ t, rotateAbout P (m.δ t) (A.pos .sink) = A.pos .sink + m.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, Step A i s (m.D t) (m.α t) φ (m.β t) (ψ + m.δ t) t (levelSign A i.succ)
          (polarity s * A.h i.castSucc * (t - e)) ∧
        ∀ k, tip (m.D t) (m.α t) φ k = A.pos (tag i.castSucc k) ∧
          tip (m.D t) (m.β t) (ψ + m.δ t) k = rotateAbout P (m.δ t) (A.pos (tag i.succ k)) := by
  intro e P
  have hy : y (A.pos .sink) = 0 := by rw [← A.finish, A.axis]
  obtain ⟨m, hv, hnear⟩ := (Tied.of_diskGates g hz).outward hy
    (AxialBound.to_sink A i) (g.turn hend)
  rw [g.entrance.tips] at hv hnear
  refine ⟨m, hv, ?_⟩
  filter_upwards [hnear] with t h
  obtain ⟨hw, ht, hi, ho, hm, hc⟩ := h
  refine ⟨⟨hw, ht, hi.trans g.entrance.width_eq, ho.trans g.exit.width_eq, ?_⟩, fun k => ?_⟩
  · rw [gateRail_mean hw.entrance.moving hw.exit.moving, g.mean_eq, hm, g.entrance.width_eq]
  · rw [← g.entrance.tips k, ← g.exit.tips k]
    exact hc _

private def Motion.restore (m : Motion (reversed O) (π - b) (π - a) e) : Motion O a b e where
  D t := reversed (m.D t)
  α t := π - m.β t
  β t := π - m.α t
  δ := m.δ
  r := m.r
  base := by
    obtain ⟨hd, ha, hb, hr⟩ := m.base
    rw [hd, ha, hb, sub_sub_cancel, sub_sub_cancel]
    exact ⟨by simp [reversed], rfl, rfl, hr⟩
  center := m.center.neg
  radius := m.radius
  inAngle := contDiffAt_const.sub m.outAngle
  outAngle := contDiffAt_const.sub m.inAngle
  rotation := m.rotation
  smooth := m.smooth
  curvature := m.curvature

private theorem restore_tip (O : Disk) (a φ : ℝ) (s : Side) :
    tip (reversed O) (π - a) φ s = -tip O a φ (opposite s) := by
  simpa only [opposite_opposite] using reverse_tip O a φ (opposite s)

theorem left (g : DiskGates A i a φ b ψ) (hend : A.d (Fin.last (n + 1)) = 0)
    (hz : A.rail i s = 0) :
    let e := levelSign A i.succ
    let P := A.pos (tag i.succ s)
    ∃ m : Motion (A.disk i) a b e,
      (∀ t, rotateAbout P (m.δ t) (A.pos .source) = A.pos .source - m.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, Step A i s (m.D t) (m.α t) (φ + m.δ t) (m.β t) ψ
          (levelSign A i.castSucc) t (-polarity s * A.h i.succ * (t - e)) ∧
        ∀ k, tip (m.D t) (m.α t) (φ + m.δ t) k =
            rotateAbout P (m.δ t) (A.pos (tag i.castSucc k)) ∧
          tip (m.D t) (m.β t) ψ k = A.pos (tag i.succ k) := by
  intro e P
  have hy : y (-A.pos .source) = 0 := by
    change -y (A.pos .source) = 0
    rw [← A.start, A.axis, neg_zero]
  obtain ⟨m, hv, hnear⟩ := (Tied.of_diskGates g hz).reverse.outward hy
    (AxialBound.to_source A i) (g.reverse_turn hend)
  rw [reverse_tip, g.exit.tips] at hv hnear
  refine ⟨m.restore, fun t => ?_, ?_⟩
  · have h := hv t
    rw [reverse_rotation, neg_eq_iff_eq_neg, neg_add, neg_neg, ← sub_eq_add_neg] at h
    exact h
  filter_upwards [hnear] with t h
  obtain ⟨hw, ht, hi, ho, hm, hc⟩ := h
  have hg := hw.reverse
  rw [opposite_opposite] at hg
  simp only [Motion.restore]
  refine ⟨⟨hg, fraction_turn_reverse_iff.mpr ht, ?_, ?_, ?_⟩, fun k => ?_⟩
  · rw [halfWidth, sin_pi_sub]
    exact ho.trans g.entrance.reversed_width_eq
  · rw [halfWidth, sin_pi_sub]
    exact hi.trans g.exit.reversed_width_eq
  · rw [gateRail_mean hg.entrance.moving hg.exit.moving, g.mean_eq, sub_sub_sub_cancel_left]
    rw [sub_sub_sub_cancel_left, g.exit.reversed_width_eq, polarity_opposite] at hm
    exact hm
  · have htip : tip (m.D t) (m.α t) ψ (opposite k) =
          tip (reversed (A.disk i)) (π - b) ψ (opposite k) ∧
        tip (m.D t) (m.β t) (φ + m.δ t) (opposite k) =
          rotateAbout (-P) (m.δ t) (tip (reversed (A.disk i)) (π - a) φ (opposite k)) := hc _
    rw [reverse_tip, reverse_tip, reverse_rotation, g.entrance.tips, g.exit.tips] at htip
    rw [restore_tip, restore_tip, htip.1, htip.2, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩

end DelaunayStretch.MarkReduction.TaggedWedge
