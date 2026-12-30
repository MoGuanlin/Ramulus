module

public import DelaunayStretch.UpperBound.Projections.TaggedWedge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction.IncidentDisk
open SignedCircleCosts Real Set Side Filter Ladder
open TaggedWedge (opposite polarity)
open scoped ContDiff Topology

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {O D : Disk}
  {a φ b ψ α χ β η μ ν d e : ℝ} {s : Side}

structure Step (A : DiskChain n) (i : Fin (n + 1)) (D : Disk)
    (a φ b ψ μ ν d : ℝ) : Prop where
  entrance : MovingGate D a φ
  exit : MovingGate D b ψ
  lt : a < b
  turn : ψ - φ = μ * sin a - ν * sin b
  bound : |ψ - φ| ≤ b - a
  inWidth : halfWidth D a = A.h i.castSucc
  outWidth : halfWidth D b = A.h i.succ
  mean : (gateRail D a φ b ψ upper + gateRail D a φ b ψ lower) / 2 =
    (A.rail i upper + A.rail i lower) / 2 + d
  rails : ∀ s, (A.rail i s = 0 ∧ tip D b ψ s = tip D a φ s ∧ gateRail D a φ b ψ s = 0) ∨
    (0 < A.rail i s ∧ 0 < gateRail D a φ b ψ s)

namespace Step

private theorem of_tied (g : DiskGates A i a φ b ψ) (hz : A.rail i s = 0)
    (h : TaggedWedge.Step A i s D α χ β η μ ν d) : Step A i D α χ β η μ ν d := by
  have hw := h.tied
  refine ⟨hw.entrance.moving, hw.exit.moving, hw.lt, h.turn, hw.bound.le, h.inWidth,
    h.outWidth, h.mean, fun k => ?_⟩
  have hk : k = s ∨ k = opposite s := by cases s <;> cases k <;> simp [opposite]
  rcases hk with rfl | rfl
  · exact .inl ⟨hz, hw.rails.1, hw.rails.2.1⟩
  · have hp := (TaggedWedge.Tied.of_diskGates g hz).rails.2.2.2
    rw [gateRail, g.entrance.tips, g.exit.tips] at hp
    exact .inr ⟨hp, hw.rails.2.2.2⟩

private theorem of_strict (g : DiskGates A i a φ b ψ) (hp : ∀ s, 0 < A.rail i s)
    (hi : MovingGate (A.disk i) a χ) (ho : MovingGate (A.disk i) b η)
    (ht : η - χ = μ * sin a - ν * sin b) (hd : |η - χ| < b - a) :
    Step A i (A.disk i) a χ b η μ ν 0 := by
  refine ⟨hi, ho, g.lt, ht, hd.le, g.entrance.width_eq, g.exit.width_eq, ?_,
    fun k => .inr ⟨hp k, ?_⟩⟩
  · rw [gateRail_mean hi ho, g.mean_eq, add_zero]
  · rw [gateRail_eq hi ho]
    apply mul_pos (A.disk i).radius_pos
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    cases k <;> simp only [tipAngle] <;> linarith only [hl, hu]

variable (h : Step A i D a φ b ψ μ ν d)
include h

theorem source (hi : i = 0) (f : Pt → Pt)
    (ht : ∀ k, tip D a φ k = f (A.pos (tag i.castSucc k))) :
    a = 0 ∧ (∀ k, tip D 0 φ k = f (A.pos .source)) ∧
      f (A.pos .source) = D.center + frameVector φ (-D.radius) 0 := by
  have hw := h.inWidth
  rw [hi, Fin.castSucc_zero, DiskChain.h, A.g_zero, zero_div] at hw
  have ha : a = 0 := by
    symm
    refine h.entrance.angle.1.eq_or_lt.resolve_right (fun hp => ?_)
    exact (mul_pos D.radius_pos (sin_pos_of_pos_of_lt_pi hp (h.lt.trans_le h.exit.angle.2))).ne' hw
  simp only [ha, hi, Fin.castSucc_zero, tag_zero] at ht
  refine ⟨ha, ht, ?_⟩
  rw [← ht upper]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint, halfWidth, frameVector, x, y] <;> ring

theorem sink (hi : i = Fin.last n) (f : Pt → Pt)
    (ht : ∀ k, tip D b ψ k = f (A.pos (tag i.succ k))) :
    b = π ∧ (∀ k, tip D π ψ k = f (A.pos .sink)) ∧
      f (A.pos .sink) = D.center + frameVector ψ D.radius 0 := by
  have hw := h.outWidth
  rw [hi, Fin.succ_last, DiskChain.h, A.g_last, zero_div] at hw
  have hb : b = π := by
    refine h.exit.angle.2.lt_or_eq.resolve_left (fun hp => ?_)
    exact (mul_pos D.radius_pos (sin_pos_of_pos_of_lt_pi (h.entrance.angle.1.trans_lt h.lt) hp)).ne' hw
  simp only [hb, hi, Fin.succ_last, tag_last] at ht
  refine ⟨hb, ht, ?_⟩
  rw [← ht upper]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint, halfWidth, frameVector, x, y]

end Step

structure Motion (O : Disk) (a b e : ℝ) extends TaggedWedge.Motion O a b e where
  pivot : Pt
  slope : ℝ

namespace Motion

variable (m : Motion O a b e)

def carry (t : ℝ) : Pt → Pt := rotateAbout m.pivot (m.δ t)

@[simp] theorem carry_base (P : Pt) : m.carry e P = P := by
  rw [carry, m.base.2.2.2, rotateAbout_zero]

theorem contDiffAt_carry (P : Pt) : ContDiffAt ℝ ω (fun t => m.carry t P) e :=
  (contDiff_rotateAbout m.pivot P).contDiffAt.comp e m.rotation

theorem tendsto_rotation : Tendsto m.δ (𝓝 e) (𝓝 0) := by
  simpa only [m.base.2.2.2] using m.rotation.continuousAt.tendsto

private def fixed (O : Disk) (a b e θ : ℝ) (r : Rotation)
    (hs : ContDiffAt ℝ 2 r.angle e) (hc : 0 < r.curvature e) : Motion O a b e where
  D _ := O
  α _ := a
  β _ := b
  δ t := (t - e) * sin θ
  r := r
  base := ⟨rfl, rfl, rfl, by simp⟩
  center := contDiffAt_const
  radius := contDiffAt_const
  inAngle := contDiffAt_const
  outAngle := contDiffAt_const
  rotation := (contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const
  smooth := hs
  curvature := hc
  pivot := O.center
  slope := 0

end Motion

private theorem rail_cases (A : DiskChain n) (i : Fin (n + 1)) :
    (∃ s, A.rail i s = 0) ∨ ∀ s, 0 < A.rail i s := by
  refine or_iff_not_imp_left.mpr fun hn k => ?_
  exact lt_of_le_of_ne (A.weight_nonneg (.rail i k)) fun h => hn ⟨k, h.symm⟩

private theorem undo_reverse (h : MovingGate (reversed O) (π - a) φ) : MovingGate O a φ := by
  refine ⟨⟨(sub_le_self_iff π).mp h.angle.2, sub_nonneg.mp h.angle.1⟩, h.forward, fun ha => ?_⟩
  have ha' : π - a ∈ Ioo 0 π := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  have hg := (Gate.proper ha' (h.crossing ha')).reverse
  rw [sub_sub_cancel, show reversed (reversed O) = O by simp [reversed]] at hg
  exact hg.straddles ha

theorem right (g : DiskGates A i a φ b ψ) (hi : i ≠ 0)
    (hend : A.d (Fin.last (n + 1)) = 0) :
    let e := levelSign A i.castSucc
    ∃ m : Motion (A.disk i) a b e,
      (∀ t, m.carry t (A.pos .sink) = A.pos .sink + m.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, Step A i (m.D t) (m.α t) φ (m.β t) (ψ + m.δ t)
          t (levelSign A i.succ) (m.slope * (t - e)) ∧
        ∀ k, tip (m.D t) (m.α t) φ k = A.pos (tag i.castSucc k) ∧
          tip (m.D t) (m.β t) (ψ + m.δ t) k = m.carry t (A.pos (tag i.succ k)) := by
  intro e
  rcases rail_cases A i with ⟨s, hz⟩ | hp
  · obtain ⟨w, hv, hn⟩ := TaggedWedge.right g hend hz
    refine ⟨⟨w, A.pos (tag i.castSucc s), polarity s * A.h i.castSucc⟩, hv, ?_⟩
    filter_upwards [hn] with t ht
    exact ⟨.of_tied g hz ht.1, ht.2⟩
  have h := TwoRails.of_diskGates g hi hp
  obtain ⟨hs, _, hc, hn⟩ := h.variation (g.turn hend)
  refine ⟨Motion.fixed (A.disk i) a b e a _ hs hc, h.terminal_motion e, ?_⟩
  filter_upwards [hn] with t ht
  obtain ⟨ho, hu, hd, _, _, htip, _⟩ := ht
  simp only [Motion.fixed, Motion.carry, zero_mul]
  refine ⟨.of_strict g hp (.of_gateAt g.entrance) ho hu hd, fun k => ⟨g.entrance.tips k, ?_⟩⟩
  rw [← g.exit.tips k]
  exact htip _

theorem left (g : DiskGates A i a φ b ψ) (hi : i ≠ Fin.last n)
    (hend : A.d (Fin.last (n + 1)) = 0) :
    let e := levelSign A i.succ
    ∃ m : Motion (A.disk i) a b e,
      (∀ t, m.carry t (A.pos .source) = A.pos .source - m.r.shift e t) ∧
      ∀ᶠ t in 𝓝 e, Step A i (m.D t) (m.α t) (φ + m.δ t) (m.β t) ψ
          (levelSign A i.castSucc) t (m.slope * (t - e)) ∧
        ∀ k, tip (m.D t) (m.α t) (φ + m.δ t) k = m.carry t (A.pos (tag i.castSucc k)) ∧
          tip (m.D t) (m.β t) ψ k = A.pos (tag i.succ k) := by
  intro e
  rcases rail_cases A i with ⟨s, hz⟩ | hp
  · obtain ⟨w, hv, hn⟩ := TaggedWedge.left g hend hz
    refine ⟨⟨w, A.pos (tag i.succ s), -polarity s * A.h i.succ⟩, hv, ?_⟩
    filter_upwards [hn] with t ht
    exact ⟨.of_tied g hz ht.1, ht.2⟩
  have h := TwoRails.of_diskGates_reverse g hi hp
  obtain ⟨hs, _, hc, hn⟩ := h.variation (g.reverse_turn hend)
  refine ⟨Motion.fixed (A.disk i) a b e (π - b) _ hs hc, fun t => ?_, ?_⟩
  · have hv := h.terminal_motion e t
    change rotateAbout (-(A.disk i).center) _ (-A.pos .source) = _ at hv
    rw [TaggedWedge.reverse_rotation, neg_eq_iff_eq_neg, neg_add, neg_neg, ← sub_eq_add_neg] at hv
    exact hv
  filter_upwards [hn] with t ht
  obtain ⟨ho, hu, hd, _⟩ := ht
  rw [abs_sub_comm, sub_sub_sub_cancel_left] at hd
  simp only [Motion.fixed, Motion.carry, zero_mul]
  refine ⟨.of_strict g hp (undo_reverse ho) (.of_gateAt g.exit)
    (fraction_turn_reverse_iff.mp hu) hd, fun k => ⟨?_, g.exit.tips k⟩⟩
  rw [← g.entrance.tips k]
  simpa only [rotateDisk_center] using
    rotateDisk_tip (A.disk i).center ((t - e) * sin (π - b)) (A.disk i) a φ k

end DelaunayStretch.MarkReduction.IncidentDisk
