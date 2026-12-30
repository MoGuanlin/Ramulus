module

public import DelaunayStretch.UpperBound.Projections.ExteriorRotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction.MarkedDisk
open SignedCircleCosts Real Set Filter Side Ladder
open scoped ContDiff Topology

variable {n : ℕ} {A B : DiskChain n} {c : Fin (n + 1)} {a φ b ψ h ℓ : ℝ}

def inAngle (h ℓ : ℝ) : ℝ := π / 2 - arctan (ℓ / (2 * h))

def outAngle (h ℓ : ℝ) : ℝ := π - inAngle h ℓ

def radius (h ℓ : ℝ) : ℝ := h * √(1 + (ℓ / (2 * h)) ^ 2)

theorem width_pos (he : A.Eligible c) : 0 < A.h c.castSucc := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  exact (g.eligible_iff.mp he).1

def disk (he : A.Eligible c) (ℓ : ℝ) : Disk where
  center := levelMidpoint A c.castSucc + (ℓ / 2) • A.normal c.castSucc
  radius := radius (A.h c.castSucc) ℓ
  radius_pos := mul_pos (width_pos he) (sqrt_pos.mpr (by positivity))

def translation (A : DiskChain n) (c : Fin (n + 1)) (ℓ : ℝ) : Pt :=
  (ℓ - midpointDistance A c) • A.normal c.castSucc

@[simp] theorem translation_base (A : DiskChain n) (c : Fin (n + 1)) :
    translation A c (midpointDistance A c) = 0 := by simp [translation]

theorem contDiff_translation (A : DiskChain n) (c : Fin (n + 1)) :
    ContDiff ℝ ω (translation A c) :=
  (contDiff_id.sub contDiff_const).smul contDiff_const

theorem smooth (he : A.Eligible c) :
    let h := A.h c.castSucc
    ContDiff ℝ ω (fun ℓ => (disk he ℓ).center) ∧
    ContDiff ℝ ω (fun ℓ => (disk he ℓ).radius) ∧
    ContDiff ℝ ω (inAngle h) ∧ ContDiff ℝ ω (outAngle h) := by
  intro h
  have hq : ContDiff ℝ ω (fun ℓ : ℝ => ℓ / (2 * h)) := contDiff_id.div_const _
  have ha : ContDiff ℝ ω (inAngle h) := contDiff_const.sub (contDiff_arctan.comp hq)
  exact ⟨contDiff_const.add ((contDiff_id.div_const _).smul contDiff_const),
    contDiff_const.mul ((contDiff_const.add (hq.pow 2)).sqrt fun _ => by positivity),
    ha, contDiff_const.sub ha⟩

theorem angles (hh : 0 < h) (hℓ : 0 < ℓ) :
    inAngle h ℓ ∈ Ioo 0 π ∧ outAngle h ℓ ∈ Ioo 0 π ∧ inAngle h ℓ < outAngle h ℓ := by
  have ha : 0 < inAngle h ℓ := sub_pos.mpr (arctan_lt_pi_div_two _)
  have hb : inAngle h ℓ < π / 2 := sub_lt_self _ (arctan_pos.mpr (by positivity))
  have hp := hb.trans (half_lt_self pi_pos)
  exact ⟨⟨ha, hp⟩, ⟨sub_pos.mpr hp, sub_lt_self _ ha⟩, by unfold outAngle; linarith only [hb]⟩

theorem opening (h ℓ : ℝ) :
    outAngle h ℓ - inAngle h ℓ = 2 * arctan (ℓ / (2 * h)) := by
  unfold outAngle inAngle
  ring

theorem radial (he : A.Eligible c) (ℓ : ℝ) :
    let D := disk he ℓ
    let h := A.h c.castSucc
    D.radius * cos (inAngle h ℓ) = ℓ / 2 ∧ D.radius * cos (outAngle h ℓ) = -(ℓ / 2) ∧
    halfWidth D (inAngle h ℓ) = h ∧ halfWidth D (outAngle h ℓ) = h := by
  intro D h
  have hh : 0 < h := width_pos he
  have hs : 0 < √(1 + (ℓ / (2 * h)) ^ 2) := by positivity
  have hc : D.radius * cos (inAngle h ℓ) = ℓ / 2 := by
    change radius h ℓ * _ = _
    rw [radius, inAngle, cos_pi_div_two_sub, sin_arctan, mul_assoc, mul_div_cancel₀ _ hs.ne']
    field_simp
  have hw : halfWidth D (inAngle h ℓ) = h := by
    change radius h ℓ * sin _ = _
    rw [radius, inAngle, sin_pi_div_two_sub, cos_arctan, mul_assoc, mul_div_cancel₀ _ hs.ne',
      mul_one]
  exact ⟨hc, by rw [outAngle, cos_pi_sub, mul_neg, hc], hw,
    by rw [outAngle, halfWidth, sin_pi_sub]; exact hw⟩

section

variable (g : DiskGates A c a φ b ψ) (he : A.Eligible c)
include g he

theorem base :
    let h := A.h c.castSucc
    let ℓ := midpointDistance A c
    disk he ℓ = A.disk c ∧ inAngle h ℓ = a ∧ outAngle h ℓ = b ∧ ψ = φ := by
  intro h ℓ
  obtain ⟨hp, hw, hd⟩ := g.eligible_iff.mp he
  have hc : (disk he ℓ).center = (A.disk c).center := by
    rw [disk, g.entrance.normal_eq_of_width_pos hp, g.entrance.midpoint_eq_sub,
      show ℓ = _ from g.eligible_midpointDistance he, mul_div_cancel_left₀ _ two_ne_zero,
      sub_add_cancel]
  have ha : inAngle h ℓ = a := by
    have ho := g.eligible_opening he
    rw [g.width_eq_iff.mp hw] at ho
    unfold inAngle h ℓ
    linarith only [ho]
  refine ⟨?_, ha, by rw [outAngle, ha, g.width_eq_iff.mp hw], hd⟩
  exact (Disk.mk.injEq _ _ (disk he ℓ).radius_pos _ _ (A.disk c).radius_pos).mpr
    ⟨hc, (g.eligible_radius he).symm⟩

theorem chords (ℓ u : ℝ) :
    let h := A.h c.castSucc
    let D := disk he ℓ
    chordPoint D (inAngle h ℓ) φ u = chordPoint (A.disk c) a φ u ∧
    chordPoint D (outAngle h ℓ) φ u =
      chordPoint D (inAngle h ℓ) φ u + ℓ • A.normal c.castSucc := by
  dsimp only
  obtain ⟨hi, ho, wi, wo⟩ := radial he ℓ
  have hn := g.entrance.normal_eq_of_width_pos (width_pos he)
  have hc : (disk he ℓ).center = (A.disk c).center - ((A.disk c).radius * cos a) •
      (!₂[cos φ, sin φ] : Pt) + (ℓ / 2) • (!₂[cos φ, sin φ] : Pt) := by
    rw [disk, hn, g.entrance.midpoint_eq_sub]
  constructor <;> apply PiLp.ext <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp only [chordPoint, hi, ho, wi, wo, g.entrance.width_eq, hn, hc] <;>
    simp [x, y] <;> ring

theorem tags (ℓ : ℝ) (s : Side) :
    let h := A.h c.castSucc
    let D := disk he ℓ
    tip D (inAngle h ℓ) φ s = A.pos (tag c.castSucc s) ∧
    tip D (outAngle h ℓ) φ s = A.pos (tag c.succ s) + translation A c ℓ := by
  intro h D
  have ht : tip D (inAngle h ℓ) φ s = A.pos (tag c.castSucc s) :=
    (chords g he ℓ _).1.trans (g.entrance.tips s)
  refine ⟨ht, (chords g he ℓ _).2.trans ?_⟩
  change tip D (inAngle h ℓ) φ s + ℓ • A.normal c.castSucc = _
  rw [ht, translation, sub_smul,
    g.entrance.normal_eq_of_width_pos (width_pos he), ← g.eligible_tip_displacement he s]
  abel

theorem contDiff_tips (s : Side) :
    let h := A.h c.castSucc
    ContDiff ℝ ω (fun ℓ => tip (disk he ℓ) (inAngle h ℓ) φ s) ∧
    ContDiff ℝ ω (fun ℓ => tip (disk he ℓ) (outAngle h ℓ) φ s) := by
  dsimp only
  simp_rw [fun ℓ => (tags g he ℓ s).1, fun ℓ => (tags g he ℓ s).2]
  exact ⟨contDiff_const, contDiff_const.add (contDiff_translation A c)⟩

theorem gates_near :
    ∀ᶠ ℓ in 𝓝 (midpointDistance A c), let h := A.h c.castSucc
      0 < ℓ ∧ MovingGate (disk he ℓ) (inAngle h ℓ) φ ∧
        MovingGate (disk he ℓ) (outAngle h ℓ) φ := by
  let h := A.h c.castSucc
  let L := midpointDistance A c
  have hp := width_pos he
  have hL : 0 < L := midpointDistance_pos_of_width_eq he.2.2.1
  have hi := g.entrance.gate.straddles (g.entrance.width_pos_iff.mp hp)
  have ho : Straddles (disk he L) (outAngle h L) φ := by
    obtain ⟨hd, _, hb, hψ⟩ := base g he
    rw [hd, hb, ← hψ]
    exact g.exit.gate.straddles (g.exit.width_pos_iff.mp (hp.trans_eq he.2.2.1))
  have hy (s : Side) : Continuous (fun ℓ => y (tip (disk he ℓ) (outAngle h ℓ) φ s)) :=
    (PiLp.continuous_apply _ _ _).comp (contDiff_tips g he s).2.continuous
  filter_upwards [lt_mem_nhds hL,
    continuousAt_const.eventually_lt (hy upper).continuousAt ho.1,
    (hy lower).continuousAt.eventually_lt continuousAt_const ho.2] with ℓ hℓ hu hl
  obtain ⟨ha, hb, _⟩ := angles hp hℓ
  refine ⟨hℓ, ⟨Ioo_subset_Icc_self ha, g.entrance.forward, fun _ => ?_⟩,
    ⟨Ioo_subset_Icc_self hb, g.entrance.forward, fun _ => ⟨hu, hl⟩⟩⟩
  rw [Straddles, (tags g he ℓ upper).1, (tags g he ℓ lower).1, ← g.entrance.tips,
    ← g.entrance.tips]
  exact hi

end

theorem turn (A : DiskChain n) (c : Fin (n + 1)) (t ℓ χ : ℝ) :
    let h := A.h c.castSucc
    χ - χ = fractions A c t c.castSucc * sin (inAngle h ℓ) -
      fractions A c t c.succ * sin (outAngle h ℓ) := by
  simp [fractions, outAngle, sin_pi_sub]

theorem rails (he : A.Eligible c) (hℓ : 0 < ℓ)
    (hi : MovingGate (disk he ℓ) (inAngle (A.h c.castSucc) ℓ) φ)
    (ho : MovingGate (disk he ℓ) (outAngle (A.h c.castSucc) ℓ) φ) (s : Side) :
    let h := A.h c.castSucc
    let D := disk he ℓ
    D.arcPos s (tip D (inAngle h ℓ) φ s) < D.arcPos s (tip D (outAngle h ℓ) φ s) ∧
    gateRail D (inAngle h ℓ) φ (outAngle h ℓ) φ s = parallelRail h ℓ := by
  dsimp only
  have ha := (angles (width_pos he) hℓ).2.2
  have hd : tipAngle (outAngle (A.h c.castSucc) ℓ) φ s -
      tipAngle (inAngle (A.h c.castSucc) ℓ) φ s =
      outAngle (A.h c.castSucc) ℓ - inAngle (A.h c.castSucc) ℓ := by
    cases s <;> simp [tipAngle]
  rw [hi.arcPos_tip, ho.arcPos_tip, ← sub_pos, gateRail_eq hi ho, hd]
  refine ⟨sub_pos.mpr ha, ?_⟩
  change radius (A.h c.castSucc) ℓ * _ = _
  rw [opening, radius, parallelRail]
  ring

theorem variation (g : DiskGates A c a φ b ψ) (he : A.Eligible c) :
    ∀ᶠ p in 𝓝 (levelSign A c.castSucc, midpointDistance A c),
      let h := A.h c.castSucc
      let D := disk he p.2
      let α := inAngle h p.2
      let β := outAngle h p.2
      0 < p.2 ∧ MovingGate D α φ ∧ MovingGate D β φ ∧
      halfWidth D α = h ∧ halfWidth D β = h ∧
      φ - φ = fractions A c p.1 c.castSucc * sin α - fractions A c p.1 c.succ * sin β ∧
      |φ - φ| < β - α ∧
      ∀ s, tip D α φ s = A.pos (tag c.castSucc s) ∧
        tip D β φ s = A.pos (tag c.succ s) + translation A c p.2 ∧
        gateRail D α φ β φ s = parallelRail h p.2 := by
  have hs := continuous_snd.tendsto (levelSign A c.castSucc, midpointDistance A c)
  filter_upwards [hs.eventually (gates_near g he)] with p hp
  obtain ⟨hℓ, hi, ho⟩ := hp
  obtain ⟨_, _, wi, wo⟩ := radial he p.2
  refine ⟨hℓ, hi, ho, wi, wo, turn A c p.1 p.2 φ, ?_, fun s => ?_⟩
  · rw [sub_self, abs_zero]
    exact sub_pos.mpr (angles (width_pos he) hℓ).2.2
  · exact ⟨(tags g he p.2 s).1, (tags g he p.2 s).2, (rails he hℓ hi ho s).2⟩

theorem recover (he : A.Eligible c) {χ : ℝ}
    (g : DiskGates B c (inAngle (A.h c.castSucc) ℓ) χ (outAngle (A.h c.castSucc) ℓ) χ)
    (hr : (B.disk c).radius = (disk he ℓ).radius) :
    B.Eligible c ∧ B.h c.castSucc = A.h c.castSucc ∧ midpointDistance B c = ℓ ∧
      ∀ s, B.rail c s = parallelRail (A.h c.castSucc) ℓ := by
  obtain ⟨hc, _, hi, ho⟩ := radial he ℓ
  have wi : B.h c.castSucc = A.h c.castSucc := by
    rw [← g.entrance.width_eq, halfWidth, hr]
    exact hi
  have wo : B.h c.succ = A.h c.castSucc := by
    rw [← g.exit.width_eq, halfWidth, hr]
    exact ho
  have hb := g.eligible_iff.mpr ⟨(width_pos he).trans_eq wi.symm, wi.trans wo.symm, rfl⟩
  have hl : midpointDistance B c = ℓ := by
    rw [g.eligible_midpointDistance hb, hr, hc, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨hb, wi, hl, fun s => by rw [g.eligible_rail hb, wi, hl]⟩

theorem terminal_vector (he : A.Eligible c) (l r : Rotation) (t ℓ : ℝ) :
    let e := levelSign A c.castSucc
    A.pos .sink + r.shift e t + translation A c ℓ - (A.pos .source - l.shift e t) =
      exteriorVector l r (outsideVector A c) e t + ℓ • A.normal c.castSucc := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  dsimp only [translation, exteriorVector, outsideVector]
  rw [sub_smul, g.entrance.normal_eq_of_width_pos (width_pos he), ← g.eligible_displacement he]
  abel

end DelaunayStretch.MarkReduction.MarkedDisk
