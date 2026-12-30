module

public import DelaunayStretch.UpperBound.Projections.FixedChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts Real Set Side Filter
open scoped ContDiff Topology

def rotateAbout (P : Pt) (δ : ℝ) (Q : Pt) : Pt :=
  P + frameVector δ (x (Q - P)) (y (Q - P))

@[simp] theorem rotateAbout_zero (P Q : Pt) : rotateAbout P 0 Q = Q := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [rotateAbout, frameVector, x, y]

theorem rotateAbout_frameVector (P : Pt) (δ φ u v : ℝ) :
    rotateAbout P δ (P + frameVector φ u v) = P + frameVector (φ + δ) u v := by
  rw [rotateAbout, add_sub_cancel_left]
  congr 1
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [frameVector, x, y, sin_add, cos_add] <;> ring

theorem isometry_rotateAbout (P : Pt) (δ : ℝ) : Isometry (rotateAbout P δ) := by
  apply Isometry.of_dist_eq
  intro Q S
  have he : rotateAbout P δ Q - rotateAbout P δ S =
      frameVector δ (x Q - x S) (y Q - y S) := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    constructor <;> simp [rotateAbout, frameVector, x, y] <;> ring
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, he, norm_frameVector_sq, dist_sq_coordinates]

theorem Rotation.shift_eq_rotateAbout (P : Pt) (v e t : ℝ) (reflected : Bool) (f : ℝ → ℝ) :
    let Q : Pt := !₂[v, 0]
    let d := rotateAbout P (f t - f e) Q - Q
    (Rotation.mk (v - x P) (y P) reflected f).shift e t =
      !₂[x d, (if reflected then -1 else 1 : ℝ) * y d] := by
  intro Q d
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [shift, d, Q, rotateAbout, frameVector, projectedRotation, x, y] <;> ring_nf

namespace FixedChord

variable {h q w a : ℝ}

def offset (h q w : ℝ) : ℝ := (q - h * cos w) / sin w

def redraw (M : Pt) (φ q : ℝ) (hh : 0 < h) (w : ℝ) : Disk where
  center := M + offset h q w • (!₂[cos φ, sin φ] : Pt)
  radius := √(offset h q w ^ 2 + h ^ 2)
  radius_pos := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hh))

def entrance (h q w : ℝ) : ℝ := arccos (offset h q w / radius h q w)

theorem radius_sq (hh : 0 < h) (hw : w ∈ Ioo 0 π) (q : ℝ) :
    radius h q w ^ 2 = offset h q w ^ 2 + h ^ 2 := by
  have hs := sin_pos_of_mem_Ioo hw
  rw [radius, radicand, WedgeCurvature.radicand_eq, div_pow, mul_pow,
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), offset]
  field_simp

theorem redraw_radius (M : Pt) (φ q : ℝ) (hh : 0 < h) (hw : w ∈ Ioo 0 π) :
    (redraw M φ q hh w).radius = radius h q w := by
  change √(offset h q w ^ 2 + h ^ 2) = _
  rw [← radius_sq hh hw, sqrt_sq (radius_pos hh hw q).le]

private theorem ratio_mem (hh : 0 < h) (hw : w ∈ Ioo 0 π) (q : ℝ) :
    |offset h q w / radius h q w| < 1 := by
  have hr := radius_pos hh hw q
  rw [abs_div, abs_of_pos hr, div_lt_one hr]
  exact abs_lt_of_sq_lt_sq (by rw [radius_sq hh hw]; exact lt_add_of_pos_right _ (sq_pos_of_pos hh))
    hr.le

theorem contDiffAt_offset (h q : ℝ) (hw : w ∈ Ioo 0 π) :
    ContDiffAt ℝ ω (offset h q) w :=
  (contDiffAt_const.sub (contDiffAt_const.mul contDiff_cos.contDiffAt)).div
    contDiff_sin.contDiffAt (sin_pos_of_mem_Ioo hw).ne'

theorem contDiffAt_entrance (hh : 0 < h) (hw : w ∈ Ioo 0 π) (q : ℝ) :
    ContDiffAt ℝ ω (entrance h q) w := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (ratio_mem hh hw q)
  exact (contDiffAt_arccos hl.ne' hu.ne).comp w
    ((contDiffAt_offset h q hw).div (contDiffAt_radius h q hw) (radius_pos hh hw q).ne')

theorem entrance_spec (hh : 0 < h) (hq : 0 < q) (hw : w ∈ Ioo 0 π) :
    let θ := entrance h q w
    let R := radius h q w
    θ ∈ Ioo 0 π ∧ θ + w ∈ Ioo 0 π ∧ R * cos θ = offset h q w ∧
      R * sin θ = h ∧ R * sin (θ + w) = q := by
  intro θ R
  have hr : 0 < R := radius_pos hh hw q
  obtain ⟨hl, hu⟩ := abs_lt.mp (ratio_mem hh hw q)
  have ha : θ ∈ Ioo 0 π := ⟨arccos_pos.mpr hu, arccos_lt_pi.mpr hl⟩
  have hc : R * cos θ = offset h q w := by
    rw [show θ = arccos (offset h q w / R) from rfl, cos_arccos hl.le hu.le,
      mul_div_cancel₀ _ hr.ne']
  have hs : R * sin θ = h := by
    apply (sq_eq_sq₀ (mul_pos hr (sin_pos_of_mem_Ioo ha)).le hh.le).mp
    rw [mul_pow, sin_sq, mul_sub, ← mul_pow, hc, mul_one, radius_sq hh hw, add_sub_cancel_left]
  have hb : R * sin (θ + w) = q := by
    rw [sin_add, mul_add, ← mul_assoc, ← mul_assoc, hs, hc, offset,
      div_mul_cancel₀ _ (sin_pos_of_mem_Ioo hw).ne', add_sub_cancel]
  refine ⟨ha, ⟨add_pos ha.1 hw.1, ?_⟩, hc, hs, hb⟩
  by_contra! hn
  have hn' := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hn)
    (by linarith only [ha.2, hw.2])
  rw [sin_pi_sub] at hn'
  exact hq.not_ge (hb ▸ mul_nonpos_of_nonneg_of_nonpos hr.le hn' : q ≤ 0)

theorem redraw_base (O : Disk) (φ : ℝ) (ha : 0 < a) (hw : 0 < w) (hb : a + w < π)
    (hh : 0 < halfWidth O a) :
    let h := halfWidth O a
    let q := halfWidth O (a + w)
    redraw (chordPoint O a φ 0) φ q hh w = O ∧ entrance h q w = a := by
  intro h q
  have hp : w ∈ Ioo 0 π := ⟨hw, (lt_add_of_pos_left _ ha).trans hb⟩
  have haπ := (lt_add_of_pos_right _ hw).trans hb
  have hr : radius h q w = O.radius := by
    apply radius_of_widths (α := π - a) O.radius_pos ⟨hw, by linarith only [hb]⟩
      (sub_lt_self _ ha)
    · rw [sin_pi_sub]; rfl
    · rw [sub_sub, sin_pi_sub]; rfl
  have hd : offset h q w = O.radius * cos a := by
    rw [offset, div_eq_iff (sin_pos_of_mem_Ioo hp).ne']
    unfold h q halfWidth
    rw [sin_add]
    ring
  constructor
  · have hc : chordPoint O a φ 0 + offset h q w • (!₂[cos φ, sin φ] : Pt) = O.center := by
      rw [hd]
      apply PiLp.ext
      rw [Fin.forall_fin_two]
      constructor <;> simp [chordPoint, x, y]
    have hr' := (redraw_radius (chordPoint O a φ 0) φ q hh hp).trans hr
    cases O
    rw [redraw, Disk.mk.injEq]
    exact ⟨hc, hr'⟩
  · rw [entrance, hr, hd, mul_div_cancel_left₀ _ O.radius_pos.ne', arccos_cos ha.le haπ.le]

theorem common_tip (O : Disk) (a φ w : ℝ) :
    tip O (a + w) (φ + w) upper = tip O a φ upper := by
  rw [tip_eq_arcPoint, tip_eq_arcPoint]
  simp only [tipAngle, add_sub_add_right_eq_sub]

private theorem exit_from_tip (O : Disk) (a φ w t : ℝ) :
    chordPoint O (a + w) (φ + w) t =
      tip O a φ upper + frameVector (φ + w) 0 (halfWidth O (a + w) * (t - 1)) := by
  rw [← common_tip O a φ w]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint, frameVector] <;> ring

theorem redraw_chords {z : ℝ} (O : Disk) (a φ w : ℝ) (hh : 0 < halfWidth O a)
    (hq : 0 < halfWidth O (a + w)) (hz : z ∈ Ioo 0 π) :
    let q := halfWidth O (a + w)
    let D := redraw (chordPoint O a φ 0) φ q hh z
    let θ := entrance (halfWidth O a) q z
    halfWidth D θ = halfWidth O a ∧ halfWidth D (θ + z) = q ∧
      (∀ t, chordPoint D θ φ t = chordPoint O a φ t) ∧
      ∀ t, chordPoint D (θ + z) (φ + z) t =
        rotateAbout (tip O a φ upper) (z - w) (chordPoint O (a + w) (φ + w) t) := by
  intro q D θ
  obtain ⟨_, _, hc, hi, ho⟩ := entrance_spec hh hq hz
  rw [← redraw_radius (chordPoint O a φ 0) φ q hh hz] at hc hi ho
  change D.radius * cos θ = offset (halfWidth O a) q z at hc
  change halfWidth D θ = halfWidth O a at hi
  change halfWidth D (θ + z) = q at ho
  have fixed (t : ℝ) : chordPoint D θ φ t = chordPoint O a φ t := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    constructor <;> simp only [chordPoint, hi, hc] <;>
      simp [D, redraw, chordPoint, x, y]
  refine ⟨hi, ho, fixed, fun t => ?_⟩
  have ht : tip D θ φ upper = tip O a φ upper := fixed 1
  rw [exit_from_tip D, exit_from_tip O, ht, ho, rotateAbout_frameVector,
    add_assoc, add_sub_cancel]

end FixedChord

open FixedChord

structure UpperWedge (O : Disk) (a φ w : ℝ) : Prop where
  positive : 0 < w
  inAngle : a ∈ Ioo 0 π
  outAngle : a + w ∈ Ioo 0 π
  inForward : |φ| < π / 2
  outForward : |φ + w| < π / 2
  inCrossing : Straddles O a φ
  outCrossing : Straddles O (a + w) (φ + w)

namespace UpperWedge

variable {O : Disk} {a φ w : ℝ}

variable (g : UpperWedge O a φ w)
include g

theorem crossing_bounds {γ : ℝ} (hγ : |γ| < π / 2) (hy : y O.center = O.radius * sin γ) :
    |γ - φ| < a ∧ |γ + φ| < π - a := by
  have bound (u v : ℝ) (hu : |u| < π / 2) (hv : |v| < π / 2) (hs : sin u < sin (a + v)) :
      |a + v - π / 2| < π / 2 - u := by
    obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu
    obtain ⟨hv₁, hv₂⟩ := abs_lt.mp hv
    have he : π / 2 - u ∈ Icc (0 : ℝ) π := by constructor <;> linarith only [hu₁, hu₂]
    have ht : |a + v - π / 2| ∈ Icc (0 : ℝ) π := by
      refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
      constructor <;> linarith only [g.inAngle.1, g.inAngle.2, hv₁, hv₂]
    rwa [← strictAntiOn_cos.lt_iff_gt he ht, cos_abs, cos_pi_div_two_sub, cos_sub_pi_div_two]
  obtain ⟨ht, hb⟩ := g.inCrossing
  simp only [tip, y_chordPoint, hy, halfWidth] at ht hb
  obtain ⟨ht₁, ht₂⟩ := abs_lt.mp (bound (-γ) (-φ) (by rwa [abs_neg])
    (by rw [abs_neg]; exact g.inForward) (by
      rw [sin_neg, ← sub_eq_add_neg, sin_sub]
      apply lt_of_mul_lt_mul_left _ O.radius_pos.le
      linarith only [ht]))
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp (bound γ φ hγ g.inForward (by
    rw [sin_add]
    apply lt_of_mul_lt_mul_left _ O.radius_pos.le
    linarith only [hb]))
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith only [ht₁, ht₂, hb₁, hb₂]

theorem redraw_near :
    let h := halfWidth O a
    let q := halfWidth O (a + w)
    let hh : 0 < h := mul_pos O.radius_pos (sin_pos_of_mem_Ioo g.inAngle)
    ∀ᶠ z in 𝓝 w, UpperWedge (redraw (chordPoint O a φ 0) φ q hh z) (entrance h q z) φ z := by
  intro h q hh
  let P := tip O a φ upper
  let Q := tip O (a + w) (φ + w) lower
  have hf : ∀ᶠ z in 𝓝 w, |φ + z| < π / 2 :=
    (continuous_const.add continuous_id).abs.continuousAt.eventually_lt continuousAt_const g.outForward
  have hc : Continuous (fun z => y (rotateAbout P (z - w) Q)) := by
    change Continuous (fun z => y P + (x (Q - P) * sin (z - w) + y (Q - P) * cos (z - w)))
    fun_prop
  have hl : ∀ᶠ z in 𝓝 w, y (rotateAbout P (z - w) Q) < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa only [sub_self, rotateAbout_zero]
      using (show y Q < 0 from g.outCrossing.2))
  have hw : w ∈ Ioo 0 π := ⟨g.positive, (lt_add_of_pos_left _ g.inAngle.1).trans g.outAngle.2⟩
  filter_upwards [hf, hl, isOpen_Ioo.mem_nhds hw] with z hφ hz' hz
  have hq : 0 < q := mul_pos O.radius_pos (sin_pos_of_mem_Ioo g.outAngle)
  obtain ⟨ha, hb, _⟩ := entrance_spec hh hq hz
  obtain ⟨_, _, hi, ho⟩ := redraw_chords O a φ w hh hq hz
  refine ⟨hz.1, ha, hb, g.inForward, hφ, ?_, ?_⟩
  · rw [Straddles, tip, tip, hi, hi]
    exact g.inCrossing
  · constructor
    · rw [common_tip, tip, hi]
      exact g.inCrossing.1
    · rw [tip, ho]
      exact hz'

theorem exists_redraw {γ v e ν : ℝ} (reflected : Bool) (hγ : |γ| < π / 2)
    (hy : y O.center = O.radius * sin γ) (hv : x O.center + O.radius * cos γ ≤ v)
    (hturn : w = (if reflected then -1 else 1 : ℝ) * e * sin a - ν * sin (a + w)) :
    let P := tip O a φ upper
    let σ := (if reflected then -1 else 1 : ℝ)
    ∃ (f θ : ℝ → ℝ) (D : ℝ → Disk), f e = w ∧ θ e = a ∧ D e = O ∧
      ContDiffAt ℝ ω f e ∧ ContDiffAt ℝ ω θ e ∧
      ContDiffAt ℝ ω (fun t => (D t).center) e ∧ ContDiffAt ℝ ω (fun t => (D t).radius) e ∧
      0 < (Rotation.mk (v - x P) (y P) reflected f).curvature e ∧
      ∀ᶠ t in 𝓝 e, UpperWedge (D t) (θ t) φ (f t) ∧
        halfWidth (D t) (θ t) = halfWidth O a ∧
        halfWidth (D t) (θ t + f t) = halfWidth O (a + w) ∧
        (∀ u, chordPoint (D t) (θ t) φ u = chordPoint O a φ u) ∧
        (∀ u, chordPoint (D t) (θ t + f t) (φ + f t) u =
          rotateAbout P (f t - w) (chordPoint O (a + w) (φ + w) u)) ∧
        φ + f t - φ = σ * t * sin (θ t) - ν * sin (θ t + f t) ∧
        (D t).radius * f t = O.radius * w + σ * halfWidth O a * (t - e) := by
  intro P σ
  let h := halfWidth O a
  let q := halfWidth O (a + w)
  let M := chordPoint O a φ 0
  have hh : 0 < h := mul_pos O.radius_pos (sin_pos_of_mem_Ioo g.inAngle)
  have hq : 0 < q := mul_pos O.radius_pos (sin_pos_of_mem_Ioo g.outAngle)
  have hw : w ∈ Ioo 0 (π - a) := ⟨g.positive, by linarith only [g.outAngle.2]⟩
  have h₁ : h = O.radius * sin (π - a) := by rw [sin_pi_sub]; rfl
  have h₂ : q = O.radius * sin (π - a - w) := by rw [sub_sub, sin_pi_sub]; rfl
  have ht : w = σ * e * sin (π - a) - ν * sin (π - a - w) := by
    rw [sub_sub, sin_pi_sub, sin_pi_sub]; exact hturn
  have hx : O.radius * (cos γ - cos (φ + (π - a))) ≤ v - x P := by
    rw [cos_add, cos_pi_sub, sin_pi_sub]
    simp only [P, tip, x_chordPoint, halfWidth]
    linarith only [hv]
  have hp : y P = O.radius * (sin γ + sin (φ + (π - a))) := by
    rw [sin_add, cos_pi_sub, sin_pi_sub]
    simp only [P, tip, y_chordPoint, halfWidth, hy]
    ring
  obtain ⟨hl, hu⟩ := g.crossing_bounds hγ hy
  obtain ⟨f, hf, hd, hnear, _, _, _, hcurv⟩ := Rotation.exists_wedge reflected O.radius_pos hw h₁ h₂
    ht (by rwa [sub_sub_cancel]) hu hx hp g.inCrossing.1
  have hfe : f e ∈ Ioo 0 π := hnear.self_of_nhds.1
  obtain ⟨hD, hθ⟩ := redraw_base O φ g.inAngle.1 g.positive g.outAngle.2 hh
  refine ⟨f, entrance h q ∘ f, redraw M φ q hh ∘ f, hf, by rw [Function.comp_apply, hf]; exact hθ,
    by rw [Function.comp_apply, hf]; exact hD, hd, (contDiffAt_entrance hh hfe q).comp e hd,
    contDiffAt_const.add (((contDiffAt_offset h q hfe).comp e hd).smul contDiffAt_const),
    ?_, hcurv, ?_⟩
  · refine ((contDiffAt_radius h q hfe).comp e hd).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ht'
    exact redraw_radius M φ q hh ht'.1
  · have hg := hd.continuousAt.tendsto
    rw [hf] at hg
    filter_upwards [hnear, hg.eventually g.redraw_near] with t ht' hg'
    obtain ⟨hz, hr, hm⟩ := ht'
    obtain ⟨hi, ho, hfixed, hrot⟩ := redraw_chords O a φ w hh hq hz
    refine ⟨hg', hi, ho, hfixed, hrot, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      apply mul_left_cancel₀ (radius_pos hh hz q).ne'
      obtain ⟨_, _, _, hs, hs'⟩ := entrance_spec hh hq hz
      rw [rail_eq] at hr
      dsimp only [Function.comp_apply]
      linear_combination hr / 2 - σ * t * hs + ν * hs'
    · rw [Function.comp_apply, redraw_radius M φ q hh hz]
      exact hm

end UpperWedge
end DelaunayStretch.MarkReduction
