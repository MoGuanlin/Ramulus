module

public import DelaunayStretch.Criticality.SlideMotion
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set Side
open scoped ContDiff Real Topology

theorem Disk.arcPos_of_straddle (O : Disk) {A B : Pt} (ha : A ∈ O.circle) (hb : B ∈ O.circle)
    (hu : 0 < y A) (hl : y B < 0) :
    let φ := directionAngle (chordNormal A B)
    let θ := O.angleOfChord A B
    |φ| < π / 2 ∧ O.arcPos upper A = θ - φ - π / 2 ∧ O.arcPos lower B = θ + φ - π / 2 := by
  have hc : |y O.center| < O.radius := by
    have h₁ : y A - y O.center ≤ O.radius :=
      (Complex.re_le_norm (O.radial upper A)).trans_eq (O.norm_radial upper A ha)
    have h₂ : y O.center - y B ≤ O.radius :=
      (Complex.re_le_norm (O.radial lower B)).trans_eq (O.norm_radial lower B hb)
    exact abs_lt.mpr ⟨by linarith only [hu, h₁], by linarith only [hl, h₂]⟩
  obtain ⟨au, bu⟩ := (O.arcPos_mem_Ioo_iff upper hc ha).mpr hu
  obtain ⟨al, bl⟩ := (O.arcPos_mem_Ioo_iff lower hc hb).mpr (neg_pos.mpr hl)
  let φ := (O.arcPos lower B - O.arcPos upper A) / 2
  let θ := (O.arcPos lower B + O.arcPos upper A + π) / 2
  have hφ : |φ| < π / 2 := by
    unfold φ
    rw [abs_lt]
    constructor <;> linarith only [au, bu, al, bl, O.arcHalfAngle_add]
  have hθ : θ ∈ Ioo 0 π := by
    unfold θ
    constructor <;> linarith only [au, bu, al, bl, O.arcHalfAngle_add]
  have hA : O.arcPos upper A = θ - φ - π / 2 := by unfold θ φ; ring
  have hB : O.arcPos lower B = θ + φ - π / 2 := by unfold θ φ; ring
  have hN := O.chordNormal_arcPoint φ hθ
  have hC := O.angleOfChord_arcPoint φ hθ
  rw [← hA, ← hB, O.arcPoint_arcPos upper ha, O.arcPoint_arcPos lower hb] at hN hC
  have hφ' : φ ∈ Ioc (-π) π := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hφ
    constructor <;> linarith only [h₁, h₂]
  dsimp only
  rw [hN, directionAngle_cos_sin hφ', hC]
  exact ⟨hφ, hA, hB⟩

theorem deriv2_nonpos_of_isLocalMaxOn_Iic {f : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMaxOn f (Iic a) a) (hc : ContinuousAt f a) (hd : deriv f a = 0) :
    deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hd hc
  have he : ∀ᶠ x in 𝓝[<] a, f x = f a := by
    filter_upwards [hm.mono Iio_subset_Iic_self, hmin.filter_mono nhdsWithin_le_nhds]
      with x hu hl using le_antisymm hu hl
  have hz : ∀ᶠ x in 𝓝[<] a, deriv f x = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin] with x hx (h : x < a)
    rw [nhdsWithin_eq_nhds.mpr (Iio_mem_nhds h)] at hx
    have h' : f =ᶠ[𝓝 x] fun _ => f a := hx
    rw [h'.deriv_eq, deriv_const]
  have hneg := deriv_neg_left_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hp hd))
  obtain ⟨x, hx, hx'⟩ := (hneg.and hz).exists
  exact hx.ne hx'

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n) {s : ℝ}

theorem slide_normal_of_below (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π)
    (hb : y (C.slidePoint j s) < 0) :
    directionAngle (chordNormal (C.pos (.gate j upper)) (C.slidePoint j s)) =
      C.normalAngle j + s ∧ |C.normalAngle j + s| < π / 2 := by
  obtain ⟨hφ, ha, _⟩ := (C.disk j.succ).arcPos_of_straddle (C.gate_on j upper).2
    (C.slidePoint_mem_circle j s) (C.straddle j).1 hb
  rw [(C.arcPos_gate j (Or.inr rfl)).1, C.angleOfChord_slidePoint j hξ] at ha
  have he : directionAngle (chordNormal (C.pos (.gate j upper)) (C.slidePoint j s)) =
      C.normalAngle j + s := by linarith only [ha]
  exact ⟨he, he ▸ hφ⟩

private theorem wedge_entrance_normal (i : Fin (n + 1)) (hw : C.IsWedge i) :
    y (C.pos (tag i.castSucc lower)) < 0 ∧
    directionAngle (chordNormal (C.pos (tag i.castSucc upper)) (C.pos (tag i.castSucc lower))) =
      C.phiIn i := by
  cases i using Fin.cases with
  | zero => exact (hw.internal.1 rfl).elim
  | succ k =>
    rw [Fin.castSucc_succ, tag_gate, tag_gate, chordNormal_gate, phiIn_succ]
    exact ⟨(C.straddle k).2, rfl⟩

variable (hz : C.rail j.castSucc upper = 0)
include hz

theorem slideDisk_lower_advance (hs : s ∈ C.slideDomain j) (hb : y (C.slidePoint j s) < 0) :
    let O := C.slideDisk j hz s
    O.arcPos lower (C.slidePoint j s) - O.arcPos lower (C.pos (tag j.castSucc.castSucc lower)) =
      2 * (C.meanRailAngle j.castSucc + s) := by
  obtain ⟨hf, ha, hm⟩ := C.slideDisk_marks j hz hs
  obtain ⟨hy, hφ⟩ := C.wedge_entrance_normal j.castSucc ⟨upper, hz⟩
  have hu : 0 < y (C.pos (tag j.castSucc.castSucc upper)) :=
    (C.zero_rail_tip j.castSucc upper hz).2
  obtain ⟨_, h₁, h₂⟩ := (C.slideDisk j hz s).arcPos_of_straddle ha hf hu hy
  obtain ⟨_, h₃, h₄⟩ := (C.slideDisk j hz s).arcPos_of_straddle ha hm hu hb
  rw [hφ] at h₁ h₂
  rw [C.slideGate_tip j hz s, slideGate_upper, (C.slide_normal_of_below j hs.1 hb).1] at h₃ h₄
  rw [C.slideGate_tip j hz s, slideGate_upper] at h₁ h₂
  dsimp only
  rw [(C.upper_rail_eq_zero_iff j.castSucc).mp hz, phiOut_castSucc]
  linarith only [h₁, h₂, h₃, h₄]

theorem slideMotion_weight_left_lower (hs : s ∈ C.slideDomain j) (hb : y (C.slidePoint j s) < 0) :
    (C.slideMotion j hz).weight s (.rail j.castSucc lower) =
      Wedge.f (C.g j.castSucc.castSucc) (C.slideLength j s) (C.meanRailAngle j.castSucc + s) := by
  rw [C.slideMotion_weight_rail, slideMotion_disk_left, slideMotion_entrance, tag_gate,
    slideMotion_gate, slideGate_lower, C.slideDisk_lower_advance j hz hs hb,
    C.slideDisk_radius j hz hs, Wedge.f_eq_two_mul_radius]
  ring

def slideThrough (s : ℝ) : ℝ :=
  Wedge.f (C.g j.castSucc.castSucc) (C.slideLength j s) (C.meanRailAngle j.castSucc + s) +
    C.rail j.succ lower - 2 * (C.disk j.succ).radius * s

theorem slideMotion_throughLength_upper (s : ℝ) :
    throughLength ((C.slideMotion j hz).weight s) j upper = throughLength C.weight j upper := by
  rw [throughLength, slideMotion_weight_upper, slideMotion_weight_upper, throughLength_eq]

theorem slideMotion_throughLength_lower (hs : s ∈ C.slideDomain j) (hb : y (C.slidePoint j s) < 0) :
    throughLength ((C.slideMotion j hz).weight s) j lower = C.slideThrough j s := by
  rw [throughLength, C.slideMotion_weight_left_lower j hz hs hb,
    C.slideMotion_weight_right_lower j hz hs.1 (C.slide_normal_of_below j hs.1 hb).2,
    slideThrough, add_sub_assoc]

theorem eventuallyEq_slideMotion_throughLength_lower :
    (fun s => throughLength ((C.slideMotion j hz).weight s) j lower) =ᶠ[𝓝 0] C.slideThrough j := by
  filter_upwards [C.eventually_slideDomain j hz, C.eventually_slidePoint_below j]
    with s hs hb using C.slideMotion_throughLength_lower j hz hs hb

end DiskChain
end DelaunayStretch
