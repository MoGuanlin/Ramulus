module

public import DelaunayStretch.Criticality.TwoWedgeRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Set Side
open scoped ContDiff InnerProductSpace Real Topology

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem gateOffset_center_eq_mul_cot {i : Fin (n + 1)} (hi : i = j.castSucc ∨ i = j.succ) :
    C.gateOffset j (C.disk i).center = C.h j.castSucc.succ * Real.cot (C.chordAngle j i) := by
  have hs := Real.sin_pos_of_mem_Ioo (C.chordAngle_spec j hi).1
  rw [← C.radius_mul_sin_chordAngle j hi, Real.cot_eq_cos_div_sin, mul_assoc,
    mul_div_cancel₀ _ hs.ne', (C.chordAngle_spec j hi).2]

theorem gateOffset_center_sub :
    C.gateOffset j (C.disk j.succ).center - C.gateOffset j (C.disk j.castSucc).center =
      dist (C.disk j.succ).center (C.disk j.castSucc).center := by
  rw [C.gateOffset_sub, C.center_sub_eq_dist_smul_normal, real_inner_smul_right,
    real_inner_self_eq_norm_sq, C.norm_normal, one_pow, mul_one]

theorem pencil_order :
    C.gateOffset j (C.disk j.castSucc).center < C.gateOffset j (C.disk j.succ).center :=
  sub_pos.mp ((C.gateOffset_center_sub j).symm ▸ C.center_dist_pos j)

theorem cot_chordAngle_lt :
    Real.cot (C.chordAngle j j.castSucc) < Real.cot (C.chordAngle j j.succ) := by
  have hh : 0 < C.h j.castSucc.succ := half_pos (C.g_pos j)
  rw [← mul_lt_mul_iff_right₀ hh, ← C.gateOffset_center_eq_mul_cot j (Or.inl rfl),
    ← C.gateOffset_center_eq_mul_cot j (Or.inr rfl)]
  exact C.pencil_order j

theorem sin_chordAngle_sub_pos :
    0 < Real.sin (C.chordAngle j j.castSucc - C.chordAngle j j.succ) := by
  have h := C.cot_chordAngle_lt j
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_lt_div_iff₀ (Real.sin_pos_of_mem_Ioo (C.chordAngle_spec j (Or.inl rfl)).1)
      (Real.sin_pos_of_mem_Ioo (C.chordAngle_spec j (Or.inr rfl)).1)] at h
  rw [Real.sin_sub, sub_pos, mul_comm (Real.sin _)]
  exact h

theorem chordAngle_sub_mem :
    C.chordAngle j j.castSucc - C.chordAngle j j.succ ∈ Ioo 0 π := by
  obtain ⟨hβ, hβ'⟩ := (C.chordAngle_spec j (Or.inl rfl)).1
  obtain ⟨hξ, hξ'⟩ := (C.chordAngle_spec j (Or.inr rfl)).1
  refine ⟨?_, (sub_lt_self _ hξ).trans hβ'⟩
  by_contra! h
  exact (C.sin_chordAngle_sub_pos j).not_ge
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith only [hβ, hξ']))

end DiskChain

def chordNormal (A B : Pt) : Pt := (dist A B)⁻¹ • quarterTurn (B - A)

def Disk.angleOfChord (O : Disk) (A B : Pt) : ℝ :=
  Real.arccos (⟪chordNormal A B, O.center - A⟫_ℝ / O.radius)

theorem DiskChain.chordNormal_gate {n : ℕ} (C : DiskChain n) (j : Fin n) :
    chordNormal (C.pos (.gate j upper)) (C.pos (.gate j lower)) = C.normal j.castSucc.succ := by
  simp [chordNormal, normal, g, quarterTurn, x, y]

theorem directionAngle_cos_sin {φ : ℝ} (hφ : φ ∈ Ioc (-π) π) :
    directionAngle !₂[Real.cos φ, Real.sin φ] = φ := by
  have he : Complex.orthonormalBasisOneI.repr.symm !₂[Real.cos φ, Real.sin φ] =
      Complex.cos φ + Complex.sin φ * Complex.I := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [directionAngle, he, Complex.arg_cos_add_sin_mul_I hφ]

namespace Disk

variable (O : Disk) {θ : ℝ} (φ : ℝ)

theorem arcPoint_chord (θ : ℝ) :
    O.arcPoint lower (θ + φ - π / 2) - O.arcPoint upper (θ - φ - π / 2) =
      (2 * O.radius * Real.sin θ) • upper.chordDir φ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [arcPoint, chordDir, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] <;> ring

theorem chordNormal_arcPoint (hθ : θ ∈ Ioo 0 π) :
    chordNormal (O.arcPoint upper (θ - φ - π / 2)) (O.arcPoint lower (θ + φ - π / 2)) =
      !₂[Real.cos φ, Real.sin φ] := by
  have hb := mul_pos (mul_pos zero_lt_two O.radius_pos) (Real.sin_pos_of_mem_Ioo hθ)
  rw [chordNormal, dist_eq_norm', O.arcPoint_chord, norm_smul,
    Real.norm_of_nonneg hb.le, norm_chordDir, mul_one]
  generalize 2 * O.radius * Real.sin θ = b at hb ⊢
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [quarterTurn, chordDir, x, y, inv_mul_cancel_left₀ hb.ne']

theorem angleOfChord_arcPoint (hθ : θ ∈ Ioo 0 π) :
    O.angleOfChord (O.arcPoint upper (θ - φ - π / 2)) (O.arcPoint lower (θ + φ - π / 2)) =
      θ := by
  have he : ⟪(!₂[Real.cos φ, Real.sin φ] : Pt),
      O.center - O.arcPoint upper (θ - φ - π / 2)⟫_ℝ = O.radius * Real.cos θ := by
    rw [inner_coordinates]
    calc
      _ = O.radius * Real.cos (θ - φ + φ) := by
        simp only [arcPoint, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_add]
        simp [x, y]
        ring
      _ = _ := by rw [sub_add_cancel]
  rw [angleOfChord, O.chordNormal_arcPoint φ hθ, he, mul_div_cancel_left₀ _ O.radius_pos.ne',
    Real.arccos_cos hθ.1.le hθ.2.le]

end Disk

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def slidePoint (s : ℝ) : Pt :=
  let O := C.disk j.succ
  O.arcPoint lower (O.arcPos lower (C.pos (.gate j lower)) + 2 * s)

def slideLength (s : ℝ) : ℝ := dist (C.pos (.gate j upper)) (C.slidePoint j s)

@[simp] theorem slidePoint_zero : C.slidePoint j 0 = C.pos (.gate j lower) := by
  simp only [slidePoint, mul_zero, add_zero]
  exact (C.disk j.succ).arcPoint_arcPos lower (C.gate_on j lower).2

@[simp] theorem slideLength_zero : C.slideLength j 0 = C.g j.castSucc.succ := by
  rw [slideLength, slidePoint_zero, g, tag_gate, tag_gate]

theorem slidePoint_mem_circle (s : ℝ) : C.slidePoint j s ∈ (C.disk j.succ).circle :=
  (C.disk j.succ).arcPoint_mem_circle lower _

theorem slidePoint_eq_rotateAbout (s : ℝ) :
    C.slidePoint j s =
      rotateAbout (C.disk j.succ).center (2 * s) (C.pos (.gate j lower)) := by
  have h := (C.disk j.succ).rotateAbout_center_arcPoint lower (2 * s)
    ((C.disk j.succ).arcPos lower (C.pos (.gate j lower)))
  rw [Disk.arcPoint_arcPos _ _ (C.gate_on j lower).2, rotationSign_lower, one_mul] at h
  exact h.symm

theorem contDiff_slidePoint : ContDiff ℝ ∞ (C.slidePoint j) := by
  rw [funext (C.slidePoint_eq_rotateAbout j)]
  exact (contDiff_rotateAbout _ _).comp (contDiff_const.mul contDiff_id)

theorem slide_arcPoints (s : ℝ) :
    let O := C.disk j.succ
    let ξ := C.chordAngle j j.succ
    let φ := C.normalAngle j
    C.pos (.gate j upper) = O.arcPoint upper (ξ + s - (φ + s) - π / 2) ∧
    C.slidePoint j s = O.arcPoint lower (ξ + s + (φ + s) - π / 2) := by
  dsimp only
  constructor
  · rw [add_sub_add_right_eq_sub]
    exact (C.gate_eq_arcPoint j (Or.inr rfl)).1
  · dsimp only [slidePoint]
    rw [(C.arcPos_gate j (Or.inr rfl)).2]
    congr 1
    ring

theorem slide_chord (s : ℝ) :
    C.slidePoint j s - C.pos (.gate j upper) =
      (2 * (C.disk j.succ).radius * Real.sin (C.chordAngle j j.succ + s)) •
        upper.chordDir (C.normalAngle j + s) := by
  obtain ⟨ha, hb⟩ := C.slide_arcPoints j s
  rw [ha, hb, Disk.arcPoint_chord]

variable {s : ℝ}

theorem slideLength_eq (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    C.slideLength j s = 2 * (C.disk j.succ).radius * Real.sin (C.chordAngle j j.succ + s) := by
  have hp := mul_pos (mul_pos zero_lt_two (C.disk j.succ).radius_pos)
    (Real.sin_pos_of_mem_Ioo hξ)
  rw [slideLength, dist_eq_norm', C.slide_chord, norm_smul, norm_chordDir, mul_one,
    Real.norm_of_nonneg hp.le]

theorem slideLength_pos (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    0 < C.slideLength j s := by
  rw [C.slideLength_eq j hξ]
  exact mul_pos (mul_pos zero_lt_two (C.disk j.succ).radius_pos) (Real.sin_pos_of_mem_Ioo hξ)

theorem angleOfChord_slidePoint (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    (C.disk j.succ).angleOfChord (C.pos (.gate j upper)) (C.slidePoint j s) =
      C.chordAngle j j.succ + s := by
  obtain ⟨ha, hb⟩ := C.slide_arcPoints j s
  rw [ha, hb, Disk.angleOfChord_arcPoint _ _ hξ]

theorem arcPos_slidePoint (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π)
    (hφ : |C.normalAngle j + s| < π / 2) :
    (C.disk j.succ).arcPos lower (C.slidePoint j s) =
      (C.disk j.succ).arcPos lower (C.pos (.gate j lower)) + 2 * s := by
  apply Disk.arcPos_arcPoint
  rw [(C.arcPos_gate j (Or.inr rfl)).2]
  obtain ⟨hl, hu⟩ := abs_lt.mp hφ
  constructor <;> linarith only [hl, hu, hξ.1, hξ.2]

theorem eventually_slide_angles :
    ∀ᶠ s in 𝓝 (0 : ℝ), C.chordAngle j j.succ + s ∈ Ioo 0 π ∧ |C.normalAngle j + s| < π / 2 := by
  apply Eventually.and
  · apply (continuousAt_const.add continuousAt_id).eventually_mem
    apply isOpen_Ioo.mem_nhds
    simpa using (C.chordAngle_spec j (Or.inr rfl)).1
  · apply (continuousAt_const.add continuousAt_id).abs.eventually_lt continuousAt_const
    simpa using (C.normalAngle_spec j).1

theorem eventually_slidePoint_below :
    ∀ᶠ s in 𝓝 (0 : ℝ), y (C.slidePoint j s) < 0 := by
  have hy := ((continuousAt_pt_iff (t₀ := 0)).mp (C.contDiff_slidePoint j).continuous.continuousAt).2
  exact hy.eventually_lt continuousAt_const (by simpa using (C.straddle j).2)

theorem eventuallyEq_slideLength (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    C.slideLength j =ᶠ[𝓝 s] fun t =>
      2 * (C.disk j.succ).radius * Real.sin (C.chordAngle j j.succ + t) := by
  have h := (continuousAt_const.add continuousAt_id).eventually_mem (isOpen_Ioo.mem_nhds hξ)
  filter_upwards [h] with t ht using C.slideLength_eq j ht

theorem contDiffAt_slideLength (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (C.slideLength j) s := by
  apply ContDiffAt.congr_of_eventuallyEq _ (C.eventuallyEq_slideLength j hξ)
  exact contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp s
    (contDiffAt_const.add contDiffAt_id))

theorem hasDerivAt_slideLength (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    HasDerivAt (C.slideLength j)
      (2 * (C.disk j.succ).radius * Real.cos (C.chordAngle j j.succ + s)) s := by
  have hd := ((hasDerivAt_id' s).const_add (C.chordAngle j j.succ)).sin.const_mul
    (2 * (C.disk j.succ).radius)
  rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq (C.eventuallyEq_slideLength j hξ)

theorem deriv_slideLength_div (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    deriv (C.slideLength j) s / C.slideLength j s = Real.cot (C.chordAngle j j.succ + s) := by
  rw [(C.hasDerivAt_slideLength j hξ).deriv, C.slideLength_eq j hξ,
    mul_div_mul_left _ _ (mul_pos zero_lt_two (C.disk j.succ).radius_pos).ne',
    Real.cot_eq_cos_div_sin]

theorem slide_right_lower (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π)
    (hφ : |C.normalAngle j + s| < π / 2) :
    let O := C.disk j.succ
    O.radius * (O.arcPos lower (C.pos (tag j.succ.succ lower)) -
      O.arcPos lower (C.slidePoint j s)) = C.rail j.succ lower - 2 * O.radius * s := by
  dsimp only
  rw [rail, Fin.castSucc_succ, tag_gate, C.arcPos_slidePoint j hξ hφ]
  ring

theorem slide_exit_chord (hz : C.rail j.castSucc upper = 0)
    (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) :
    C.slidePoint j s - C.pos (tag j.castSucc.castSucc upper) =
      C.slideLength j s • upper.chordDir (C.phiIn j.castSucc + (C.meanRailAngle j.castSucc + s)) := by
  rw [(C.zero_rail_tip j.castSucc upper hz).1, tag_gate, C.slide_chord, C.slideLength_eq j hξ,
    ← add_assoc, ← eq_add_of_sub_eq' ((C.upper_rail_eq_zero_iff j.castSucc).mp hz).symm,
    phiOut_castSucc]

theorem slide_wedge_angle (hz : C.rail j.castSucc upper = 0)
    (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π) (hw : C.meanRailAngle j.castSucc + s ∈ Ioo 0 π) :
    ∠ (C.pos (tag j.castSucc.castSucc lower)) (C.pos (tag j.castSucc.castSucc upper))
      (C.slidePoint j s) = C.meanRailAngle j.castSucc + s := by
  have hW : C.IsWedge j.castSucc := ⟨upper, hz⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, C.slide_exit_chord j hz hξ,
    ← opposite_upper, C.entrance_chord,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hW.chords_pos.1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (C.slideLength_pos j hξ),
    upper.angle_chordDir (by rw [add_sub_cancel_left, abs_of_pos hw.1]; exact hw.2.le),
    add_sub_cancel_left, abs_of_pos hw.1]

end DiskChain
end DelaunayStretch
