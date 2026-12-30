module

public import DelaunayChains.MaximalChain.ChordAngles
import DelaunayChains.ChainReduction.FaceEdges
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open NormedSpace Side Set

def TransversePair (A B : Disk) : Prop :=
  |A.radius - B.radius| < dist A.center B.center ∧ dist A.center B.center < A.radius + B.radius

def centerDir (A B : Disk) : Pt := normalize (B.center - A.center)

def gateProjection (A B : Disk) : ℝ :=
  (dist A.center B.center ^ 2 + A.radius ^ 2 - B.radius ^ 2) / (2 * dist A.center B.center)

def gateMidpoint (A B : Disk) : Pt := A.center + gateProjection A B • centerDir A B

def gateHalfChord (A B : Disk) : ℝ := Real.sqrt (A.radius ^ 2 - gateProjection A B ^ 2)

def gatePoint (A B : Disk) : Side → Pt
  | upper => gateMidpoint A B + gateHalfChord A B • quarterTurn (centerDir A B)
  | lower => gateMidpoint A B - gateHalfChord A B • quarterTurn (centerDir A B)

variable {A B : Disk}

theorem smul_centerDir (A B : Disk) :
    dist A.center B.center • centerDir A B = B.center - A.center := by
  rw [dist_eq_norm', centerDir, norm_smul_normalize]

theorem gateProjection_spec (hd : 0 < dist A.center B.center) :
    2 * dist A.center B.center * gateProjection A B =
      dist A.center B.center ^ 2 + A.radius ^ 2 - B.radius ^ 2 :=
  mul_div_cancel₀ _ (mul_pos two_pos hd).ne'

theorem transversePair_iff (hd : 0 < dist A.center B.center) :
    TransversePair A B ↔ 0 < A.radius ^ 2 - gateProjection A B ^ 2 := by
  have hl : -A.radius < gateProjection A B ↔ B.radius < dist A.center B.center + A.radius := by
    rw [← mul_lt_mul_iff_right₀ (mul_pos two_pos hd), gateProjection_spec hd,
      ← sq_lt_sq₀ B.radius_pos.le (add_pos hd A.radius_pos).le]
    constructor <;> intro h <;> linarith only [h]
  have hr : gateProjection A B < A.radius ↔ |dist A.center B.center - A.radius| < B.radius := by
    rw [← mul_lt_mul_iff_right₀ (mul_pos two_pos hd), gateProjection_spec hd,
      ← sq_lt_sq₀ (abs_nonneg _) B.radius_pos.le, sq_abs]
    constructor <;> intro h <;> linarith only [h]
  rw [TransversePair, sub_pos, sq_lt_sq, abs_of_pos A.radius_pos, abs_lt, abs_lt, hl, hr, abs_lt]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩, by linarith only [h₃]⟩

namespace TransversePair

variable (h : TransversePair A B)
include h

theorem center_dist_pos : 0 < dist A.center B.center := (abs_nonneg _).trans_lt h.1

theorem norm_centerDir : ‖centerDir A B‖ = 1 :=
  norm_normalize (sub_ne_zero.mpr (dist_pos.mp h.center_dist_pos).symm)

theorem gateHalfChord_pos : 0 < gateHalfChord A B :=
  Real.sqrt_pos_of_pos ((transversePair_iff h.center_dist_pos).mp h)

private theorem frame_sq (u v : ℝ) :
    ‖u • centerDir A B + v • quarterTurn (centerDir A B)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← (rotateToAxis h.norm_centerDir).norm_map, map_add, map_smul, map_smul,
    rotateToAxis_quarter, rotateToAxis_dir, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [quarterTurn, x, y]

private theorem dist_sq (s : Side) {c : Pt} {u : ℝ}
    (hc : gateMidpoint A B - c = u • centerDir A B) :
    dist (gatePoint A B s) c ^ 2 = u ^ 2 + gateHalfChord A B ^ 2 := by
  rw [dist_eq_norm]
  cases s
  · rw [gatePoint, add_sub_right_comm, hc, h.frame_sq]
  · rw [gatePoint, sub_right_comm, hc, sub_eq_add_neg, ← neg_smul, h.frame_sq, neg_sq]

theorem gatePoint_mem (s : Side) : gatePoint A B s ∈ A.circle ∩ B.circle := by
  have ha : gateMidpoint A B - A.center = gateProjection A B • centerDir A B :=
    add_sub_cancel_left _ _
  have hb : gateMidpoint A B - B.center =
      (gateProjection A B - dist A.center B.center) • centerDir A B := by
    rw [sub_smul, smul_centerDir, ← ha, sub_sub_sub_cancel_right]
  have hh : gateHalfChord A B ^ 2 = A.radius ^ 2 - gateProjection A B ^ 2 :=
    Real.sq_sqrt ((transversePair_iff h.center_dist_pos).mp h).le
  rw [mem_inter_iff, Disk.mem_circle, Disk.mem_circle, ← sq_eq_sq₀ dist_nonneg A.radius_pos.le,
    ← sq_eq_sq₀ dist_nonneg B.radius_pos.le, h.dist_sq s ha, h.dist_sq s hb, hh]
  exact ⟨add_sub_cancel _ _, by linarith only [gateProjection_spec h.center_dist_pos]⟩

theorem gatePoint_dist :
    dist (gatePoint A B upper) (gatePoint A B lower) = 2 * gateHalfChord A B := by
  apply (sq_eq_sq₀ dist_nonneg (mul_pos two_pos h.gateHalfChord_pos).le).mp
  rw [dist_eq_norm, gatePoint, gatePoint, sub_eq_add_neg (gateMidpoint A B),
    add_sub_add_left_eq_sub, sub_neg_eq_add, ← add_smul, ← two_mul]
  simpa only [zero_smul, zero_add, zero_pow (by decide : 2 ≠ 0)] using
    h.frame_sq 0 (2 * gateHalfChord A B)

theorem crossing : A.circle ∩ B.circle = {gatePoint A B upper, gatePoint A B lower} :=
  Disk.circle_inter_circle_of_two
    (fun e => (dist_pos.mp h.center_dist_pos) (congrArg Disk.center e))
    (dist_pos.mp ((mul_pos two_pos h.gateHalfChord_pos).trans_eq h.gatePoint_dist.symm))
    (h.gatePoint_mem upper) (h.gatePoint_mem lower)

end TransversePair

namespace IsChord

variable {a b : Pt} (ha : IsChord A a b) (hb : IsChord B a b)
include ha hb

theorem center_step :
    B.center - A.center = (chordOffset B a b - chordOffset A a b) • chordNormal a b := by
  rw [sub_smul, ← hb.center_sub_midpoint, ← ha.center_sub_midpoint, sub_sub_sub_cancel_right]

variable (hx : x A.center < x B.center)
include hx

theorem offset_lt : chordOffset A a b < chordOffset B a b := by
  have hp : 0 < x (B.center - A.center) := sub_pos.mpr hx
  rw [ha.center_step hb] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp ha.normal_x_pos.le)

theorem center_dist_eq :
    dist A.center B.center = chordOffset B a b - chordOffset A a b := by
  rw [dist_eq_norm', ha.center_step hb, norm_smul, ha.norm_normal, mul_one, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (ha.offset_lt hb hx))]

theorem centerDir_eq : centerDir A B = chordNormal a b := by
  rw [centerDir, ha.center_step hb, normalize_smul_of_pos (sub_pos.mpr (ha.offset_lt hb hx)),
    normalize_eq_self_of_norm_eq_one ha.norm_normal]

theorem gateProjection_eq : gateProjection A B = -chordOffset A a b := by
  rw [gateProjection, ha.center_dist_eq hb hx,
    div_eq_iff (mul_pos two_pos (sub_pos.mpr (ha.offset_lt hb hx))).ne',
    ← ha.offset_sq_add, ← hb.offset_sq_add]
  ring

theorem altitude_sq : A.radius ^ 2 - gateProjection A B ^ 2 = (dist a b / 2) ^ 2 := by
  rw [ha.gateProjection_eq hb hx, neg_sq, ← ha.offset_sq_add, add_sub_cancel_left]

theorem transversePair : TransversePair A B := by
  apply (transversePair_iff (dist_pos.mpr fun e => hx.ne (congrArg x e))).mpr
  rw [ha.altitude_sq hb hx]
  exact sq_pos_of_pos (half_pos (dist_pos.mpr ha.ne))

theorem gatePoint_eq : gatePoint A B upper = a ∧ gatePoint A B lower = b := by
  have hm : gateMidpoint A B = midpoint ℝ a b := by
    rw [gateMidpoint, ha.gateProjection_eq hb hx, ha.centerDir_eq hb hx, neg_smul,
      ← ha.center_sub_midpoint, ← sub_eq_add_neg, sub_sub_cancel]
  have hh : gateHalfChord A B • quarterTurn (centerDir A B) = (⅟2 : ℝ) • (a - b) := by
    rw [gateHalfChord, ha.altitude_sq hb hx, Real.sqrt_sq (half_pos (dist_pos.mpr ha.ne)).le,
      ha.centerDir_eq hb hx, ha.sub_eq, smul_smul, invOf_eq_inv, inv_mul_eq_div]
  constructor
  · rw [gatePoint, hm, hh, ← left_sub_midpoint, add_sub_cancel]
  · rw [gatePoint, hm, hh, ← midpoint_sub_right, sub_sub_cancel]

end IsChord
end DelaunayChains.MaximalChain
