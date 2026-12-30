module

public import DelaunayChains.SaturatedGates.Realignment
import DelaunayChains.ChainReduction.FaceEdges
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Side

def Transverse (O Q : Disk) : Prop :=
  |O.radius - Q.radius| < dist O.center Q.center ∧
    dist O.center Q.center < O.radius + Q.radius

theorem Transverse.centers_ne {O Q : Disk} (h : Transverse O Q) : O.center ≠ Q.center :=
  dist_pos.mp ((abs_nonneg _).trans_lt h.1)

def chordOffset (O Q : Disk) : ℝ :=
  let d := dist O.center Q.center
  (O.radius ^ 2 + d ^ 2 - Q.radius ^ 2) / (2 * d)

def halfChordLength (O Q : Disk) : ℝ := √(O.radius ^ 2 - chordOffset O Q ^ 2)

private theorem altitude_sq_pos_iff {r s d : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 < d) :
    0 < r ^ 2 - ((r ^ 2 + d ^ 2 - s ^ 2) / (2 * d)) ^ 2 ↔
      |r - s| < d ∧ d < r + s := by
  have hden := mul_pos zero_lt_two hd
  rw [sub_pos, sq_lt_sq, abs_of_pos hr, abs_lt, lt_div_iff₀ hden, div_lt_iff₀ hden, abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hu := (sq_lt_sq₀ hs.le (add_pos hr hd).le).mp (by linarith only [h₁])
    have hl : -s < r - d ∧ r - d < s :=
      abs_lt_of_sq_lt_sq' (by linarith only [h₂]) hs.le
    exact ⟨⟨by linarith only [hu], by linarith only [hl.2]⟩, by linarith only [hl.1]⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have hu := (sq_lt_sq₀ hs.le (add_pos hr hd).le).mpr (by linarith only [h₁])
    have hl : (r - d) ^ 2 < s ^ 2 :=
      sq_lt_sq' (by linarith only [h₃]) (by linarith only [h₂])
    exact ⟨by linarith only [hu], by linarith only [hl]⟩

variable {O Q : Disk} {a b p : Pt}

theorem mem_circles_iff (hne : O.center ≠ Q.center) :
    p ∈ O.circle ∩ Q.circle ↔
      let z := realign 0 O.center Q.center p
      x z = chordOffset O Q ∧ y z ^ 2 = O.radius ^ 2 - chordOffset O Q ^ 2 := by
  let z := realign 0 O.center Q.center p
  have h₁ : dist p O.center ^ 2 = x z ^ 2 + y z ^ 2 := by
    rw [← dist_realign 0 O.center Q.center, realign_left, dist_sq_coordinates]
    simp [x, y, z]
  have h₂ : dist p Q.center ^ 2 = (x z - dist O.center Q.center) ^ 2 + y z ^ 2 := by
    rw [← dist_realign 0 O.center Q.center, realign_right, zero_add, dist_sq_coordinates]
    simp [x, y, z]
  rw [Set.mem_inter_iff, Disk.mem_circle, Disk.mem_circle,
    ← sq_eq_sq₀ dist_nonneg O.radius_pos.le, ← sq_eq_sq₀ dist_nonneg Q.radius_pos.le, h₁, h₂]
  have hx : x z = chordOffset O Q ↔
      x z * (2 * dist O.center Q.center) =
        O.radius ^ 2 + dist O.center Q.center ^ 2 - Q.radius ^ 2 :=
    eq_div_iff (mul_pos zero_lt_two (dist_pos.mpr hne)).ne'
  constructor
  · rintro ⟨ha, hb⟩
    have he := hx.mpr (by linarith only [ha, hb])
    exact ⟨he, by rw [← he]; linarith only [ha]⟩
  · rintro ⟨he, hy⟩
    rw [← he] at hy
    exact ⟨by linarith only [hy], by linarith only [hy, hx.mp he]⟩

theorem transverse_of_two (hne : O.center ≠ Q.center) (hab : a ≠ b)
    (ha : a ∈ O.circle ∩ Q.circle) (hb : b ∈ O.circle ∩ Q.circle) : Transverse O Q := by
  obtain ⟨hax, hay⟩ := (mem_circles_iff hne).mp ha
  obtain ⟨hbx, hby⟩ := (mem_circles_iff hne).mp hb
  apply (altitude_sq_pos_iff O.radius_pos Q.radius_pos (dist_pos.mpr hne)).mp
  by_contra! h
  have ha₀ := (sq_nonpos_iff _).mp (hay.trans_le h)
  have hb₀ := (sq_nonpos_iff _).mp (hby.trans_le h)
  exact hab ((realign 0 O.center Q.center).injective
    (PiLp.ext (Fin.forall_fin_two.mpr ⟨hax.trans hbx.symm, ha₀.trans hb₀.symm⟩)))

theorem circle_inter_prescribed (hne : O.center ≠ Q.center) (hab : a ≠ b)
    (ha : a ∈ O.circle ∩ Q.circle) (hb : b ∈ O.circle ∩ Q.circle) :
    O.circle ∩ Q.circle = {a, b} :=
  Disk.circle_inter_circle_of_two (fun he => hne (congrArg Disk.center he)) hab ha hb

theorem Transverse.radicand_pos (h : Transverse O Q) : 0 < O.radius ^ 2 - chordOffset O Q ^ 2 :=
  (altitude_sq_pos_iff O.radius_pos Q.radius_pos (dist_pos.mpr h.centers_ne)).mpr h

theorem Transverse.halfChordLength_pos (h : Transverse O Q) : 0 < halfChordLength O Q :=
  Real.sqrt_pos.mpr h.radicand_pos

def circlePoint (O Q : Disk) (s : Side) : Pt :=
  (realign 0 O.center Q.center).symm
    !₂[chordOffset O Q, match s with
      | upper => halfChordLength O Q
      | lower => -halfChordLength O Q]

theorem Transverse.circlePoint_mem (h : Transverse O Q) (s : Side) :
    circlePoint O Q s ∈ O.circle ∩ Q.circle := by
  simp only [mem_circles_iff h.centers_ne, circlePoint, AffineIsometryEquiv.apply_symm_apply]
  refine ⟨rfl, ?_⟩
  cases s
  · exact Real.sq_sqrt h.radicand_pos.le
  · exact (neg_sq _).trans (Real.sq_sqrt h.radicand_pos.le)

theorem Transverse.circlePoint_ne (h : Transverse O Q) :
    circlePoint O Q upper ≠ circlePoint O Q lower := by
  intro he
  have hy := congrArg (fun p => y (realign 0 O.center Q.center p)) he
  simp only [circlePoint, AffineIsometryEquiv.apply_symm_apply] at hy
  exact (neg_lt_self h.halfChordLength_pos).ne' hy

theorem Transverse.inter_eq (h : Transverse O Q) :
    O.circle ∩ Q.circle = {circlePoint O Q upper, circlePoint O Q lower} :=
  circle_inter_prescribed h.centers_ne h.circlePoint_ne
    (h.circlePoint_mem upper) (h.circlePoint_mem lower)

theorem Transverse.height_lt (h : Transverse O Q) (hx : x O.center < x Q.center) :
    y (circlePoint O Q lower) < y (circlePoint O Q upper) := by
  have hr : 0 < (terminalRotation O.center Q.center : ℂ).re := by
    rw [terminalRotation_re h.centers_ne]
    exact div_pos (sub_pos.mpr hx) (dist_pos.mpr h.centers_ne)
  rw [← sub_pos, ← complexCoord_im, ← complexCoord_im, ← Complex.sub_im, ← map_sub,
    ← inv_mul_cancel_left₀ (Circle.coe_ne_zero (terminalRotation O.center Q.center))
      (complexCoord (circlePoint O Q upper - circlePoint O Q lower)),
    ← realign_sub 0, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.mul_im, Complex.conj_re]
  simp [circlePoint, x, y]
  exact mul_pos hr (add_pos h.halfChordLength_pos h.halfChordLength_pos)

end DelaunayChains.SaturatedGates
