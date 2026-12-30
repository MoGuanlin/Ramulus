module

public import DelaunayChains.SaturatedGates.GateAngles
public import DelaunayChains.SaturatedGates.OppositeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem tan_normalAngle :
    let a := C.pos (.gate j upper)
    let b := C.pos (.gate j lower)
    Real.tan (normalAngle C j) = (x b - x a) / (y a - y b) := by
  intro a b
  rw [Real.tan_eq_sin_div_cos]
  change y (unitDirection (normalAngle C j)) / x (unitDirection (normalAngle C j)) = _
  rw [← gate_normal, DiskChain.normal, tag_gate, tag_gate]
  exact mul_div_mul_left _ _ (inv_ne_zero (C.g_pos j).ne')

theorem contact_x_eq (s : Side) :
    x (C.contact j.castSucc.succ) =
      x (C.pos (.gate j s)) + y (C.pos (.gate j s)) * Real.tan (normalAngle C j) := by
  let a := C.pos (.gate j upper)
  let b := C.pos (.gate j lower)
  have hy : 0 < y a - y b := sub_pos.mpr ((C.straddle j).2.trans (C.straddle j).1)
  have ht : (y a - y b) * Real.tan (normalAngle C j) = x b - x a := by
    rw [tan_normalAngle, mul_div_cancel₀ _ hy.ne']
  rw [contact_eq_axisCrossing, tag_gate, tag_gate]
  change x a + y a / (y a - y b) * (x b - x a) = _
  rw [← ht, ← mul_assoc, div_mul_cancel₀ _ hy.ne']
  cases s with
  | upper => rfl
  | lower =>
    change _ = x b + y b * Real.tan (normalAngle C j)
    linarith only [ht]

theorem dist_contact_eq {i k : Fin (n + 2)} (hik : i ≤ k) :
    dist (C.contact i) (C.contact k) = x (C.contact k) - x (C.contact i) := by
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr (C.contacts.monotone hik))).mp
  rw [dist_sq_coordinates, C.axis, C.axis]
  ring

def outerGap (z : ℂ) (φ₀ : ℝ) : ℝ := z.re + z.im * Real.tan φ₀

def innerGap (z : ℂ) (φ φ₀ : ℝ) : ℝ := z.im * (Real.tan φ - Real.tan φ₀)

variable {C j} {l r : Fin n}

private theorem left_gate_lt (el : l.succ = j.castSucc) :
    l.castSucc.succ < j.castSucc.succ := by
  rw [← Fin.castSucc_succ, el]
  exact j.castSucc.castSucc_lt_succ

private theorem right_gate_lt (er : r.castSucc = j.succ) :
    j.castSucc.succ < r.castSucc.succ := by
  rw [er, ← Fin.castSucc_succ]
  exact j.succ.castSucc_lt_succ

private theorem gate_lt_finish (r : Fin n) : r.castSucc.succ < Fin.last (n + 1) := by
  rw [← Fin.castSucc_succ]
  exact Fin.castSucc_lt_last _

theorem Wedge.left_crossings (hl : Wedge C j.castSucc upper) (el : l.succ = j.castSucc) :
    let z := oppositeLeftVector C j
    let c := C.contact l.castSucc.succ
    outerGap z (normalAngle C l) = dist (C.pos .source) c ∧
      innerGap z (normalAngle C j) (normalAngle C l) = dist c (C.contact j.castSucc.succ) := by
  have ha := hl.apex_eq
  rw [tag_gate, ← el, Fin.castSucc_succ, tag_gate] at ha
  dsimp only
  rw [← C.start, dist_contact_eq C (Fin.succ_pos _).le, dist_contact_eq C (left_gate_lt el).le,
    C.start, contact_x_eq C l upper, contact_x_eq C j upper, ha]
  simp only [outerGap, innerGap, oppositeLeftVector, map_sub, Complex.sub_re, Complex.sub_im,
    complexCoord_re, complexCoord_im, C.source_axis]
  constructor <;> ring

theorem Wedge.right_crossings (hr : Wedge C j.succ lower) (er : r.castSucc = j.succ) :
    let z := oppositeRightVector C j
    let c := C.contact r.castSucc.succ
    outerGap z (normalAngle C r) = dist c (C.pos .sink) ∧
      innerGap z (normalAngle C j) (normalAngle C r) = dist (C.contact j.castSucc.succ) c := by
  have hb := hr.apex_eq
  rw [Fin.castSucc_succ, tag_gate, ← er, tag_gate] at hb
  dsimp only
  rw [← C.finish, dist_contact_eq C (gate_lt_finish r).le,
    dist_contact_eq C (right_gate_lt er).le, C.finish,
    contact_x_eq C r lower, contact_x_eq C j lower, ← hb]
  simp only [outerGap, innerGap, oppositeRightVector, map_sub, Complex.sub_re, Complex.sub_im,
    complexCoord_re, complexCoord_im, C.sink_axis]
  constructor <;> ring

theorem opposite_crossing_weights (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)
    (el : l.succ = j.castSucc) (er : r.castSucc = j.succ) :
    let t₁ := outerGap (oppositeLeftVector C j) (normalAngle C l)
    let d₁ := innerGap (oppositeLeftVector C j) (normalAngle C j) (normalAngle C l)
    let t₂ := outerGap (oppositeRightVector C j) (normalAngle C r)
    let d₂ := innerGap (oppositeRightVector C j) (normalAngle C j) (normalAngle C r)
    0 < t₁ ∧ 0 < d₁ ∧ 0 < t₂ ∧ 0 < d₂ ∧ C.L = (t₁ + d₁) + (t₂ + d₂) := by
  obtain ⟨ht₁, hd₁⟩ := hl.left_crossings el
  obtain ⟨ht₂, hd₂⟩ := hr.right_crossings er
  have hu := Fin.succ_pos l.castSucc
  have hv := gate_lt_finish r
  dsimp only
  rw [ht₁, hd₁, ht₂, hd₂, C.L_eq, ← C.start, ← C.finish,
    dist_contact_eq C hu.le, dist_contact_eq C (left_gate_lt el).le,
    dist_contact_eq C hv.le, dist_contact_eq C (right_gate_lt er).le]
  exact ⟨sub_pos.mpr (C.contacts hu), sub_pos.mpr (C.contacts (left_gate_lt el)),
    sub_pos.mpr (C.contacts hv), sub_pos.mpr (C.contacts (right_gate_lt er)), by ring⟩

end DelaunayChains.SaturatedGates
