module

public import DelaunayStretch.Criticality.OppositeStationarity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set Side
open scoped Topology

theorem Wedge.normalized_turn_derivatives {a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    let T := fun s => turnForIncrement a b w (b * s)
    let u := 1 / (deriv (f a b) w / b)
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ T s) ∧
      HasDerivAt T u 0 ∧ HasDerivAt (deriv T) (-κ a b w * u ^ 2) 0 := by
  intro T u
  let l := fun s => f a b w + b * s
  have hl (s : ℝ) : HasDerivAt l b s := (hasDerivAt_const_mul b).const_add _
  have hl₀ : l 0 = f a b w := by simp [l]
  have hm : l 0 ∈ f a b '' Ioo 0 π := hl₀.symm ▸ mem_image_of_mem _ hw
  have ht : ∀ᶠ s in 𝓝 0, HasDerivAt T (deriv (inverseLength a b) (l s) * b) s := by
    filter_upwards [(hl 0).continuousAt.eventually_mem ((isOpen_image_f ha hb).mem_nhds hm)]
      with s hs
    exact ((hasDerivAt_inverseLength ha hb hs).differentiableAt.hasDerivAt.comp s
      (hl s)).sub_const w
  have hd := ((hasDerivAt_deriv_inverseLength ha hb hm).comp 0 (hl 0)).mul_const b
  have hp := (deriv_f_pos ha hb hw).ne'
  refine ⟨ht.mono fun _ h => h.differentiableAt, ht.self_of_nhds.congr_deriv ?_,
    (hd.congr_of_eventuallyEq (ht.mono fun _ h => h.deriv)).congr_deriv ?_⟩
  · unfold u
    rw [hl₀, (inverseLength_derivatives ha hb hw).1, one_div_div]
    ring
  · rw [hl₀, inverseLength_f ha hb hw]
    unfold κ u
    field_simp

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def oppositeRate : ℝ := 1 / x (C.oppositePartials j)

def oppositeKappa : ℝ :=
  Wedge.κ (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) (C.meanRailAngle j.castSucc)

def oppositeTurn (s : ℝ) : ℝ := C.wedgeTurn j.castSucc (C.g j.castSucc.succ * s)

def commonCostParams (s : ℝ) : OppositeParams :=
  !₂[C.oppositeTurn j s, (C.symmetry .reverse).oppositeTurn j.rev s, 0]

def commonCostSpan (s : ℝ) : ℝ := C.oppositeSpan j (C.commonCostParams j s)

section
variable {C : DiskChain n} {j : Fin n} (hw : C.IsWedge j.castSucc)
include hw

theorem IsWedge.oppositeRate_pos : 0 < C.oppositeRate j := one_div_pos.mpr hw.E_pos

theorem IsWedge.oppositeKappa_pos : 0 < C.oppositeKappa j :=
  Wedge.κ_pos hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem

theorem IsWedge.oppositeTurn_zero : C.oppositeTurn j 0 = 0 := by
  rw [oppositeTurn, mul_zero, hw.wedgeTurn_zero]

theorem IsWedge.oppositeTurn_derivatives :
    let T := C.oppositeTurn j
    let u := C.oppositeRate j
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ T s) ∧
      HasDerivAt T u 0 ∧ HasDerivAt (deriv T) (-C.oppositeKappa j * u ^ 2) 0 := by
  have h := Wedge.normalized_turn_derivatives hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem
  dsimp only at h
  rw [hw.partials.1] at h
  exact h

theorem IsWedge.tendsto_oppositeTurn : Tendsto (C.oppositeTurn j) (𝓝 0) (𝓝 0) := by
  simpa only [hw.oppositeTurn_zero] using hw.oppositeTurn_derivatives.2.1.continuousAt.tendsto

theorem IsWedge.eventually_oppositeCost :
    ∀ᶠ s in 𝓝 0, C.oppositeCost j (C.oppositeTurn j s) 0 / C.g j.castSucc.succ -
      C.oppositeCost j 0 0 / C.g j.castSucc.succ = s := by
  have ht : Tendsto (fun s => C.g j.castSucc.succ * s) (𝓝 0) (𝓝 0) := by
    simpa using (hasDerivAt_const_mul (x := 0) (C.g j.castSucc.succ)).continuousAt.tendsto
  filter_upwards [ht.eventually (Wedge.eventually_increment_turnForIncrement
    hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem)] with s hs
  simp only [oppositeCost, add_zero, one_mul, ← sub_div]
  exact (div_eq_iff (C.g_pos j).ne').mpr (hs.2.trans (mul_comm _ _))

end

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem left_wedge : C.IsWedge j.castSucc := ⟨upper, h.left⟩

theorem commonCostParams_zero : C.commonCostParams j 0 = 0 := by
  rw [commonCostParams, h.left_wedge.oppositeTurn_zero, h.reverse.left_wedge.oppositeTurn_zero]
  exact PiLp.ext fun i => by fin_cases i <;> rfl

theorem tendsto_commonCostParams : Tendsto (C.commonCostParams j) (𝓝 0) (𝓝 0) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact h.left_wedge.tendsto_oppositeTurn
  · exact h.reverse.left_wedge.tendsto_oppositeTurn
  · exact tendsto_const_nhds

theorem eventually_commonCost :
    ∀ᶠ s in 𝓝 0, let q := C.commonCostParams j s
      h.variation.Admissible q ∧ C.oppositeLength j q = C.g j.castSucc.succ ∧
      C.oppositeCost₁ j q - C.oppositeCost₁ j 0 = s ∧
      C.oppositeCost₂ j q - C.oppositeCost₂ j 0 = s := by
  have he := h.reverse.left_wedge.eventually_oppositeCost
  rw [C.reverse_gate_length] at he
  filter_upwards [h.tendsto_commonCostParams.eventually h.eventually_admissible,
    h.left_wedge.eventually_oppositeCost, he] with s ha hl hr
  exact ⟨ha, by simp [oppositeLength, commonCostParams], hl, hr⟩

end OppositeTies

private theorem hasDerivAt_rotate_neg {g : ℝ → ℝ} {u s : ℝ} (hg : HasDerivAt g u s) (d : Pt) :
    HasDerivAt (fun t => rotateVector (-g t) d) (-u • rotateVector (-g s) (quarterTurn d)) s := by
  have hr : HasDerivAt (fun t => rotateVector t d) (rotateVector (-g s) (quarterTurn d)) (-g s) := by
    simpa only [one_mul, one_smul] using hasDerivAt_rotateVector_mul 1 d (-g s)
  exact hr.scomp s hg.neg

theorem IsWedge.rotated_tip_derivatives {C : DiskChain n} {j : Fin n} (hw : C.IsWedge j.castSucc) :
    let d := C.tipVector j
    let u := C.oppositeRate j
    ∃ (v : ℝ → Pt) (a : Pt),
      (∀ᶠ s in 𝓝 0, HasDerivAt (fun t => rotateVector (-C.oppositeTurn j t) d) (v s) s) ∧
      HasDerivAt v a 0 ∧ x (v 0) = y d * u ∧ y (v 0) = -(x d * u) ∧
      x a = -(x d + y d * C.oppositeKappa j) * u ^ 2 := by
  intro d u
  obtain ⟨he, ht, ht'⟩ := hw.oppositeTurn_derivatives
  let v := fun s => -deriv (C.oppositeTurn j) s •
    rotateVector (-C.oppositeTurn j s) (quarterTurn d)
  have hv := ht'.neg.fun_smul (hasDerivAt_rotate_neg ht (quarterTurn d))
  refine ⟨v, _, he.mono fun _ h => hasDerivAt_rotate_neg h.hasDerivAt d, hv, ?_, ?_, ?_⟩
  all_goals
    simp only [v, Pi.neg_apply, ht.deriv, hw.oppositeTurn_zero, neg_zero, rotateVector_zero,
      quarterTurn_quarterTurn]
    simp [x, y, quarterTurn, u]
    ring

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem commonCostSpan_derivatives :
    let R := C.symmetry .reverse
    let d := C.tipVector j
    let e := R.tipVector j.rev
    let u := C.oppositeRate j
    let v := R.oppositeRate j.rev
    let L := C.L / C.g j.castSucc.succ
    let S := C.commonCostSpan j
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ S s) ∧
      HasDerivAt S (y d * u + y e * v) 0 ∧
      HasDerivAt (deriv S) (-((x d + y d * C.oppositeKappa j) * u ^ 2 +
        (x e + y e * R.oppositeKappa j.rev) * v ^ 2) + (x d * u + x e * v) ^ 2 / L) 0 := by
  intro R d e u v L S
  obtain ⟨p, a, hp, ha, hpx, hpy, hax⟩ := h.left_wedge.rotated_tip_derivatives
  obtain ⟨q, b, hq, hb, hqx, hqy, hbx⟩ := h.reverse.left_wedge.rotated_tip_derivatives
  let F := fun s => C.oppositeVector j (C.commonCostParams j s)
  let V := fun s => p s + q s
  have hf : ∀ᶠ s in 𝓝 0, HasDerivAt F (V s) s := by
    filter_upwards [hp, hq] with s hs ht
    exact (hs.add_const ((1 + (0 : ℝ)) • upper.chordDir (C.normalAngle j))).fun_add ht
  have h₀ : F 0 = !₂[L, 0] := by
    simp only [F, h.commonCostParams_zero, C.oppositeVector_zero, L]
  have hL : 0 < L := div_pos C.L_pos (C.g_pos j)
  have hx : x (F 0) = L := by rw [h₀]; rfl
  have hy : y (F 0) = 0 := by rw [h₀]; rfl
  have hn : F 0 ≠ 0 := fun he => hL.ne' (hx.symm.trans (congrArg x he))
  have hd := norm_derivatives_of_horizontal hf (ha.fun_add hb) hx hy hL
  have hxv : x (V 0) = y d * u + y e * v := congrArg₂ (· + ·) hpx hqx
  have hyv : y (V 0) = -(x d * u + x e * v) := by
    change y (p 0) + y (q 0) = _
    rw [hpy, hqy, ← neg_add]
  have hxa : x (a + b) = -((x d + y d * C.oppositeKappa j) * u ^ 2 +
      (x e + y e * R.oppositeKappa j.rev) * v ^ 2) := by
    change x a + x b = _
    rw [hax, hbx, neg_mul, neg_mul, ← neg_add]
  rw [hxv, hyv, neg_sq, hxa] at hd
  refine ⟨?_, hd⟩
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually_ne hn] with s hs hne
  exact hs.differentiableAt.norm ℝ hne

theorem neg_deriv2_commonCostSpan :
    let R := C.symmetry .reverse
    let d := C.tipVector j
    let e := R.tipVector j.rev
    let u := C.oppositeRate j
    let v := R.oppositeRate j.rev
    (-deriv (deriv (C.commonCostSpan j)) 0) =
      y d * C.oppositeKappa j * u ^ 2 + y e * R.oppositeKappa j.rev * v ^ 2 +
      (x d * u ^ 2 + x e * v ^ 2 - (x d * u + x e * v) ^ 2 / (C.L / C.g j.castSucc.succ)) := by
  dsimp only
  rw [h.commonCostSpan_derivatives.2.2.deriv]
  ring

theorem isLocalMin_commonCostSpan_of_min_cost_sub_le {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ᶠ q in 𝓝 0, min (C.oppositeCost₁ j q - C.oppositeCost₁ j 0)
        (C.oppositeCost₂ j q - C.oppositeCost₂ j 0) ≤
      ρ * (C.oppositeSpan j q - C.oppositeSpan j 0)) :
    IsLocalMin (fun s => C.commonCostSpan j s - s / ρ) 0 := by
  filter_upwards [h.eventually_commonCost, h.tendsto_commonCostParams.eventually hb] with s hs he
  rw [hs.2.2.1, hs.2.2.2, min_self, mul_comm] at he
  change C.commonCostSpan j 0 - 0 / ρ ≤ C.commonCostSpan j s - s / ρ
  rw [zero_div, sub_zero, le_sub_comm, commonCostSpan, commonCostSpan, h.commonCostParams_zero]
  exact (div_le_iff₀ hρ).mpr he

theorem derivatives_of_isLocalMin_commonCostSpan {ρ : ℝ}
    (hm : IsLocalMin (fun s => C.commonCostSpan j s - s / ρ) 0) :
    deriv (C.commonCostSpan j) 0 = 1 / ρ ∧ 0 ≤ deriv (deriv (C.commonCostSpan j)) 0 := by
  let S := C.commonCostSpan j
  have hd := h.commonCostSpan_derivatives
  have hi (s : ℝ) := (hasDerivAt_id' s).div_const ρ
  have he : deriv (fun s => S s - s / ρ) =ᶠ[𝓝 0] fun s => deriv S s - 1 / ρ := by
    filter_upwards [hd.1] with s hs using (hs.hasDerivAt.fun_sub (hi s)).deriv
  refine ⟨sub_eq_zero.mp (he.eq_of_nhds.symm.trans hm.deriv_eq_zero), ?_⟩
  have h₂ := deriv2_nonneg_of_isLocalMin hm (hd.2.1.fun_sub (hi 0)).continuousAt
  rwa [he.deriv_eq, deriv_sub_const] at h₂

end OppositeTies
end DiskChain

namespace Wedge

theorem quadratic_pair_minimum {X Y Z W L : ℝ} (u v : ℝ)
    (hL : 0 < L) (hs : X + Z + (Y + W) = L) :
    IsLeast (range fun m : ℝ =>
      X * (m - u) ^ 2 + Y * m ^ 2 + (Z * (m - v) ^ 2 + W * m ^ 2))
      (X * u ^ 2 + Z * v ^ 2 - (X * u + Z * v) ^ 2 / L) := by
  let p := X * u + Z * v
  have he (m : ℝ) : X * (m - u) ^ 2 + Y * m ^ 2 + (Z * (m - v) ^ 2 + W * m ^ 2) =
      X * u ^ 2 + Z * v ^ 2 - p ^ 2 / L + L * (m - p / L) ^ 2 := by
    calc
      _ = X * u ^ 2 + Z * v ^ 2 - 2 * m * p + L * m ^ 2 := by rw [← hs]; unfold p; ring
      _ = _ := by field_simp; ring
  refine ⟨⟨p / L, ?_⟩, ?_⟩
  · dsimp only
    rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  · rintro _ ⟨m, rfl⟩
    dsimp only
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg hL.le (sq_nonneg _))

theorem contact_quadratic_eq {X H φ : ℝ} (hc : 0 < cos φ) (ha : 0 < X + H * tan φ)
    (u m : ℝ) :
    X * (m - u) ^ 2 + H * tan φ * m ^ 2 =
      H * u ^ 2 * (X * sin φ / (X * cos φ + H * sin φ)) +
      (X + H * tan φ) * (m - X * u / (X + H * tan φ)) ^ 2 := by
  have he : X * cos φ + H * sin φ = (X + H * tan φ) * cos φ := by
    rw [add_mul, mul_assoc H, tan_mul_cos hc.ne']
  rw [he, ← tan_mul_cos hc.ne']
  field_simp
  ring

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem cos_normalAngle_pos : 0 < cos (C.normalAngle j) := by
  rw [(C.normalAngle_spec j).2.1]
  exact C.normal_x_pos j

theorem tipVector_advance_eq :
    x (C.tipVector j) + y (C.tipVector j) * tan (C.normalAngle j) =
      (x (C.contact j.castSucc.succ) - x (C.pos .source)) / C.g j.castSucc.succ := by
  have he := C.gateOffset_eq_zero_of_mem_gate j (C.tag_mem_G _ upper)
  rw [tag_gate, gateOffset_apply, inner_coordinates, ← (C.normalAngle_spec j).2.1,
    ← (C.normalAngle_spec j).2.2] at he
  change cos (C.normalAngle j) * (x (C.pos (.gate j upper)) - x (C.contact j.castSucc.succ)) +
    sin (C.normalAngle j) * (y (C.pos (.gate j upper)) - y (C.contact j.castSucc.succ)) = 0 at he
  rw [C.axis, sub_zero] at he
  rw [C.x_tipVector, C.y_tipVector, tan_eq_sin_div_cos]
  have hc := C.cos_normalAngle_pos j
  have hb := C.g_pos j
  field_simp
  linarith only [he]

theorem tipVector_advance_pos :
    0 < x (C.tipVector j) + y (C.tipVector j) * tan (C.normalAngle j) := by
  rw [C.tipVector_advance_eq, ← C.start]
  exact div_pos (sub_pos.mpr (C.contacts (Fin.succ_pos _))) (C.g_pos j)

theorem tipVector_projection_pos :
    0 < x (C.tipVector j) * cos (C.normalAngle j) + y (C.tipVector j) * sin (C.normalAngle j) := by
  have hc := C.cos_normalAngle_pos j
  simpa only [add_mul, mul_assoc, tan_mul_cos hc.ne'] using mul_pos (C.tipVector_advance_pos j) hc

def oppositeQuadratic (m : ℝ) : ℝ :=
  x (C.tipVector j) * (m - C.oppositeRate j) ^ 2 + y (C.tipVector j) * tan (C.normalAngle j) * m ^ 2

def oppositeM : ℝ :=
  let d := C.tipVector j
  let φ := C.normalAngle j
  C.oppositeKappa j + x d * sin φ / (x d * cos φ + y d * sin φ)

theorem isLeast_oppositeQuadratic_sum :
    let R := C.symmetry .reverse
    let X := x (C.tipVector j)
    let Z := x (R.tipVector j.rev)
    let u := C.oppositeRate j
    let v := R.oppositeRate j.rev
    IsLeast (range fun m => C.oppositeQuadratic j m + R.oppositeQuadratic j.rev m)
      (X * u ^ 2 + Z * v ^ 2 - (X * u + Z * v) ^ 2 / (C.L / C.g j.castSucc.succ)) := by
  dsimp only [oppositeQuadratic]
  rw [C.reverse_normalAngle]
  apply Wedge.quadratic_pair_minimum _ _ (div_pos C.L_pos (C.g_pos j))
  rw [← add_mul, (C.tipVector_heights j).2.2, mul_comm (cos _),
    tan_mul_cos (C.cos_normalAngle_pos j).ne', C.L_div_g_eq]

theorem oppositeM_bound (m : ℝ) :
    let H := y (C.tipVector j)
    let u := C.oppositeRate j
    H * u ^ 2 * C.oppositeM j ≤ H * C.oppositeKappa j * u ^ 2 + C.oppositeQuadratic j m := by
  dsimp only [oppositeM, oppositeQuadratic]
  rw [Wedge.contact_quadratic_eq (C.cos_normalAngle_pos j) (C.tipVector_advance_pos j),
    mul_add, ← add_assoc, mul_right_comm _ (_ ^ 2) (C.oppositeKappa j)]
  exact le_add_of_nonneg_right (mul_nonneg (C.tipVector_advance_pos j).le (sq_nonneg _))

theorem OppositeTies.second_variation {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j) :
    let R := C.symmetry .reverse
    y (C.tipVector j) * C.oppositeRate j ^ 2 * C.oppositeM j +
      y (R.tipVector j.rev) * R.oppositeRate j.rev ^ 2 * R.oppositeM j.rev ≤
      -deriv (deriv (C.commonCostSpan j)) 0 := by
  obtain ⟨m, hm⟩ := (C.isLeast_oppositeQuadratic_sum j).1
  dsimp only at hm ⊢
  rw [h.neg_deriv2_commonCostSpan, ← hm, add_add_add_comm]
  exact add_le_add (C.oppositeM_bound j m) ((C.symmetry .reverse).oppositeM_bound j.rev m)

end DiskChain
end DelaunayStretch
