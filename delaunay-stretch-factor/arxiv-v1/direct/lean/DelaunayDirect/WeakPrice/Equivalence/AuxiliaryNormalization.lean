module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySeparator
public import Mathlib.Analysis.Convex.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set AffineMap TerminalRefinement

namespace SegmentNormalization

def toUnit (S T : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (T - S)⁻¹ • (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ S)

variable {S T A B X : ℂ}

theorem toUnit_apply (S T z : ℂ) : toUnit S T z = (z - S) / (T - S) := by
  change (T - S)⁻¹ * (z - S) = _
  rw [div_eq_mul_inv, mul_comm]

@[simp] theorem toUnit_source (S T : ℂ) : toUnit S T S = 0 := by
  rw [toUnit_apply, sub_self, zero_div]

theorem toUnit_target (hST : S ≠ T) : toUnit S T T = 1 := by
  rw [toUnit_apply, div_self (sub_ne_zero.mpr hST.symm)]

theorem toUnit_sub (S T A B : ℂ) : toUnit S T A - toUnit S T B = (A - B) / (T - S) := by
  rw [toUnit_apply, toUnit_apply, ← sub_div, sub_sub_sub_cancel_right]

theorem toUnit_injective (hST : S ≠ T) : Function.Injective (toUnit S T) := by
  intro A B h
  rwa [toUnit_apply, toUnit_apply, div_left_inj₀ (sub_ne_zero.mpr hST.symm), sub_left_inj] at h

theorem dist_toUnit (S T A B : ℂ) :
    dist (toUnit S T A) (toUnit S T B) = dist A B / dist S T := by
  rw [dist_eq_norm, toUnit_sub, norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm T S]

theorem toUnit_lineMap (hST : S ≠ T) (x : ℝ) : toUnit S T (lineMap S T x) = x := by
  rw [apply_lineMap, toUnit_source, toUnit_target hST, lineMap_apply_module',
    sub_zero, add_zero, Complex.real_smul, mul_one]

theorem toUnit_mem_openSegment_iff (hST : S ≠ T) :
    toUnit S T X ∈ openSegment ℝ (toUnit S T A) (toUnit S T B) ↔ X ∈ openSegment ℝ A B := by
  rw [← image_openSegment, (toUnit_injective hST).mem_set_image]

theorem im_sub_im (S T A B : ℂ) :
    (toUnit S T B).im - (toUnit S T A).im = transitDet (T - S) (B - A) / dist S T ^ 2 := by
  rw [← Complex.sub_im, toUnit_sub, Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq,
    ← dist_eq_norm, dist_comm T S, transitDet, mul_comm (B - A).im, mul_comm (B - A).re]

variable {n : ℕ} {ρ : ℝ}

def lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  θ i - (T - S).arg

theorem radius_pos (hST : S ≠ T) (hρ : 0 < ρ) : 0 < ρ / dist S T :=
  div_pos hρ (dist_pos.mpr hST)

theorem toUnit_circleMap (S T c : ℂ) (ρ a : ℝ) :
    toUnit S T (circleMap c ρ a) =
      circleMap (toUnit S T c) (ρ / dist S T) (a - (T - S).arg) := by
  rw [← sub_left_inj (a := toUnit S T c), toUnit_sub, circleMap_sub_center,
    circleMap_sub_center, dist_comm S T, dist_eq_norm, ← circleMap_zero_div,
    circleMap_zero_norm_arg]

theorem ordered_lifts (S T : ℂ) {θ : Fin (n + 1) → ℝ} (hθ : Ordered θ) :
    Ordered (lifts S T θ) := by
  refine ⟨fun _ _ hij => sub_lt_sub_right (hθ.1 hij) _, ?_⟩
  unfold lifts
  linarith only [hθ.2]

theorem gap_lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    gap (lifts S T θ) i = gap θ i := by
  unfold gap lifts
  split <;> ring

theorem oppositeAngle_lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    oppositeAngle (lifts S T θ) i = oppositeAngle θ i := by
  rw [oppositeAngle, gap_lifts, oppositeAngle]

theorem chord_lifts (S T : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    chord (ρ / dist S T) (gap (lifts S T θ) i) = chord ρ (gap θ i) / dist S T := by
  rw [gap_lifts, chord, chord]
  ring

theorem sideBounds_lifts_iff (hST : S ≠ T) (ρ : ℝ) (θ h : Fin (n + 1) → ℝ) :
    SideBounds (ρ / dist S T) (lifts S T θ) (fun i => h i / dist S T) ↔ SideBounds ρ θ h := by
  simp only [SideBounds, chord_lifts, ← sub_div, abs_div, abs_of_nonneg dist_nonneg,
    div_le_div_iff_of_pos_right (dist_pos.mpr hST)]

end SegmentNormalization

structure TransverseCrossing (S T A B : ℂ) (u : ℝ) : Prop where
  interior : u ∈ Ioo 0 1
  onSide : lineMap S T u ∈ openSegment ℝ A B
  transverse : transitDet (T - S) (B - A) ≠ 0

namespace TransverseCrossing

open SegmentNormalization

variable {S T A B : ℂ} {u : ℝ} (p : TransverseCrossing S T A B u)
include p

theorem terminals_ne : S ≠ T := by
  intro h
  exact p.transverse (by simp [h, transitDet])

theorem heights_ne : (toUnit S T A).im ≠ (toUnit S T B).im := by
  apply Ne.symm
  rw [← sub_ne_zero, im_sub_im]
  exact div_ne_zero p.transverse (pow_ne_zero _ (dist_pos.mpr p.terminals_ne).ne')

theorem normalized_mark : (u : ℂ) ∈ openSegment ℝ (toUnit S T A) (toUnit S T B) := by
  rw [← toUnit_lineMap p.terminals_ne, toUnit_mem_openSegment_iff p.terminals_ne]
  exact p.onSide

theorem existsUnique_separator :
    ∃! d : Separator, s(d.L, d.U) = s(toUnit S T A, toUnit S T B) ∧ d.u = u :=
  Separator.existsUnique_of_crossing p.interior p.normalized_mark p.heights_ne

def separator : Separator := p.existsUnique_separator.exists.choose

theorem separator_pair :
    s(p.separator.L, p.separator.U) = s(toUnit S T A, toUnit S T B) :=
  p.existsUnique_separator.exists.choose_spec.1

@[simp] theorem separator_u : p.separator.u = u :=
  p.existsUnique_separator.exists.choose_spec.2

theorem separator_isSide_iff {n : ℕ} (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    p.separator.IsSide (toUnit S T c) (ρ / dist S T) (lifts S T θ) i ↔
      s(circleMap c ρ (θ i), circleMap c ρ (θ (i + 1))) = s(A, B) := by
  simp only [Separator.IsSide, lifts, ← toUnit_circleMap, p.separator_pair]
  rw [← Sym2.map_mk (toUnit S T), ← Sym2.map_mk (toUnit S T),
    (Sym2.map.injective (toUnit_injective p.terminals_ne)).eq_iff]

end TransverseCrossing

end DelaunayDirect.SaturatedPrice
