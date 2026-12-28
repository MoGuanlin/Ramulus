module

public import DelaunayDirect.NumericInterface.UpperWallCapDerivatives
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace WallCap

def xLo : ℝ := 999 / 1000

def yLo : ℝ := 1504193851830589 / 2000000000000000

def yHi : ℝ := 1508193851830589 / 2000000000000000

def contactRect : Set (ℝ × ℝ) := Icc xLo 1 ×ˢ Icc yLo yHi

end WallCap

open WallCap

namespace ODERootData

variable (R : ODERootData) {θ ξ u v : ℝ}

def wallCapPhase (z : ℝ) : ℝ := -3 / 4 + (R.p + 3 / 4) * z

theorem wallCapPhase_scale_pos : 0 < R.p + 3 / 4 := by
  linarith only [R.p_mem.1, R.D_bracket.2]

theorem wallCapPhase_zero : R.wallCapPhase 0 = -3 / 4 := by simp [wallCapPhase]

theorem wallCapPhase_one : R.wallCapPhase 1 = R.p := by
  rw [wallCapPhase]
  ring

theorem wallCapPhase_normalize (θ : ℝ) :
    R.wallCapPhase ((θ + 3 / 4) / (R.p + 3 / 4)) = θ := by
  rw [wallCapPhase, mul_div_cancel₀ _ R.wallCapPhase_scale_pos.ne']
  ring

theorem strictMono_wallCapPhase : StrictMono R.wallCapPhase :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h R.wallCapPhase_scale_pos) _

theorem wallCapPhase_image_Icc (a b : ℝ) :
    R.wallCapPhase '' Icc a b = Icc (R.wallCapPhase a) (R.wallCapPhase b) :=
  (continuous_const.add (continuous_const.mul continuous_id')).image_Icc_of_strictMono
    R.strictMono_wallCapPhase

theorem wallCapPhase_image_unit : R.wallCapPhase '' Icc 0 1 = Icc (-3 / 4) R.p := by
  rw [R.wallCapPhase_image_Icc, R.wallCapPhase_zero, R.wallCapPhase_one]

def wallCapContact : Set (ℝ × ℝ) :=
  Prod.map R.wallCapPhase R.wallCapPhase '' contactRect

theorem wallCapPhase_mem_contact_iff {x y : ℝ} :
    (R.wallCapPhase x, R.wallCapPhase y) ∈ R.wallCapContact ↔ (x, y) ∈ contactRect :=
  (R.strictMono_wallCapPhase.injective.prodMap R.strictMono_wallCapPhase.injective).mem_set_image
    (a := (x, y))

theorem wallCapContact_eq :
    R.wallCapContact = Icc (R.wallCapPhase xLo) R.p ×ˢ
      Icc (R.wallCapPhase yLo) (R.wallCapPhase yHi) := by
  rw [wallCapContact, contactRect, prodMap_image_prod, R.wallCapPhase_image_Icc,
    R.wallCapPhase_image_Icc, R.wallCapPhase_one]

theorem wallCapContact_y_mem : (R.q + 3 / 4) / (R.p + 3 / 4) ∈ Ioo yLo yHi := by
  rw [mem_Ioo, lt_div_iff₀ R.wallCapPhase_scale_pos, div_lt_iff₀ R.wallCapPhase_scale_pos]
  unfold yLo yHi q ODE.q
  constructor <;> linarith only [abs_le.mp R.box.2.2.1, abs_le.mp R.box.2.2.2.1,
    abs_le.mp R.box.2.2.2.2]

theorem wallCapContact_star : (R.p, R.q) ∈ R.wallCapContact := by
  have hx : (1 : ℝ) ∈ Icc xLo 1 := by norm_num [xLo]
  have h := R.wallCapPhase_mem_contact_iff.mpr
    (mk_mem_prod hx (Ioo_subset_Icc_self R.wallCapContact_y_mem))
  rwa [R.wallCapPhase_one, R.wallCapPhase_normalize] at h

theorem wallCapContact_bounds (hz : (θ, ξ) ∈ R.wallCapContact) :
    θ ∈ Icc (-R.D) R.p ∧ ξ ∈ Icc (-R.D) R.p ∧ -θ - ξ ∈ Ioc 0 1.1 := by
  simp only [R.wallCapContact_eq, mem_prod, mem_Icc, wallCapPhase, xLo, yLo, yHi] at hz
  refine ⟨⟨?_, hz.1.2⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [hz, abs_le.mp R.box.2.2.1, R.D_bracket.1]

theorem convex_wallCapContact : Convex ℝ R.wallCapContact := by
  rw [R.wallCapContact_eq]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem wallCapContact_segment (hz : (θ, ξ) ∈ R.wallCapContact) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (R.p + r * (θ - R.p), R.q + r * (ξ - R.q)) ∈ R.wallCapContact :=
  R.convex_wallCapContact.add_smul_sub_mem R.wallCapContact_star hz hr

def wallCapDet (θ ξ : ℝ) : ℝ :=
  R.wallCapThetaTheta θ ξ * R.wallCapXiXi θ ξ - R.wallCapThetaXi θ ξ ^ 2

theorem wallCapQuadratic_neg_of_minors (h₁₁ : R.wallCapThetaTheta θ ξ < 0)
    (hd : 0 < R.wallCapDet θ ξ) (hv : u ≠ 0 ∨ v ≠ 0) :
    R.wallCapQuadratic θ ξ u v < 0 := by
  apply neg_of_mul_pos_right _ h₁₁.le
  calc
    0 < (R.wallCapThetaTheta θ ξ * u + R.wallCapThetaXi θ ξ * v) ^ 2 +
        R.wallCapDet θ ξ * v ^ 2 := by
      by_cases h : v = 0
      · have hu := hv.resolve_right (not_not.mpr h)
        simpa [h] using sq_pos_iff.mpr (mul_ne_zero h₁₁.ne hu)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_iff.mpr h))
    _ = _ := by rw [wallCapDet, wallCapQuadratic]; ring

variable (h₁₁ : ∀ θ ξ, (θ, ξ) ∈ R.wallCapContact → R.wallCapThetaTheta θ ξ < 0)
  (hdet : ∀ θ ξ, (θ, ξ) ∈ R.wallCapContact → 0 < R.wallCapDet θ ξ)
include h₁₁ hdet

theorem strictAntiOn_wallCap_segment (hz : (θ, ξ) ∈ R.wallCapContact)
    (hne : (θ, ξ) ≠ (R.p, R.q)) :
    StrictAntiOn (fun r => R.wallCap (R.p + r * (θ - R.p)) (R.q + r * (ξ - R.q)))
      (Icc 0 1) := by
  let u := θ - R.p
  let v := ξ - R.q
  have hv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have hd (r : ℝ) (hr : r ∈ Icc 0 1) :=
    let h := R.wallCapContact_bounds (R.wallCapContact_segment hz hr)
    R.hasDerivAt_wallCap_affine h.1 h.2.1 h.2.2
  have hs : StrictAntiOn (fun r => R.wallCapSlope (R.p + r * u) (R.q + r * v) u v)
      (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr => (hd r hr).2.continuousAt.continuousWithinAt) ?_
    intro r hr
    have hm := R.wallCapContact_segment hz (interior_subset hr)
    rw [(hd r (interior_subset hr)).2.deriv]
    exact R.wallCapQuadratic_neg_of_minors (h₁₁ _ _ hm) (hdet _ _ hm) hv
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr => (hd r hr).1.continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  have hm := Ioo_subset_Icc_self hr
  rw [(hd r hm).1.deriv]
  simpa only [zero_mul, add_zero, R.wallCapSlope_star] using
    hs (left_mem_Icc.mpr zero_le_one) hm hr.1

theorem wallCap_neg_of_mem_contact (hz : (θ, ξ) ∈ R.wallCapContact)
    (hne : (θ, ξ) ≠ (R.p, R.q)) : R.wallCap θ ξ < 0 := by
  have hs := R.strictAntiOn_wallCap_segment h₁₁ hdet hz hne
  simpa only [one_mul, add_sub_cancel, zero_mul, add_zero, R.wallCap_star] using
    hs (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem wallCap_nonpos_on_contact (hz : (θ, ξ) ∈ R.wallCapContact) : R.wallCap θ ξ ≤ 0 := by
  by_cases he : (θ, ξ) = (R.p, R.q)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact R.wallCap_star.le
  · exact (R.wallCap_neg_of_mem_contact h₁₁ hdet hz he).le

end ODERootData

end DelaunayDirect
