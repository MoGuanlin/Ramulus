module

public import DelaunayDirect.NumericInterface.ODERootData
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODE

def Gw (U z w : ℝ) : ℝ :=
  (-2 * w * (1 - U * (w * cos z + sin z)) - (1 - w ^ 2) * U * cos z -
    G U z w * (4 * w - U * (3 * cos z - 2 * w * sin z))) / denom U z w

theorem hasDerivAt_denom_w (U z w : ℝ) :
    HasDerivAt (denom U z) (4 * w - U * (3 * cos z - 2 * w * sin z)) w := by
  have hw := hasDerivAt_id' w
  have hv := (hw.fun_pow 2).const_sub 1
  have h := (((hw.const_mul 3).mul_const (cos z)).fun_add (hv.mul_const (sin z))).const_mul U
  refine ((((hw.fun_pow 2).const_mul 2).const_add 1).fun_sub h).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

variable {U a b z w l u x y m M : ℝ}

theorem hasDerivAt_G_w (hd : denom U z w ≠ 0) : HasDerivAt (G U z) (Gw U z w) w := by
  have hw := hasDerivAt_id' w
  have hv := (hw.fun_pow 2).const_sub 1
  have hb := (((hw.mul_const (cos z)).add_const (sin z)).const_mul U).const_sub 1
  refine ((hv.fun_mul hb).fun_div (hasDerivAt_denom_w U z w) hd).congr_deriv ?_
  simp only [Gw, G, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem exists_G_sub_eq (hd : ∀ w ∈ Icc l u, denom U z w ≠ 0)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    ∃ w ∈ segment ℝ y x, G U z x - G U z y = Gw U z w * (x - y) := by
  obtain ⟨w, hw, he⟩ := domain_mvt
    (fun v hv => (hasDerivAt_G_w (hd v hv)).hasFDerivAt.hasFDerivWithinAt)
    (convex_Icc _ _) hy hx
  exact ⟨w, hw, he.trans (mul_comm _ _)⟩

private theorem abs_bounds_of_rate {d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, ∃ k ∈ Icc m M, HasDerivWithinAt d (k * d t) (Icc a b) t)
    (hz : z ∈ Icc a b) :
    exp (m * (z - a)) * |d a| ≤ |d z| ∧ |d z| ≤ exp (M * (z - a)) * |d a| := by
  choose! k hk hder using hd
  let W (r t : ℝ) := (exp (-(r * (t - a))) * d t) ^ 2
  have hW (r t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (W r) (2 * (k t - r) * W r t) (Icc a b) t := by
    have he := (((hasDerivAt_id' t).sub_const a).const_mul r).fun_neg.exp
    refine ((he.hasDerivWithinAt.fun_mul (hder t ht)).fun_pow 2).congr_deriv ?_
    simp only [W, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc (r : ℝ) : ContinuousOn (W r) (Icc a b) := fun t ht => (hW r t ht).continuousWithinAt
  have hi (r t : ℝ) (ht : t ∈ interior (Icc a b)) :=
    (hW r t (interior_subset ht)).mono interior_subset
  have hlo : MonotoneOn (W m) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc m) (hi m) ?_
    intro t ht
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hk t (interior_subset ht)).1))
      (sq_nonneg _)
  have hhi : AntitoneOn (W M) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc M) (hi M) ?_
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr (hk t (interior_subset ht)).2))
      (sq_nonneg _)
  have ha := left_mem_Icc.mpr (hz.1.trans hz.2)
  have h := And.intro (hlo ha hz hz.1) (hhi ha hz hz.1)
  simp only [W, sub_self, mul_zero, neg_zero, exp_zero, one_mul, sq_le_sq, abs_mul, abs_exp] at h
  simpa only [exp_neg, le_inv_mul_iff₀ (exp_pos _), inv_mul_le_iff₀ (exp_pos _)] using h

variable {X Y : ℝ → ℝ}
  (hX : IsIntegralCurveOn X (G U) (Icc a b)) (hY : IsIntegralCurveOn Y (G U) (Icc a b))
  (hx : MapsTo X (Icc a b) (Icc l u)) (hy : MapsTo Y (Icc a b) (Icc l u))
  (hd : ∀ t ∈ Icc a b, ∀ w ∈ Icc l u, denom U t w ≠ 0)
  (hb : ∀ t ∈ Icc a b, ∀ w ∈ Icc l u, Gw U t w ∈ Icc m M)
include hX hY hx hy hd hb

theorem exists_flow_sub_deriv (hz : z ∈ Icc a b) :
    ∃ k ∈ Icc m M, HasDerivWithinAt (fun t => X t - Y t) (k * (X z - Y z)) (Icc a b) z := by
  obtain ⟨w, hw, he⟩ := exists_G_sub_eq (hd z hz) (hx hz) (hy hz)
  exact ⟨Gw U z w, hb z hz w ((convex_Icc _ _).segment_subset (hy hz) (hx hz) hw),
    ((hX z hz).fun_sub (hY z hz)).congr_deriv he⟩

theorem flow_abs_sub_bounds (hz : z ∈ Icc a b) :
    exp (m * (z - a)) * |X a - Y a| ≤ |X z - Y z| ∧
      |X z - Y z| ≤ exp (M * (z - a)) * |X a - Y a| :=
  abs_bounds_of_rate (d := fun t => X t - Y t) (b := b)
    (fun _ ht => exists_flow_sub_deriv hX hY hx hy hd hb ht) hz

theorem flow_midpoint_error {lo hi : ℝ} (h₀ : X a ∈ Icc lo hi) (hmid : Y a = (lo + hi) / 2)
    (hz : z ∈ Icc a b) :
    |X z - Y z| ≤ exp (M * (z - a)) * ((hi - lo) / 2) := by
  refine (flow_abs_sub_bounds hX hY hx hy hd hb hz).2.trans
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [hmid, abs_le]
  constructor <;> linarith only [h₀.1, h₀.2]

end ODE

namespace ODERootData

variable (R : ODERootData)

theorem isIntegralCurveOn_sigma : IsIntegralCurveOn R.sigma (ODE.G R.U_star) (Icc (-R.D) R.p) :=
  fun z hz => (R.ode z hz).hasDerivWithinAt

theorem sigma_mem_of_midpoint {a b l u m M lo hi δ v₁ v₂ : ℝ} {Y : ℝ → ℝ}
    (hs : Icc a b ⊆ Icc (-R.D) R.p) (hY : IsIntegralCurveOn Y (ODE.G R.U_star) (Icc a b))
    (hx : MapsTo R.sigma (Icc a b) (Icc l u)) (hy : MapsTo Y (Icc a b) (Icc l u))
    (hd : ∀ t ∈ Icc a b, ∀ w ∈ Icc l u, ODE.denom R.U_star t w ≠ 0)
    (hb : ∀ t ∈ Icc a b, ∀ w ∈ Icc l u, ODE.Gw R.U_star t w ∈ Icc m M)
    (h₀ : R.sigma a ∈ Icc lo hi) (hmid : Y a = (lo + hi) / 2)
    (hδ : δ ∈ Icc 0 (b - a)) (hv : Y (a + δ) ∈ Icc v₁ v₂) :
    R.sigma (a + δ) ∈ Icc (v₁ - exp (M * δ) * ((hi - lo) / 2))
      (v₂ + exp (M * δ) * ((hi - lo) / 2)) := by
  have hz : a + δ ∈ Icc a b := ⟨le_add_of_nonneg_right hδ.1, by linarith only [hδ.2]⟩
  have he := ODE.flow_midpoint_error (R.isIntegralCurveOn_sigma.mono hs) hY hx hy hd hb h₀ hmid hz
  rw [add_sub_cancel_left, abs_le] at he
  constructor <;> linarith only [he.1, he.2, hv.1, hv.2]

end ODERootData

end DelaunayDirect
