module

public import DelaunayDirect.WeakPrice.Repair.AveragingOverlap
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set
open scoped ENNReal

variable {l : Level} {f : Reading} {p : ℝ}

theorem Input.dist_tiltedP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    {X Y : Triple} (hX : X ∈ l.programBox) (hY : Y ∈ l.programBox) :
    dist (onTriple (l.tiltedP f) X) (onTriple (l.tiltedP f) Y) ≤ 3 * l.B * dist X Y := by
  have line (g : ℝ → ℝ) {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hd : dist x y ≤ dist X Y)
      (hg : ∀ z ∈ Icc a b, DifferentiableAt ℝ g z ∧ |deriv g z| ≤ l.B) :
      dist (g x) (g y) ≤ l.B * dist X Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd l.B_pos.le)
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (fun z hz => (hg z hz).1)
      (fun z hz => (Real.norm_eq_abs _).trans_le (hg z hz).2) hy hx
  have hw := line (fun W => l.tiltedP f W X.2.1 X.2.2) hX.1 hY.1 (le_max_left _ _) (by
    intro W hW
    have h : (W, X.2) ∈ l.programBox := ⟨hW, hX.2⟩
    exact ⟨(hf.hasJet_tiltedP l h).first.differentiableAt, (hf.tiltedP_partial_bounds l hA h).1⟩)
  have hk := line (fun k => l.tiltedP f Y.1 k X.2.2) hX.2.1 hY.2.1
    ((le_max_left _ _).trans (le_max_right _ _)) (by
      intro k hk
      have h : (Y.1, k, X.2.2) ∈ l.programBox := ⟨hY.1, hk, hX.2.2⟩
      exact ⟨(hf.hasJet_tiltedP l h).second.differentiableAt,
        (hf.tiltedP_partial_bounds l hA h).2.2.1⟩)
  have hu := line (l.tiltedP f Y.1 Y.2.1) hX.2.2 hY.2.2
    ((le_max_right _ _).trans (le_max_right _ _)) (by
      intro U hU
      have h : (Y.1, Y.2.1, U) ∈ l.programBox := ⟨hY.1, hY.2.1, hU⟩
      exact ⟨(hf.hasJet_tiltedP l h).third.differentiableAt,
        (hf.tiltedP_partial_bounds l hA h).2.2.2⟩)
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hw hk) hu).trans_eq (by ring))

theorem Input.tiltedNodal_vertex_deviation (hf : Input f p)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    (i : Cell l) (a : Bool × Bool × Bool) :
    |l.tiltedNodal f (cellVertex i a) - (jetAt (l.tiltedP f) (center i)).val| ≤
      3 * l.B * l.h := by
  have hd := dist_center_le_of_mem_cellBox (nodePoint_cellVertex_mem i a)
  rw [← Real.dist_eq]
  exact (hf.dist_tiltedP_le l hA (nodePoint_mem_programBox _) (center_mem_programBox i)).trans
    (mul_le_mul_of_nonneg_left (hd.trans (half_le_self l.h_pos.le))
      (mul_nonneg (by norm_num) l.B_pos.le))

theorem Level.sample_errors_le (l : Level) :
    let δ := 20 * l.B * (l.h / l.α + l.θ)
    3 * l.B * l.h ≤ δ ∧ (20 / l.s ^ 2) * (12 * l.h / l.α + 8 * l.θ) ≤ δ := by
  have hB := l.B_pos
  have hθ := l.θ_pos
  have hh := le_div_self l.h_pos.le l.α_pos l.α_lt_one.le
  have hq := l.h_pos.trans_le hh
  have hK : 20 / l.s ^ 2 ≤ l.B := by
    rw [l.gradientFactor_eq]
    exact mul_le_of_le_one_left hB.le (by linarith only [l.ε_le])
  dsimp only
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hB.le)
      (hh.trans (le_add_of_nonneg_right hθ.le)) l.h_pos.le (by positivity)
  · rw [mul_div_assoc, mul_comm 20 l.B, mul_assoc l.B]
    exact mul_le_mul hK (by linarith only [hq, hθ]) (by positivity) hB.le

theorem Input.dist_tiltedNodal_sample_le (hf : Input f p)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    dist (jetAt (l.tiltedP f) (center i)).entries (sample (l.tiltedNodal f) i a b e g).entries ≤
      20 * l.B * (l.h / l.α + l.θ) := by
  obtain ⟨X, hX, Y, hY, Z, hZ, hw, hk, hu⟩ := hf.tiltedNodal_sample_partials i a b e g
  obtain ⟨hv, hd⟩ := l.sample_errors_le
  rw [dist_comm, Jet.dist_entries_le_iff, sample_val, hw, hk, hu]
  exact ⟨(hf.tiltedNodal_vertex_deviation hA i a).trans hv,
    (hf.tiltedP_partial_variation_of_mem_cellBox hA hX).1.trans hd,
    (hf.tiltedP_partial_variation_of_mem_cellBox hA hY).2.1.trans hd,
    (hf.tiltedP_partial_variation_of_mem_cellBox hA hZ).2.2.trans hd⟩

namespace Level

def recoverySlack (l : Level) : ℝ :=
  8 * l.θ + 120 * l.B * l.α + l.ρ / 50 + 400 * l.B * (l.h / l.α + l.θ) + 50 * l.B * l.h

theorem recovery_cost_eq (l : Level) :
    l.B * (l.α + l.h / l.α + l.θ) = (l.ε ^ 3 + l.ε ^ 9 + l.ε ^ 419) * l.ρ := by
  rw [h, α, l.θ_eq_ε_pow, ρ, B, div_eq_mul_inv,
    ← pow_sub₀ _ l.ε_pos.ne' (by decide : 21 ≤ 48), inv_mul_eq_div,
    div_eq_iff (pow_ne_zero _ l.ε_pos.ne')]
  ring

theorem recovery_cost_lt (l : Level) :
    1000 * l.B * (l.α + l.h / l.α + l.θ) < l.ρ / 10 := by
  have he (n : ℕ) (hn : n ≠ 0) : l.ε ^ n ≤ l.ε :=
    pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half]) hn
  have h : 1000 * (l.ε ^ 3 + l.ε ^ 9 + l.ε ^ 419) < 1 / 10 := by
    linarith only [he 3 (by decide), he 9 (by decide), he 419 (by decide), l.ε_le]
  rw [mul_assoc, l.recovery_cost_eq, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right h l.ρ_pos).trans_eq (by ring)

theorem recoverySlack_lt (l : Level) : l.recoverySlack < l.ρ := by
  calc
    _ ≤ l.ρ / 50 + 1000 * l.B * (l.α + l.h / l.α + l.θ) := by
      have hθ := le_mul_of_one_le_left l.θ_pos.le
        (show 1 ≤ l.B by linarith only [l.twenty_lt_half_B])
      have hh := mul_le_mul_of_nonneg_left (le_div_self l.h_pos.le l.α_pos l.α_lt_one.le) l.B_pos.le
      unfold recoverySlack
      linarith only [hθ, l.θ_pos, hh, mul_pos l.B_pos l.h_pos, mul_pos l.B_pos l.α_pos]
    _ < _ := by linarith only [l.recovery_cost_lt, l.ρ_pos]

end Level

theorem Rounding.rowDomain (R : Rounding l) (i : Cell l) :
    RowDomain (center i).1 (center i).2.1 (R.rhat i) := by
  have h := l.rowDomain_of_mem_programBox (center_mem_programBox i)
  exact ⟨h.angle, h.label, R.bound i⟩

theorem Rounding.dist_rowCoefficients_le (R : Rounding l) (i : Cell l) :
    dist ((center i).1, (center i).2.1, Real.tanh (center i).2.2)
      ((center i).1, (center i).2.1, R.rhat i) ≤ l.h := by
  rw [dist_prod_same_left, dist_prod_same_left, dist_comm, Real.dist_eq]
  exact R.close i

theorem upperUnit_of_abs_le_one {q : ℝ} (hq : |q| ≤ 1) : UpperUnit (l₁ q) (l₂ q) := by
  refine ⟨div_nonneg (sub_nonneg.mpr ?_) (by positivity), x_sq_add_c_sq q⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hq

theorem Input.tiltedNodal_sample_rows (hf : Input f p) (R : Rounding l)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) {τ m n : ℝ}
    (hτ : IsSign τ) (hmn : UpperUnit m n) :
    let J := sample (l.tiltedNodal f) i a b e g
    (-l.recoverySlack ≤ G τ (R.rhat i) J) ∧
      m * x (center i).1 * v (center i).2.1 (R.rhat i) J +
        n * C τ (center i).1 (center i).2.1 (R.rhat i) J ≤
        x (center i).1 * p + l.recoverySlack := by
  have hX := center_mem_programBox i
  apply (extendedRows_le_iff hX.1.2).mp
  exact (l.rowDomain_of_mem_programBox hX).rows_le_of_change (R.rowDomain i) hτ
    hf.abs_price_le_two hmn (hf.size_jetAt_tiltedP_le l hA hX) (R.dist_rowCoefficients_le i)
    (hf.dist_tiltedNodal_sample_le hA i a b e g) (dist_self _).le
    (hf.extendedRows_tiltedP_le l hA hX hτ hmn) (by
      unfold Level.recoverySlack
      apply le_of_eq
      ring)

theorem Input.tiltedNodal_cellTests (hf : Input f p) (R : Rounding l)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    CellTests l p (center i).1 (center i).2.1 (R.rhat i) (sample (l.tiltedNodal f) i a b e g) := by
  obtain ⟨hw, hneg, hk, hu⟩ := hf.tiltedNodal_sample_slopes l hA i a b e g
  refine ⟨hw, hneg, hk, hu, fun τ hτ => ?_⟩
  have rows {m n : ℝ} (hmn : UpperUnit m n) := hf.tiltedNodal_sample_rows R hA i a b e g hτ hmn
  have h₀ : UpperUnit 0 1 := by norm_num [UpperUnit]
  exact ⟨(neg_le_neg l.recoverySlack_lt.le).trans (rows h₀).1, fun _ hq =>
    (rows (upperUnit_of_abs_le_one hq.1)).2.trans (add_le_add le_rfl l.recoverySlack_lt.le)⟩

theorem Input.feasible_tiltedNodal (hf : Input f p) (R : Rounding l)
    (hp : p ∈ Icc (3/2) (8/5)) (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) :
    Feasible R (l.tiltedNodal f) p :=
  ⟨hp, hf.tiltedNodal_bound l, hf.tiltedNodal_reverse l, l.tiltedNodal_odd f,
    hf.tiltedNodal_cellTests R hA⟩

theorem WeakReading.feasible_tiltedNodal (hf : WeakReading f p) (R : Rounding l)
    (hp : p ∈ Icc (3/2) (8/5)) : Feasible R (l.tiltedNodal f) p :=
  hf.1.feasible_tiltedNodal R hp (hf.A_zero.trans_le bot_le)

end DelaunayDirect.WeakPrice.Repair
