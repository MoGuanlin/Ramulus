import DelaunayDirect.StripConstruction.BalancedFanAndPair
import DelaunayDirect.StripConstruction.SwitchKnotBound

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter Topology DirectModel

def ActiveEdge.potential (e : ActiveEdge) (C : ℝ) (V : ℝ → ℝ) : ℝ :=
  e.L - C * x e.A + e.D * V e.r

namespace Fan

theorem initial_potential {n : ℕ} (F : Fan n) (C : ℝ) (V : ℝ → ℝ) :
    F.initial.potential C V = F.initial.D * (1 - C * sin F.b + V (π / 2 - F.b)) := by
  rw [ActiveEdge.potential, F.initial_x]
  change F.initial.D - _ + F.initial.D * V (π / 2 - F.b) = _
  ring

theorem potential_at_root {a C : ℝ} {V : ℝ → ℝ} (hV : IsRegularODE a C domR V) :
    1 - C * sin a + V (π / 2 - a) = 0 := by
  have hv := hV.1
  rw [r0_of, P_pi2, cos_pi_div_two_sub] at hv
  rw [hv]
  ring

theorem eventually_initial_potential {a C : ℝ} {V : ℝ → ℝ}
    (ha : IsCosineRoot a) (hV : IsRegularODE a C domR V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Fan n, |F.initial.potential C V| < ε := by
  have hr : r0_of a ∈ interior domR := by
    rw [r0_of, P_pi2, domR, interior_Icc]
    constructor <;> linarith [ha.1, ha.2.1, pi_gt_d2, pi_lt_d2]
  have hv := ((hV.2 _ (interior_subset hr)).2.hasDerivAt
    (mem_interior_iff_mem_nhds.mp hr)).continuousAt
  let f (b : ℝ) := 2 * cos b * (1 - C * sin b + V (π / 2 - b))
  have hf : ContinuousAt f a := by
    have hc : ContinuousAt (fun b => V (π / 2 - b)) a :=
      hv.comp (continuousAt_const.sub continuousAt_id)
    unfold f
    fun_prop
  have hz : f a = 0 := by simp only [f, potential_at_root hV, mul_zero]
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  have ht : Tendsto (fun n : ℕ => (71 / 1000 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  filter_upwards [ht.eventually_lt_const hδ] with n hn F
  obtain ⟨hpos, herr⟩ := F.error ha
  have hdist : dist F.b a < δ := by
    rw [Real.dist_eq, abs_of_pos hpos]
    exact herr.trans hn
  rw [F.initial_potential]
  change |f F.b| < ε
  simpa only [Real.dist_eq, hz, sub_zero] using hd hdist

end Fan

namespace PairControl

def dAt (v t : ℝ) : ℝ := (sin v - sin t) / (sin v + sin t)

def lAt (v t : ℝ) : ℝ := sin t * (cos t / cos v - 1) / (sin v + sin t)

def drop (C : ℝ) (V : ℝ → ℝ) (μ v t : ℝ) : ℝ :=
  V (μ - t) - dAt v t * V (μ + t) - lAt v t * (1 + C * cos (μ + v))

theorem drop_eq (q : PairControl) (C : ℝ) (V : ℝ → ℝ) (μ : ℝ) :
    drop C V μ q.v q.t =
      V (μ - q.t) - q.d_p * V (μ + q.t) - q.l * (1 + C * cos (μ + q.v)) := rfl

end PairControl

namespace ActiveEdge

variable (e : ActiveEdge) (C : ℝ) (V : ℝ → ℝ)

theorem pair_potential (q : PairControl) :
    e.potential C V - (e.pair q).potential C V =
      e.D * PairControl.drop C V (e.r + q.t) q.v q.t := by
  rw [potential, potential, e.pair_x, q.drop_eq, add_sub_cancel_right,
    show e.r + q.t + q.t = e.r + 2 * q.t by ring]
  simp only [pair]
  ring

theorem exchange_potential (z : ActiveEdge) (hl : z.low = e.L)
    (hx : x z.A = x e.A + z.D * cos z.r) :
    e.potential C V - z.potential C V =
      e.D * (V e.r - z.D / e.D * G_of C V z.r) := by
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ e.pos.ne', potential, potential,
    sub_eq_iff_eq_add.mp hl, hx, G_of]
  ring

theorem switch_potential {m : ℕ} (w : SwitchRun m) (h : e.D + (w.finish e).D ≤ w.length e) :
    e.potential C V - (e.switch w h).potential C V =
      e.D * (V e.r - w.ratio e * G_of C V (π - e.r - w.b)) :=
  e.exchange_potential C V _ (e.switch_labels w h).2 (e.switch_x w h)

theorem switch_potential_pos {m : ℕ} (w : SwitchRun m) (h : e.D + (w.finish e).D ≤ w.length e)
    (hv : 0 < V e.r) (hm : 0 ≤ M_of C V e.r (π - e.r - w.b)) :
    0 < e.potential C V - (e.switch w h).potential C V := by
  rw [e.switch_potential]
  refine mul_pos e.pos (sub_pos.mpr ?_)
  rcases le_or_gt (G_of C V (π - e.r - w.b)) 0 with hg | hg
  · exact (mul_nonpos_of_nonneg_of_nonpos (w.ratio_bounds e h).1.le hg).trans_lt hv
  rw [M_of, sub_sub_cancel] at hm
  exact (mul_lt_mul_of_pos_right (w.ratio_lt_d_ratio e h) hg).trans_le (sub_nonneg.mp hm)

end ActiveEdge

end DelaunayDirect.StripConstruction
