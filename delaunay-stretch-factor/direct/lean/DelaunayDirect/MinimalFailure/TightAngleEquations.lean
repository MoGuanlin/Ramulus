import DelaunayDirect.MinimalFailure.AngleEquations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations SuffixPrices AngleEquations Filter
open JumpPropagation (decrease)
open scoped Topology
noncomputable section

namespace TightGuard

variable {x y b c : ℝ}

structure Active (x y b c : ℝ) : Prop where
  left : x ∈ Set.Ioo 0 π
  right : y ∈ Set.Ioo 0 π
  bound_left : |b| ≤ 1
  bound_right : |c| ≤ 1
  eq : x - b * sin x = y - c * sin y

theorem Active.inward (h : Active x y b c) {a d : ℝ} (ha : 0 ≤ a) (hd : d ≤ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      y + t * d - c * sin (y + t * d) ≤ x + t * a - b * sin (x + t * a) := by
  have near {w : ℝ} (hw : w ∈ Set.Ioo 0 π) (v : ℝ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), w + t * v ∈ Set.Ioo 0 π := by
    have lim : Tendsto (fun t => w + t * v) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa only [zero_mul, add_zero] using
        ((hasDerivAt_mul_const (x := (0 : ℝ)) v).const_add w).continuousAt.tendsto
    exact lim (Ioo_mem_nhds hw.1 hw.2)
  filter_upwards [near h.left a, near h.right d, eventually_mem_nhdsWithin] with t hx hy ht
  have ht' : 0 ≤ t := le_of_lt ht
  calc
    _ ≤ y - c * sin y := (angle_strictMonoOn h.bound_right).monotoneOn hy h.right
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht' hd))
    _ = x - b * sin x := h.eq.symm
    _ ≤ _ := (angle_strictMonoOn h.bound_left).monotoneOn h.left hx
      (le_add_of_nonneg_right (mul_nonneg ht' ha))

theorem level_motion (hx : x ∈ Set.Ioo 0 π) (hb : |b| ≤ 1) (v : ℝ) :
    ∃ A : Motion x, A.speed = v ∧ ∀ᶠ t in 𝓝 0,
      A.val t - b * sin (A.val t) = x - b * sin x + t * ((1 - b * cos x) * v) := by
  let f := fun r : ℝ => r - b * sin r
  let k := 1 - b * cos x
  have hf : HasStrictDerivAt f k x :=
    (hasStrictDerivAt_id x).sub ((hasStrictDerivAt_sin x).const_mul b)
  have hk : k ≠ 0 := (angle_deriv_pos hb hx).ne'
  let g := hf.localInverse f k x hk
  let m : Motion (f x) := .line (k * v)
  have h0 : (g ∘ m.val) 0 = x := by
    rw [Function.comp_apply, m.at_zero]
    exact (hf.eventually_left_inverse hk).self_of_nhds
  have hd : HasDerivAt (g ∘ m.val) v 0 :=
    ((hf.to_localInverse hk).hasDerivAt.comp_of_eq 0 m.hasDeriv m.at_zero.symm).congr_deriv
      (inv_mul_cancel_left₀ hk v)
  refine ⟨⟨g ∘ m.val, v, h0, hd⟩, rfl, ?_⟩
  have lim := m.hasDeriv.continuousAt.tendsto
  rw [m.at_zero] at lim
  exact lim.eventually (hf.eventually_right_inverse hk)

theorem Active.equality_curve (h : Active x y b c) :
    ∃ (A : Motion x) (B : Motion y), A.speed = 1 - c * cos y ∧ B.speed = 1 - b * cos x ∧
      ∀ᶠ t in 𝓝 0, A.val t - b * sin (A.val t) = B.val t - c * sin (B.val t) := by
  obtain ⟨A, ha, hA⟩ := level_motion h.left h.bound_left (1 - c * cos y)
  obtain ⟨B, hb, hB⟩ := level_motion h.right h.bound_right (1 - b * cos x)
  refine ⟨A, B, ha, hb, ?_⟩
  filter_upwards [hA, hB] with t ht hu
  rw [ht, hu, h.eq, mul_comm (1 - b * cos x)]

end TightGuard

namespace ProjectedMaximum

variable {V ε : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true) (sign : ε = 1 ∨ ε = -1) (tight : (base p u).inc i = ε * decrease u i)
include h hV hi sign tight

theorem tight_active :
    let v := base p u
    TightGuard.Active (v.t i.castSucc) (v.t i.succ) (ε * v.ratio i.castSucc)
      (ε * v.ratio i.succ) := by
  intro v
  obtain ⟨hs, hr, _⟩ := h.tight_interior hi sign tight
  have bound (j) : |ε * v.ratio j| ≤ 1 := by
    rw [abs_mul, (abs_eq zero_le_one).mpr sign, one_mul]
    exact h.base_allowed.bound j
  exact ⟨⟨hs.2.2.1, hs.2.2.2.1⟩, ⟨hr.2.2.1, hr.2.2.2.1⟩, bound _, bound _,
    (h.tight_eq_nineteen hV hi sign tight).1⟩

theorem tight_angle_admissible (A : Motion ((base p u).t i.castSucc))
    (B : Motion ((base p u).t i.succ)) {L : Filter ℝ} (hL : L ≤ 𝓝 0)
    (active : ∀ᶠ t in L,
      B.val t - ε * (base p u).ratio i.succ * sin (B.val t) ≤
        A.val t - ε * (base p u).ratio i.castSucc * sin (A.val t)) :
    ∀ᶠ t in L, (h.angleCurve hV hi A B).admissible t := by
  let c := h.angleCurve hV hi A B
  obtain ⟨left, right⟩ := h.tight_internal hi sign tight
  have opp : -(c.A 0 - c.B 0) < ε * c.q 0 := by
    have e : ε * ε = 1 := by rcases sign with rfl | rfl <;> norm_num
    rw [c.A0, c.B0, c.q0, tight, ← mul_assoc, e, one_mul]
    exact neg_lt_self (sub_pos.mpr (h.tight_interior hi sign tight).2.2)
  have hc : ContinuousAt (fun t => ε * c.q t) 0 := continuousAt_const.mul c.hq.continuousAt
  have near := (c.hA.fun_sub c.hB).continuousAt.neg.eventually_lt hc opp
  filter_upwards [near.filter_mono hL, active] with t ht ha
  refine ⟨fun e => (left e).elim, fun e => (right e).elim, ?_⟩
  change |c.q t| ≤ c.A t - c.B t
  rw [← one_mul |c.q t|, ← (abs_eq zero_le_one).mpr sign, ← abs_mul]
  refine abs_le.mpr ⟨ht.le, ?_⟩
  dsimp only [c, angleCurve]
  linear_combination ha

theorem tight_partials :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    F V δ (atCut V δ p u i.castSucc) s ≤ 0 ∧ 0 ≤ JB V δ (atCut V δ p u i.succ) s r := by
  intro δ s r
  have inward (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) :
      F V δ (atCut V δ p u i.castSucc) s * a + JB V δ (atCut V δ p u i.succ) s r * b ≤ 0 := by
    have ok := h.tight_angle_admissible hV hi sign tight (.line a) (.line b)
      nhdsWithin_le_nhds ((h.tight_active hV hi sign tight).inward ha hb)
    exact (h.angle_differential hV hi (.line a) (.line b) δ).symm.trans_le
      (h.face_nonpos hV hi _ (h.angle_gain_deriv hV hi _ _) ok)
  constructor
  · simpa only [mul_one, mul_zero, add_zero] using inward 1 0 zero_le_one le_rfl
  · simpa only [mul_zero, zero_add, mul_neg_one, neg_nonpos] using
      inward 0 (-1) le_rfl (neg_nonpos.mpr zero_le_one)

theorem tight_tangent :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    F V δ (atCut V δ p u i.castSucc) s * (1 - ε * z r * cos r.t) +
      JB V δ (atCut V δ p u i.succ) s r * (1 - ε * z s * cos s.t) = 0 := by
  obtain ⟨A, B, ha, hb, eq⟩ := (h.tight_active hV hi sign tight).equality_curve
  have ok := h.tight_angle_admissible hV hi sign tight A B le_rfl (eq.mono fun _ e => e.ge)
  have stat := h.angle_stationary hV hi A B ok
  rw [ha, hb] at stat
  exact stat

theorem tight_angle_equations :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    let P := atCut V δ p u i.castSucc
    i.castSucc ≠ 0 ∧ i.succ ≠ Fin.last p.length ∧ F V δ P s ≤ 0 ∧ 0 ≤ G V δ P s r ∧
      (1 - ε * z r * cos r.t) * sin r.t * F V δ P s +
        (1 - ε * z s * cos s.t) * G V δ P s r = 0 := by
  intro δ s r P
  obtain ⟨left, right⟩ := h.tight_internal hi sign tight
  obtain ⟨hf, hj⟩ := h.tight_partials hV hi sign tight
  have pos : 0 < sin r.t := sin_pos_of_mem_Ioo (h.tight_active hV hi sign tight).right
  rw [← h.sin_mul_JB_at hV hi]
  refine ⟨left, right, hf, mul_nonneg pos.le hj, ?_⟩
  linear_combination sin r.t * h.tight_tangent hV hi sign tight

end ProjectedMaximum

end
end DelaunayDirect.MinimalFailure
