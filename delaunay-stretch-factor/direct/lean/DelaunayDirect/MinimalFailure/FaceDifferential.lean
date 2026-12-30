import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceMoments

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Heights Variations SuffixPrices Filter
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {i j : Fin p.length}

namespace AngleVariation

structure Curve (u : Row p) (i : Fin p.length) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  q : ℝ → ℝ
  dA : ℝ
  dB : ℝ
  dq : ℝ
  A0 : A 0 = (base p u).t i.castSucc
  B0 : B 0 = (base p u).t i.succ
  q0 : q 0 = (base p u).inc i
  hA : HasDerivAt A dA 0
  hB : HasDerivAt B dB 0
  hq : HasDerivAt q dq 0

namespace Curve
variable (c : Curve u i)

def raw (t : ℝ) := (vary (base p u) i (c.A t) (c.B t) (c.q t)).raw u
def row (t : ℝ) := reconstruct p (c.raw t)

def gain (t : ℝ) : ℝ :=
  c.A t - c.B t - |c.q t + (base p u).ratio i.succ * sin (c.B t) -
    (base p u).ratio i.castSucc * sin (c.A t)|

def explicitPart (V δ dg : ℝ) : ℝ :=
  dg + Q V δ (u i.castSucc).2.1 * (-sin (c.A 0) * c.dA) -
    Q V δ (u i.succ).2.1 * (-sin (c.B 0) * c.dB)

def differential (V δ dg : ℝ) : ℝ :=
  c.explicitPart V δ dg - atCut V δ p u i.castSucc * (cos (c.A 0) * c.dA) +
    atCut V δ p u i.succ * (cos (c.B 0) * c.dB) -
    V * (decode (u i.castSucc)).2.h * c.dq

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem raw_zero : c.raw 0 = u := by rw [raw, c.A0, c.B0, c.q0, vary_self, h.raw_base]

theorem row_zero : c.row 0 = u := by rw [row, c.raw_zero h, h.heights_base]

theorem rates (hV : 159 / 100 ≤ V) (hi : p[i] = true) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let w := (u i.castSucc).1
    (∃ a, HasDerivAt (fun t => incoming (base p u) i (c.A t)) a 0 ∧
      a * total V δ ((moves p u).drop i.val) =
        -w * atCut V δ p u i.castSucc * (cos (c.A 0) * c.dA)) ∧
    (∃ b, HasDerivAt (fun t => outgoing (base p u) i (c.B t)) b 0 ∧
      b * total V δ ((moves p u).drop (i.val + 1)) =
        w * atCut V δ p u i.succ * (cos (c.B 0) * c.dB)) := by
  intro δ w
  obtain ⟨hs, hf⟩ := sines h i
  have hw := ((base p u).face u i hi).1
  rw [h.raw_base] at hw
  constructor
  · by_cases e : i.castSucc = 0
    · exact ⟨0, by simpa [incoming, e] using hasDerivAt_const (0 : ℝ) (1 : ℝ),
        by simp [e, (h.apex_prices_at δ).1]⟩
    have pos : 0 < sin (c.A 0) := c.A0.symm ▸ hs e
    refine ⟨-(cos (c.A 0) * c.dA) / sin (c.A 0), ?_, ?_⟩
    · simp only [incoming, ite_eq_right e, ← c.A0]
      apply ((hasDerivAt_const 0 _).fun_div c.hA.sin pos.ne').congr_deriv
      field_simp
      ring
    · have eq := h.width_mul_P_at hV i.castSucc
      simp only [Fin.val_castSucc, x, decode] at eq
      rw [← eq, c.A0]
      rw [c.A0] at pos
      simp only [base, w, δ] at pos ⊢
      field_simp
  · by_cases e : i.succ = Fin.last p.length
    · exact ⟨0, by simpa [outgoing, e] using hasDerivAt_const (0 : ℝ) (1 : ℝ),
        by simp [e, (h.apex_prices_at δ).2]⟩
    refine ⟨_, by simpa only [outgoing, ite_eq_right e, ← c.B0] using
      c.hB.sin.div_const (sin (c.B 0)), ?_⟩
    have eq := h.width_mul_P_at hV i.succ
    simp only [Fin.val_succ, x, decode, ← hw] at eq
    have pos := hf e
    rw [← eq, c.B0]
    simp only [base, w, δ] at pos ⊢
    field_simp

variable {a b dg θ : ℝ}
  (ha : HasDerivAt (fun t => incoming (base p u) i (c.A t)) a 0)
  (hb : HasDerivAt (fun t => outgoing (base p u) i (c.B t)) b 0)

include ha hb in
theorem velocities (hi : p[i] = true) :
    ∃ θ, ∀ k, HasDerivAt (fun t => (c.row t k).2.1) (velocity i θ c.dq k) 0 := by
  have hw (k) : DifferentiableAt ℝ (fun t => (c.raw t k).1) 0 := by
    simp only [raw, weight h hi, factor]
    split_ifs <;> first | exact differentiableAt_const _ |
      exact (ha.differentiableAt.fun_mul hb.differentiableAt).mul_const _ |
      exact ha.differentiableAt.mul_const _
  have ht (k) : DifferentiableAt ℝ (fun t => (c.raw t k).2.2.1) 0 := by
    simp only [raw, Input.raw, vary]
    split_ifs <;> first | exact differentiableAt_const _ |
      exact c.hA.differentiableAt | exact c.hB.differentiableAt
  have hd (k) : HasDerivAt (fun t => (c.raw t k).2.1) (if i.val < k.val then c.dq else 0) 0 := by
    simp only [raw, direction _ _ hi]
    split_ifs
    · exact (c.hq.sub_const _).const_add _
    · exact hasDerivAt_const _ _
  have hm {f : ℝ → ℝ} (hf : Differentiable ℝ f) :=
    moment_diff hw ht (fun k => (hd k).differentiableAt) hf
  have hx : 0 < X (start (c.raw 0)) (moves p (c.raw 0)) (finish (c.raw 0)) := by
    rw [c.raw_zero h]; exact h.rotation_base.1
  have hc := ((hm differentiable_cos).div (hm differentiable_sin) hx.ne').arctan.hasDerivAt
  exact ⟨_, fun k => ((hd k).fun_add hc).congr_deriv (add_comm ..)⟩

private theorem explicit_derivatives (hi : p[i] = true) (hj : p[j] = true)
    (hg : HasDerivAt c.gain dg 0) :
    HasDerivAt (fun t => faceGain (decode (c.row t j.castSucc)).2 (decode (c.row t j.succ)).2)
      (if j = i then dg else 0) 0 ∧
    HasDerivAt (fun t => cos (c.row t j.castSucc).2.2.1)
      (if j = i then -sin (c.A 0) * c.dA else 0) 0 ∧
    HasDerivAt (fun t => cos (c.row t j.succ).2.2.1)
      (if j = i then -sin (c.B 0) * c.dB else 0) 0 := by
  have angle (t k) : (c.row t k).2.2.1 =
      (vary (base p u) i (c.A t) (c.B t) (c.q t)).t k := rfl
  simp only [angle]
  simp only [row, (reconstruct_invariants _ j).2, raw]
  by_cases e : j = i
  · subst j
    simp only [ite_true, selected_gain _ _ hi, (angles ..).1, (angles ..).2]
    exact ⟨hg, c.hA.cos, c.hB.cos⟩
  · have eq (t) := other_angles (base p u) (c.A t) (c.B t) (c.q t) h.alternating_pattern hi hj e
    simp only [ite_eq_right e, (other_gain h hi hj e _ _ _).2, (eq _).1, (eq _).2]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩

include ha hb in
private theorem weight_derivative (hi : p[i] = true) (hj : p[j] = true) :
    HasDerivAt (fun t => (c.row t j.castSucc).1)
      (((if i.val ≤ j.val then a else 0) + (if i.val + 1 ≤ j.val then b else 0)) *
        (u j.castSucc).1) 0 := by
  change HasDerivAt (fun t => (c.raw t j.castSucc).1) _ _
  simp only [raw, face_weight h hi hj, Nat.add_one_le_iff]
  obtain ⟨hs, hf⟩ := factors_base h i
  split_ifs <;> first | omega |
    apply ((ha.fun_mul hb).mul_const _).congr_deriv |
    apply ((ha.mul_const 1).mul_const _).congr_deriv |
    apply (hasDerivAt_const _ _).congr_deriv
  all_goals simp [c.A0, c.B0, hs, hf]

include ha hb in
theorem contribution_derivative (hi : p[i] = true) (hg : HasDerivAt c.gain dg 0)
    (hv : ∀ k, HasDerivAt (fun t => (c.row t k).2.1) (velocity i θ c.dq k) 0)
    (δ : ℝ) (j : Fin p.length) :
    let old := contribution V δ (moveAt u j)
    HasDerivAt (fun t => contribution V δ (moveAt (c.row t) j))
      (a * (if i.val ≤ j.val then old else 0) + b * (if i.val + 1 ≤ j.val then old else 0) +
        V * angular u (velocity i θ c.dq) j +
        if j = i then (u i.castSucc).1 * c.explicitPart V δ dg else 0) 0 := by
  dsimp only [moveAt, angular]
  cases hj : p[j] with
  | false =>
    have ne : j ≠ i := by rintro rfl; simp_all
    simpa [step, contribution, ne] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | true =>
    have hw := c.weight_derivative h ha hb hi hj
    have eq := ((base p u).face u j hj).1
    rw [h.raw_base] at eq
    obtain ⟨hgain, hc, hd⟩ := c.explicit_derivatives h hi hj hg
    have hQ (k) := ((hv k).sin.const_mul V).add_const δ
    apply (hw.fun_mul ((hgain.fun_add ((hQ _).fun_mul hc)).fun_sub
      ((hQ _).fun_mul hd))).congr_deriv
    have mask (x y : ℝ) (P : Prop) [Decidable P] :
        x * (if P then y else 0) = (if P then x else 0) * y := by split <;> simp
    simp only [c.row_zero h, step, contribution, bStar, Q, vertical, y, decode,
      ← eq, ite_true, mask]
    by_cases e : j = i
    · subst j; simp only [ite_true, explicitPart, Q]; ring
    · simp only [ite_eq_right e]; ring

def score (V δ : ℝ) (t : ℝ) : ℝ := total V δ (moves p (c.row t))

def admissible (t : ℝ) : Prop :=
  (i.castSucc = 0 → c.A t = π) ∧ (i.succ = Fin.last p.length → c.B t = 0) ∧
    |c.q t| ≤ c.A t - c.B t

end Curve

theorem contribution_sum_from (V δ : ℝ) (u : Row p) (k : ℕ) :
    (∑ j : Fin p.length, if k ≤ j.val then contribution V δ (moveAt u j) else 0) =
      total V δ ((moves p u).drop k) :=
  sum_from _ _ rfl (fun _ _ => rfl) u k

theorem contribution_sum (V δ : ℝ) (u : Row p) :
    (∑ j : Fin p.length, contribution V δ (moveAt u j)) = total V δ (moves p u) := by
  simpa using contribution_sum_from V δ u 0

end AngleVariation
open AngleVariation

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true) (c : Curve u i) {dg : ℝ}
include h hV hi

theorem face_differential (hg : HasDerivAt c.gain dg 0) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    HasDerivAt (c.score V δ) ((u i.castSucc).1 * c.differential V δ dg) 0 := by
  intro δ
  obtain ⟨⟨a, ha, hP⟩, ⟨b, hb, hK⟩⟩ := c.rates h hV hi
  obtain ⟨θ, hv⟩ := c.velocities h ha hb hi
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => c.contribution_derivative h ha hb hi hg hv δ j)
  simp only [contribution_sum, Finset.sum_add_distrib, ← Finset.mul_sum, contribution_sum_from,
    angular_sum h hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
  apply hd.congr_deriv
  dsimp only [δ, Curve.differential]
  rw [hP, hK]
  ring

private theorem feasible_scores {F : Filter ℝ} (hF : F ≤ 𝓝 0) (ok : ∀ᶠ t in F, c.admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    ∀ᶠ t in F, Feasible p (c.row t) ∧ c.score V δ t ≤ 0 := by
  intro δ
  have hA := c.hA.continuousAt.tendsto.mono_left hF
  have hB := c.hB.continuousAt.tendsto.mono_left hF
  have hq := c.hq.continuousAt.tendsto.mono_left hF
  rw [c.A0] at hA
  rw [c.B0] at hB
  rw [c.q0] at hq
  have hc := h.angle_comparison hV hi hA hB hq ok
  exact hc.2.2.mono fun _ ht => ⟨ht.1, ht.2.2⟩

theorem face_free_differential {s : Set ℝ} (hg : HasDerivAt c.gain dg 0)
    (ok : ∀ᶠ t in 𝓝[s] 0, c.admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    HasDerivWithinAt (fun t => freeObjective V δ (start (c.row t)) (moves p (c.row t))
      (finish (c.row t))) ((u i.castSucc).1 * c.differential V δ dg) s 0 := by
  intro δ
  apply (h.face_differential hV hi c hg).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [h.feasible_scores hV hi c nhdsWithin_le_nhds ok] with t ht
    exact (ht.1.word.total_eq_freeObjective V δ).symm
  · rw [Curve.score, c.row_zero h]
    exact (h.toScaledWord.total_eq_freeObjective V δ).symm

theorem face_max {F : Filter ℝ} (hF : F ≤ 𝓝 0) (ok : ∀ᶠ t in F, c.admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    IsMaxFilter (c.score V δ) F 0 := by
  intro δ
  filter_upwards [h.feasible_scores hV hi c hF ok] with t ht
  change c.score V δ t ≤ total V δ (moves p (c.row 0))
  rw [c.row_zero h, h.total_zero hV]
  exact ht.2

theorem face_nonpos (hg : HasDerivAt c.gain dg 0) (ok : ∀ᶠ t in 𝓝[>] 0, c.admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    c.differential V δ dg ≤ 0 := by
  intro δ
  apply nonpos_of_mul_nonpos_right _ (h.cut_weight_pos i.castSucc)
  apply le_of_tendsto (h.face_differential hV hi c hg).tendsto_slope_zero_right
  filter_upwards [h.face_max hV hi c nhdsWithin_le_nhds ok, eventually_mem_nhdsWithin] with t ht hp
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hp)) (sub_nonpos.mpr ht)

theorem face_stationary (hg : HasDerivAt c.gain dg 0) (ok : ∀ᶠ t in 𝓝 0, c.admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    c.differential V δ dg = 0 := by
  have hm : IsLocalMax _ _ := h.face_max hV hi c le_rfl ok
  exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (h.face_differential hV hi c hg))).resolve_left
    (h.cut_weight_pos i.castSucc).ne'

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
