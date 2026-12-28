module

public import DelaunayStretch.Criticality.TwoStumpRotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder
open scoped InnerProductSpace Topology

theorem inner_coordinates (p q : Pt) :
    ⟪p, q⟫_ℝ = x p * x q + y p * y q := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, x, y]

theorem norm_derivatives_of_horizontal {f v : ℝ → Pt} {a : Pt} {t L : ℝ}
    (hf : ∀ᶠ u in 𝓝 t, HasDerivAt f (v u) u) (hv : HasDerivAt v a t)
    (hx : x (f t) = L) (hy : y (f t) = 0) (hL : 0 < L) :
    HasDerivAt (fun u => ‖f u‖) (x (v t)) t ∧
      HasDerivAt (deriv fun u => ‖f u‖) (x a + y (v t) ^ 2 / L) t := by
  have he : ‖f t‖ = L := by
    apply (sq_eq_sq₀ (norm_nonneg _) hL.le).mp
    rw [← real_inner_self_eq_norm_sq, inner_coordinates, hx, hy, zero_mul, add_zero, sq]
  have hn : ‖f t‖ ≠ 0 := he.trans_ne hL.ne'
  have hd (u : ℝ) (hu : HasDerivAt f (v u) u) (hp : ‖f u‖ ≠ 0) :
      HasDerivAt (fun s => ‖f s‖) (⟪f u, v u⟫_ℝ / ‖f u‖) u := by
    simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      using hu.norm_sq.sqrt (pow_ne_zero 2 hp)
  have h₁ : HasDerivAt (fun u => ‖f u‖) (x (v t)) t := by
    refine (hd t hf.self_of_nhds hn).congr_deriv ?_
    rw [inner_coordinates, hx, hy, zero_mul, add_zero, he, mul_div_cancel_left₀ _ hL.ne']
  refine ⟨h₁, ?_⟩
  have h₂ := (hf.self_of_nhds.inner ℝ hv).fun_div h₁ hn
  refine (h₂.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hf, h₁.continuousAt.eventually_ne hn] with u hu hp using (hd u hu hp).deriv
  · simp only [inner_coordinates, hx, hy, he, zero_mul, add_zero]
    field_simp
    ring

theorem quarterTurn_quarterTurn (d : Pt) : quarterTurn (quarterTurn d) = -d := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [quarterTurn, x, y]

theorem hasDerivAt_rotateVector_mul (ω : ℝ) (d : Pt) (t : ℝ) :
    HasDerivAt (fun u => rotateVector (ω * u) d)
      (ω • rotateVector (ω * t) (quarterTurn d)) t := by
  have h := hasDerivAt_const_mul (x := t) ω
  refine ((h.cos.smul_const d).fun_add (h.sin.smul_const (quarterTurn d))).congr_deriv ?_
  simp only [rotateVector, quarterTurn_quarterTurn, smul_add, smul_neg, smul_smul, neg_mul,
    neg_smul, mul_comm ω, add_comm]

theorem hasDerivAt_rotateVector_velocity_zero (ω : ℝ) (d : Pt) :
    HasDerivAt (fun u => ω • rotateVector (ω * u) (quarterTurn d)) (-(ω ^ 2) • d) 0 := by
  simpa only [mul_zero, rotateVector_zero, quarterTurn_quarterTurn, smul_neg, smul_smul, sq,
    neg_smul] using (hasDerivAt_rotateVector_mul ω (quarterTurn d) 0).fun_const_smul ω

section
variable {ι : Type*} [Fintype ι]

theorem x_sum (d : ι → Pt) : x (∑ k, d k) = ∑ k, x (d k) :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0) d Finset.univ

theorem y_sum (d : ι → Pt) : y (∑ k, d k) = ∑ k, y (d k) :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1) d Finset.univ

theorem rotating_sum_norm_derivatives (d : ι → Pt) (ω : ι → ℝ) {L : ℝ}
    (hx : ∑ k, x (d k) = L) (hy : ∑ k, y (d k) = 0) (hL : 0 < L) :
    let f := fun t => ‖∑ k, rotateVector (ω k * t) (d k)‖
    HasDerivAt f (-(∑ k, y (d k) * ω k)) 0 ∧
      HasDerivAt (deriv f) (-(∑ k, x (d k) * ω k ^ 2) + (∑ k, x (d k) * ω k) ^ 2 / L) 0 := by
  let F := fun t => ∑ k, rotateVector (ω k * t) (d k)
  let V := fun t => ∑ k, ω k • rotateVector (ω k * t) (quarterTurn (d k))
  let A := ∑ k, -(ω k ^ 2) • d k
  have hf (t : ℝ) : HasDerivAt F (V t) t :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_rotateVector_mul (ω k) (d k) t
  have hv : HasDerivAt V A 0 :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_rotateVector_velocity_zero (ω k) (d k)
  have h₀ : F 0 = ∑ k, d k := by simp [F]
  have h := norm_derivatives_of_horizontal (Eventually.of_forall hf) hv
    (by rwa [h₀, x_sum]) (by rwa [h₀, y_sum]) hL
  have hv₀ : V 0 = ∑ k, ω k • quarterTurn (d k) := by simp [V]
  have hxv : x (V 0) = -(∑ k, y (d k) * ω k) := by
    rw [hv₀, x_sum]
    simp [x, quarterTurn, mul_comm, Finset.sum_neg_distrib]
  have hyv : y (V 0) = ∑ k, x (d k) * ω k := by
    rw [hv₀, y_sum]
    simp [y, quarterTurn, mul_comm]
  have hxa : x A = -(∑ k, x (d k) * ω k ^ 2) := by
    unfold A
    rw [x_sum]
    simp [x, mul_comm, Finset.sum_neg_distrib]
  rw [hxv, hyv, hxa] at h
  exact h

theorem weighted_sq_deviation_eq (l ω : ι → ℝ) {L : ℝ} (hl : ∑ k, l k = L) (hL : 0 < L) :
    let μ := (∑ k, l k * ω k) / L
    ∑ k, l k * (ω k - μ) ^ 2 = (∑ k, l k * ω k ^ 2) - (∑ k, l k * ω k) ^ 2 / L := by
  intro μ
  have he (k : ι) : l k * (ω k - μ) ^ 2 =
      l k * ω k ^ 2 - l k * ω k * (2 * μ) + l k * μ ^ 2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hl]
  dsimp [μ]
  field_simp
  ring

theorem weighted_sq_deviation_pos (l ω : ι → ℝ) (μ : ℝ) (hl : ∀ k, 0 < l k)
    {i j : ι} (hne : ω i ≠ ω j) : 0 < ∑ k, l k * (ω k - μ) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, ω k ≠ μ := by
    by_cases hi : ω i = μ
    · exact ⟨j, fun hj => hne (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hl k).le (sq_nonneg _))
    ⟨k, Finset.mem_univ _, mul_pos (hl k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩

end

theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin f a)
    (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  simpa only [deriv.fun_neg', neg_nonpos] using deriv2_nonpos_of_isLocalMax hm.neg hc.neg

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (v₁ v₂ : ℝ)

theorem twoStumpRotation_span_derivatives :
    let d := C.twoStumpVector j
    let ω := twoStumpRate v₁ v₂
    let S := (C.twoStumpRotation j v₁ v₂).span
    HasDerivAt S (-(∑ k, y (d k) * ω k)) 0 ∧
      HasDerivAt (deriv S) (-(∑ k, x (d k) * ω k ^ 2) + (∑ k, x (d k) * ω k) ^ 2 / C.L) 0 := by
  rw [funext (C.twoStumpRotation_span j v₁ v₂)]
  exact rotating_sum_norm_derivatives (C.twoStumpVector j) (twoStumpRate v₁ v₂)
    (C.sum_x_twoStumpVector j) (C.sum_y_twoStumpVector j) C.L_pos

theorem deriv2_twoStumpRotation_span_eq :
    let l := fun k => x (C.twoStumpVector j k)
    let ω := twoStumpRate v₁ v₂
    let μ := (∑ k, l k * ω k) / C.L
    deriv (deriv (C.twoStumpRotation j v₁ v₂).span) 0 = -∑ k, l k * (ω k - μ) ^ 2 := by
  intro l ω μ
  rw [(C.twoStumpRotation_span_derivatives j v₁ v₂).2.deriv,
    weighted_sq_deviation_eq l ω (C.sum_x_twoStumpVector j) C.L_pos, neg_sub, sub_eq_neg_add]

theorem deriv2_twoStumpRotation_span_neg (hv : v₁ ≠ 0) :
    deriv (deriv (C.twoStumpRotation j v₁ v₂).span) 0 < 0 := by
  rw [C.deriv2_twoStumpRotation_span_eq, neg_lt_zero]
  exact weighted_sq_deviation_pos _ (twoStumpRate v₁ v₂) _ (C.twoStumpVector_x_pos j)
    (i := 1) (j := 0) hv

theorem not_isLocalMin_twoStumpRotation_span (hv : v₁ ≠ 0) :
    ¬ IsLocalMin (C.twoStumpRotation j v₁ v₂).span 0 := by
  intro hm
  exact (C.deriv2_twoStumpRotation_span_neg j v₁ v₂ hv).not_ge
    (deriv2_nonneg_of_isLocalMin hm (C.twoStumpRotation j v₁ v₂).continuousAt_span)

end DiskChain
end DelaunayStretch
