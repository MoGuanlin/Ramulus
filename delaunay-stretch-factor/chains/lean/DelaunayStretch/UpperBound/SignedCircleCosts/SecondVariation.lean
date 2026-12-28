module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Tilt
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Filter Real
open scoped InnerProductSpace Topology

variable {L t : ℝ} {Z : ℝ → Pt}

theorem hasDerivAt_deriv_norm_of_horizontal {A : Pt}
    (hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Z s) (ha : HasDerivAt (deriv Z) A t)
    (hz : Z t = !₂[L, 0]) (hL : 0 < L) :
    HasDerivAt (deriv (fun s => ‖Z s‖)) (x A + y (deriv Z t) ^ 2 / L) t := by
  have hv := hd.self_of_nhds.hasDerivAt
  have hn : ‖Z t‖ = L := by rw [hz, norm_horizontal hL.le]
  have hne : ‖Z t‖ ≠ 0 := hn ▸ hL.ne'
  have hq := (hv.inner ℝ ha).div (hasDerivAt_norm_of_horizontal hv hz hL) hne
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hn, hz]
    simp [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, x, y]
    field_simp
    ring
  · filter_upwards [hd, hv.continuousAt.norm.eventually_ne hne] with s hs hs₀
    have h := hs.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 hs₀)
    simpa only [sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      Pi.div_apply]
      using h.deriv

def sideExcess (k : ℝ) (H : ℝ → ℝ) (Z : ℝ → Pt) (s : ℝ) : ℝ := k * H s - x (Z s)

theorem hasDerivAt_sideExcess {H : ℝ → ℝ} {h : ℝ} {V : Pt}
    (hH : HasDerivAt H h t) (hZ : HasDerivAt Z V t) (k : ℝ) :
    HasDerivAt (sideExcess k H Z) (k * h - x V) t :=
  (hH.const_mul k).fun_sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t hZ)

theorem deriv2_sideExcess {H : ℝ → ℝ} (hH : ContDiffAt ℝ 2 H t)
    (hZ : ContDiffAt ℝ 2 Z t) (k : ℝ) :
    deriv (deriv (sideExcess k H Z)) t = k * deriv (deriv H) t - x (deriv (deriv Z) t) := by
  have he : deriv (sideExcess k H Z) =ᶠ[𝓝 t] sideExcess k (deriv H) (deriv Z) := by
    filter_upwards [hH.eventually (by norm_num), hZ.eventually (by norm_num)] with s hs hz
    exact (hasDerivAt_sideExcess (hs.differentiableAt (by norm_num)).hasDerivAt
      (hz.differentiableAt (by norm_num)).hasDerivAt k).deriv
  exact he.deriv_eq.trans (hasDerivAt_sideExcess
    (hH.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    (hZ.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt k).deriv

variable {a b : ℝ}

private theorem hasDerivAt_rate (a u t : ℝ) :
    HasDerivAt (fun s => a + u * s) u t :=
  (((hasDerivAt_id' t).const_mul u).const_add a).congr_deriv (mul_one u)

private theorem independent_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g b) (u v : ℝ) :
    let F := fun t => f (a + u * t) + g (b + v * t)
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ F t) ∧
    HasDerivAt F (u • deriv f a + v • deriv g b) 0 ∧
    HasDerivAt (deriv F) (u ^ 2 • deriv (deriv f) a + v ^ 2 • deriv (deriv g) b) 0 := by
  intro F
  let V := fun t => u • deriv f (a + u * t) + v • deriv g (b + v * t)
  have ht (c r : ℝ) : Tendsto (fun t => c + r * t) (𝓝 0) (𝓝 c) := by
    simpa using (hasDerivAt_rate c r 0).continuousAt.tendsto
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt F (V t) t := by
    filter_upwards [(ht a u).eventually (hf.eventually (by norm_num)),
      (ht b v).eventually (hg.eventually (by norm_num))] with t h₁ h₂
    exact ((h₁.differentiableAt (by norm_num)).hasDerivAt.scomp t (hasDerivAt_rate a u t)).fun_add
      ((h₂.differentiableAt (by norm_num)).hasDerivAt.scomp t (hasDerivAt_rate b v t))
  refine ⟨hd.mono fun _ h => h.differentiableAt, by simpa [V] using hd.self_of_nhds, ?_⟩
  have df := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have dg := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hf' := (df.scomp_of_eq 0 (hasDerivAt_rate a u 0) (by simp)).const_smul u
  have hg' := (dg.scomp_of_eq 0 (hasDerivAt_rate b v 0) (by simp)).const_smul v
  rw [sq, sq, mul_smul, mul_smul]
  exact (hf'.fun_add hg').congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)

def jointExcess (k : ℝ) (H₁ H₂ : ℝ → ℝ) (Z₁ Z₂ : ℝ → Pt) (p : ℝ × ℝ) : ℝ :=
  k * (H₁ p.1 + H₂ p.2) - ‖Z₁ p.1 + Z₂ p.2‖

variable {H₁ H₂ : ℝ → ℝ} {Z₁ Z₂ : ℝ → Pt}
  (hH₁ : ContDiffAt ℝ 2 H₁ a) (hH₂ : ContDiffAt ℝ 2 H₂ b)
  (hZ₁ : ContDiffAt ℝ 2 Z₁ a) (hZ₂ : ContDiffAt ℝ 2 Z₂ b)
  (hz : Z₁ a + Z₂ b = !₂[L, 0]) (hL : 0 < L)

include hH₁ hH₂ hZ₁ hZ₂ hz hL in
theorem jointExcess_variations (k u v : ℝ) :
    let F := fun t => jointExcess k H₁ H₂ Z₁ Z₂ (a + u * t, b + v * t)
    let J₁ := sideExcess k H₁ Z₁
    let J₂ := sideExcess k H₂ Z₂
    HasDerivAt F (u * deriv J₁ a + v * deriv J₂ b) 0 ∧
    HasDerivAt (deriv F) (u ^ 2 * deriv (deriv J₁) a + v ^ 2 * deriv (deriv J₂) b -
      (u * y (deriv Z₁ a) + v * y (deriv Z₂ b)) ^ 2 / L) 0 := by
  let W := fun t => Z₁ (a + u * t) + Z₂ (b + v * t)
  have hw : W 0 = !₂[L, 0] := by simpa [W] using hz
  obtain ⟨hH, dh, ddh⟩ := independent_sum hH₁ hH₂ u v
  obtain ⟨hZ, dz, ddz⟩ := independent_sum hZ₁ hZ₂ u v
  have dn := hasDerivAt_norm_of_horizontal dz hw hL
  have ddn := hasDerivAt_deriv_norm_of_horizontal hZ ddz hw hL
  dsimp only
  constructor
  · refine ((dh.const_mul k).fun_sub dn).congr_deriv ?_
    rw [(hasDerivAt_sideExcess (hH₁.differentiableAt (by norm_num)).hasDerivAt
      (hZ₁.differentiableAt (by norm_num)).hasDerivAt k).deriv,
      (hasDerivAt_sideExcess (hH₂.differentiableAt (by norm_num)).hasDerivAt
      (hZ₂.differentiableAt (by norm_num)).hasDerivAt k).deriv]
    simp [x]
    ring
  · refine (((ddh.const_mul k).fun_sub ddn).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [deriv2_sideExcess hH₁ hZ₁, deriv2_sideExcess hH₂ hZ₂, dz.deriv]
      simp [x, y]
      ring
    · have hne : W 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hw, norm_horizontal hL.le]; exact hL.ne')
      filter_upwards [hH, hZ, dz.continuousAt.eventually_ne hne] with t ht hzt hnt
      exact ((ht.hasDerivAt.const_mul k).fun_sub (hzt.norm ℝ hnt).hasDerivAt).deriv

theorem deriv2_nonpos_of_localMax {f : ℝ → ℝ} (hm : IsLocalMax f t) (hc : ContinuousAt f t) :
    deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm, hmin] with s hs hs'
    exact le_antisymm hs hs'
  rw [he.deriv.deriv_eq, deriv_const', deriv_const] at hp
  exact lt_irrefl _ hp

theorem nonpos_of_rank_one_correction {Q₁ Q₂ Y₁ Y₂ : ℝ}
    (h : ∀ u v : ℝ, u ^ 2 * Q₁ + v ^ 2 * Q₂ - (u * Y₁ + v * Y₂) ^ 2 / L ≤ 0) :
    Q₁ ≤ 0 ∨ Q₂ ≤ 0 := by
  by_cases hy : Y₁ = 0
  · left
    simpa [hy] using h 1 0
  rcases le_or_gt Q₁ 0 with h₁ | h₁
  · exact .inl h₁
  have hd := h Y₂ (-Y₁)
  rw [show Y₂ * Y₁ + -Y₁ * Y₂ = 0 by ring, neg_sq, zero_pow two_ne_zero, zero_div, sub_zero] at hd
  right
  exact nonpos_of_mul_nonpos_right
    ((le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) h₁.le)).trans hd) (sq_pos_of_ne_zero hy)

variable {k : ℝ} (hm : IsLocalMax (jointExcess k H₁ H₂ Z₁ Z₂) (a, b))
include hH₁ hH₂ hZ₁ hZ₂ hz hL hm

theorem jointExcess_max_direction (u v : ℝ) :
    let J₁ := sideExcess k H₁ Z₁
    let J₂ := sideExcess k H₂ Z₂
    u * deriv J₁ a + v * deriv J₂ b = 0 ∧
    u ^ 2 * deriv (deriv J₁) a + v ^ 2 * deriv (deriv J₂) b -
      (u * y (deriv Z₁ a) + v * y (deriv Z₂ b)) ^ 2 / L ≤ 0 := by
  let line := fun t => (a + u * t, b + v * t)
  have hl : IsLocalMax (jointExcess k H₁ H₂ Z₁ Z₂ ∘ line) 0 := by
    apply IsLocalMax.comp_continuous
    · simpa [line] using hm
    · exact (hasDerivAt_rate a u 0).continuousAt.prodMk (hasDerivAt_rate b v 0).continuousAt
  obtain ⟨d, dd⟩ := jointExcess_variations hH₁ hH₂ hZ₁ hZ₂ hz hL k u v
  exact ⟨hl.hasDerivAt_eq_zero d, dd.deriv.ge.trans (deriv2_nonpos_of_localMax hl d.continuousAt)⟩

theorem independent_variations :
    let J₁ := sideExcess k H₁ Z₁
    let J₂ := sideExcess k H₂ Z₂
    deriv J₁ a = 0 ∧ deriv J₂ b = 0 ∧
      (deriv (deriv J₁) a ≤ 0 ∨ deriv (deriv J₂) b ≤ 0) := by
  have hd := jointExcess_max_direction hH₁ hH₂ hZ₁ hZ₂ hz hL hm
  exact ⟨by simpa using (hd 1 0).1, by simpa using (hd 0 1).1,
    nonpos_of_rank_one_correction fun u v => (hd u v).2⟩

end DelaunayStretch.SignedCircleCosts
