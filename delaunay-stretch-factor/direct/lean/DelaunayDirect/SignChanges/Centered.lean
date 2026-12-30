import DelaunayDirect.SignChanges.Stationary

namespace DelaunayDirect.SignChanges

open Set

theorem segment_increment_mem {U : ℝ → ℝ} {K : Set ℝ} (z : ℝ)
    (hc : ContinuousOn U (Icc 0 1)) (hK : Convex ℝ K)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ z → ∃ v ∈ K, HasDerivAt U v q) :
    U 1 - U 0 ∈ K := by
  have piece (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlt : l < r) (hz : z ∉ Ioo l r) :
      (U r - U l) / (r - l) ∈ K := by
    have hin (q) (hq : q ∈ Ioo l r) := hd q (Ioo_subset_Ioo hl hr hq)
      (fun he => hz (he ▸ hq))
    obtain ⟨q, hq, he⟩ := exists_deriv_eq_slope U hlt (hc.mono (Icc_subset_Icc hl hr))
      (fun x hx => (hin x hx).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨v, hv, hv'⟩ := hin q hq
    rwa [← he, hv'.deriv]
  by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · have h₁ := piece 0 z le_rfl hz.2.le hz.1 (by simp)
    have h₂ := piece z 1 hz.1.le le_rfl hz.2 (by simp)
    have h := hK h₁ h₂ hz.1.le (sub_nonneg.mpr hz.2.le) (by ring)
    rw [smul_eq_mul, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hz.1.ne',
      mul_div_cancel₀ _ (sub_ne_zero.mpr hz.2.ne')] at h
    rwa [show U 1 - U 0 = U z - U 0 + (U 1 - U z) by ring]
  · simpa using piece 0 1 le_rfl le_rfl zero_lt_one hz

theorem segment_value_mem {U : ℝ → ℝ} {K : Set ℝ} (z : ℝ)
    (hc : ContinuousOn U (Icc 0 1)) (hK : Convex ℝ K)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ z → ∃ v, U 0 + v ∈ K ∧ HasDerivAt U v q) :
    U 1 ∈ K := by
  have h := segment_increment_mem z hc (hK.translate_preimage_right (U 0)) hd
  simpa only [mem_preimage, add_sub_cancel] using h

namespace ExitSegment

variable {a b : ℝ} (S : ExitSegment a b)

theorem off_seam {q R : ℝ} (hq : q ≠ (R - S.y₀) / b) : S.y q ≠ R ∨ b = 0 := by
  by_cases h : b = 0
  · exact Or.inr h
  · exact Or.inl fun e => hq ((eq_div_iff h).mpr (by unfold y coord at e; linarith))

attribute [local fun_prop] cA cy cf cj cG cg in
theorem cH (C : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (S.H C φ) (Icc 0 1) := by
  unfold H stationH stationBase exitR
  fun_prop

theorem centered_H (C R φ₀ p : ℝ) {D Y : Set ℝ} (hD : Convex ℝ D) (hY : Convex ℝ Y)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ R ∨ b = 0 →
      HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q)
    (hz : S.H C (coord φ₀ p) 1 = 0)
    (hb : ∀ q ∈ Ioo (0 : ℝ) 1,
      S.H C (coord φ₀ p) 0 + S.HA C (coord φ₀ p q) q * a + S.Hφ C (coord φ₀ p q) q * p ∈ D ∧
      S.Hy C (coord φ₀ p q) q ∈ Y) :
    ∃ h ∈ D, ∃ d ∈ Y, h + d * b = 0 ∧ (d ≠ 0 → S.y 1 = S.y₀ - h / d) := by
  let φ := coord φ₀ p
  let m := S.H C φ 0
  let K := {v : ℝ | ∃ h ∈ D, ∃ d ∈ Y, m + v = h + d * b}
  have hK : Convex ℝ K := by
    rintro v ⟨h, hh, d, hd', hv⟩ w ⟨k, hk, e, he, hw⟩ i j hi hj hij
    refine ⟨_, hD hh hk hi hj hij, _, hY hd' he hi hj hij, ?_⟩
    simp only [smul_eq_mul]
    linarith only [congrArg (i * ·) hv, congrArg (j * ·) hw, congrArg (m * ·) hij]
  have hinc : S.H C φ 1 - m ∈ K := by
    apply segment_increment_mem ((R - S.y₀) / b) (S.cH C (by unfold φ coord; fun_prop)) hK
    intro q hq hq'
    have h := S.dH C (Ioo_subset_Icc_self hq) (coord_deriv φ₀ p q) (hd q hq (S.off_seam hq'))
    refine ⟨_, ⟨_, (hb q hq).1, _, (hb q hq).2, ?_⟩, h.hasDerivAt (Icc_mem_nhds hq.1 hq.2)⟩
    unfold m φ
    ring
  obtain ⟨h, hh, d, hd', he⟩ := hinc
  have hzero : h + d * b = 0 := by rw [← he, add_sub_cancel, show S.H C φ 1 = 0 from hz]
  refine ⟨h, hh, d, hd', hzero, fun hn => ?_⟩
  have hv : h / d = -b := (div_eq_iff hn).mpr (by linarith)
  simp [y, coord, hv]

end ExitSegment

end DelaunayDirect.SignChanges
