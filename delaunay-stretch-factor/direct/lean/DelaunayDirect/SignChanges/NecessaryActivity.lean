import DelaunayDirect.SignChanges.Contact
import DelaunayDirect.SignChanges.CornerSegment

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

def wQuotient (C φ u t x k : ℝ) : ℝ :=
  (t - P_pi2 + C * cos t * sin φ + k -
    C * (cos t * cos φ + sin t * u) * sin (φ + sin t - x)) / sin t

def exitQuotient (C φ u r p G cotA : ℝ) : ℝ :=
  1 - C * cos r + 2 * p * G + C * (1 - cos (r - φ)) * sin φ * cotA + C * u * sin (r - φ)

theorem raw_quotient (C φ u t r B : ℝ) (hs : sin t ≠ 0) :
    wQuotient C φ u t (r + sin t) (P_pi2 - t + sin t - C * sin (r + t) + 2 * sin t * B) =
      1 - C * cos r + 2 * B + C * (1 - cos (φ - r)) * sin φ * (cos t / sin t) -
        C * u * sin (φ - r) := by
  have h : sin φ * cos (φ - r) - cos φ * sin (φ - r) = sin r := by
    rw [← sin_sub, sub_sub_cancel]
  unfold wQuotient
  rw [add_sub_add_right_eq_sub, sin_add]
  field_simp
  linarith only [congrArg (fun x => C * cos t * x) h]

theorem necessary_activity {T b t L : ℝ} {I₀ Lc : ℝ → ℝ} {X : ℝ → Set ℝ}
    {W Wr : ℝ → ℝ → ℝ} (hb : T ≤ b) (ht : t ∈ Icc T (π - T))
    (htrial : AntitoneOn I₀ (Icc T (π - T))) (hwin : I₀ t < L)
    (hexit : ∀ Y ∈ Icc T (π - T), L ≤ Lc Y)
    (hW : ∀ τ ∈ Icc T (π - b), ∃ m ≤ I₀ τ, IsLeast (W τ '' X τ) m)
    (hr : ∀ σ ∈ Icc T b, IsLeast (Wr σ '' X σ) (-I₀ (π - σ))) :
    ∀ Y ∈ Icc T (π - T),
      (∀ τ ∈ Icc t (π - b), ∃ x ∈ X τ, IsMinOn (W τ) (X τ) x ∧ W τ x < Lc Y) ∧
      (∀ σ ∈ Icc T (min b (π - t)), ∀ x ∈ X σ, 0 < Lc Y + Wr σ x) := by
  intro Y hY
  have h := hwin.trans_le (hexit Y hY)
  constructor
  · intro τ hτ
    have hT := ht.1.trans hτ.1
    obtain ⟨m, hm, ⟨x, hx, rfl⟩, hmin⟩ := hW τ ⟨hT, hτ.2⟩
    exact ⟨x, hx, isMinOn_iff.mpr fun z hz => hmin (mem_image_of_mem _ hz),
      hm.trans_lt ((htrial ht ⟨hT, hτ.2.trans (sub_le_sub_left hb _)⟩ hτ.1).trans_lt h)⟩
  · intro σ hσ x hx
    obtain ⟨hs, htσ⟩ := le_min_iff.mp hσ.2
    have hle : t ≤ π - σ := by linarith
    have h₁ := htrial ht ⟨ht.1.trans hle, sub_le_sub_left hσ.1 _⟩ hle
    have h₂ := (hr σ ⟨hσ.1, hs⟩).2 (mem_image_of_mem _ hx)
    linarith

def cornerGap (T r φ u a b : ℝ) : ℝ :=
  cos T - cos r + u * (sin (r - φ) - sin (T - φ)) +
    sin φ * ((1 - cos (r - φ)) * a + (1 - cos (T - φ)) * b)

theorem cornerGap_pos {C T r φ u a σ b t p : ℝ} {X : ℝ → Set ℝ} {k : ℝ → ℝ → ℝ}
    (hC : 0 < C) (hT : 0 < T) (hb : T ≤ b) (ht : t ∈ Icc T (π - T))
    (hσ : σ = min b (π - t)) (hx : T + sin σ ∈ X σ)
    (hk : k σ (T + sin σ) = P_pi2 - σ + sin σ - C * sin (T + σ) + 2 * sin σ * (C * cos T - 1))
    (h23 : ∀ v ∈ Icc T (min b (π - t)), ∀ x ∈ X v,
      0 < exitQuotient C φ u r p 0 a + wQuotient C φ (-u) v x (k v x)) :
    0 < cornerGap T r φ u a (cos σ / sin σ) := by
  have hlow : T ≤ σ := by rw [hσ]; exact le_min hb (by linarith [ht.2])
  have hhigh : σ < π := by linarith [hσ.le.trans (min_le_right _ _), ht.1]
  have hs := (sin_pos_of_pos_of_lt_pi (hT.trans_le hlow) hhigh).ne'
  have h := h23 σ ⟨hlow, hσ.le⟩ _ hx
  rw [hk, raw_quotient _ _ _ _ _ _ hs, show φ - T = -(T - φ) by ring, cos_neg, sin_neg] at h
  apply pos_of_mul_pos_right _ hC.le
  unfold cornerGap
  unfold exitQuotient at h
  linarith only [h]

private lemma weighted_error {x w z : ℝ} (hw : |w| ≤ 1) (hx : |x| ≤ z) : w * x ≤ z := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) hw).trans hx

theorem corner_angle {T r φ u a b ξ : ℝ} (hξ : 0 ≤ ξ)
    (hr : r - T ∈ Icc 0 (ξ ^ 2)) (hφ : |φ - T| ≤ 10 * cornerEps)
    (hu : |u| ≤ sin φ) (ha : CornerAngles a b (sin φ)) (hg : 0 < cornerGap T r φ u a b) :
    |φ - T| ≤ 10 * ξ := by
  have hd : |r - T| ≤ ξ ^ 2 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have h₁ := (le_abs_self _).trans ((abs_cos_sub_cos_le T r).trans ((abs_sub_comm T r).le.trans hd))
  have h₂ := weighted_error (hu.trans (sin_le_one φ)) ((abs_sin_sub_sin_le (r - φ) (T - φ)).trans
    (by simpa only [sub_sub_sub_cancel_right] using hd : |r - φ - (T - φ)| ≤ ξ ^ 2))
  have hw : |sin φ * a| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg a) (abs_sin_le_one φ)).trans ha.abs_lt.le
  have h₃ := weighted_error hw ((abs_cos_sub_cos_le (T - φ) (r - φ)).trans
    (by rw [sub_sub_sub_cancel_right, abs_sub_comm]; exact hd : |T - φ - (r - φ)| ≤ ξ ^ 2))
  have hneg : sin φ * (a + b) ≤ -(21 / 100) := by
    nlinarith only [ha.sum_lt, ha.sin_gt]
  have hcost : 21 / 100 * (1 - cos (T - φ)) < 3 * ξ ^ 2 := by
    unfold cornerGap at hg
    linarith only [hg, h₁, h₂, h₃, mul_le_mul_of_nonneg_right hneg (sub_nonneg.mpr (cos_le_one (T - φ)))]
  rw [abs_sub_comm] at hφ ⊢
  have ht := corner_cos_lower (x := T - φ) (by unfold cornerEps at hφ; linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [ht, hcost, sq_nonneg ξ]

theorem corner_stationary {T r φ C ξ η DA Dy : ℝ}
    (hξ : ξ ∈ Icc 0 cornerEps) (hη : η ∈ Icc 0 (2 * cornerEps))
    (hr : r - T ∈ Icc 0 (ξ ^ 2)) (hp : |φ - T| ≤ 10 * ξ) (hC : C ∈ Ioc 0 (8 / 5))
    (hA : DA < 1) (hy : 18 / 10 < Dy)
    (hH : Dy * η - DA * ξ = C * (1 - cos (r - η - φ)) * sin φ) :
    η ≤ ξ ∧ |r - η - φ| ≤ 12 * ξ ∧ 1 - cos (r - η - φ) ≤ 72 * ξ ^ 2 := by
  unfold cornerEps at hξ hη
  have hs : ξ ^ 2 ≤ ξ := by nlinarith [hξ.1, hξ.2]
  have hθ : |r - η - φ| ≤ η + 11 * ξ := by
    obtain ⟨hl, hu⟩ := abs_le.mp hp
    exact abs_le.mpr ⟨by linarith [hr.1, hξ.1], by linarith [hr.2, hη.1]⟩
  have hΩ : 1 - cos (r - η - φ) ≤ (η + 11 * ξ) ^ 2 / 2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := r - η - φ),
      sq_le_sq.mpr (hθ.trans (le_abs_self _))]
  have hc := (mul_le_of_le_one_right hC.1.le (sin_le_one φ)).trans hC.2
  have hineq : 18 / 10 * η ≤ ξ + 8 / 10 * (η + 11 * ξ) ^ 2 := by
    linarith only [hH, hΩ, mul_le_mul_of_nonneg_right hy.le hη.1,
      mul_le_mul_of_nonneg_right hA.le hξ.1,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (cos_le_one (r - η - φ)))]
  have hsmall : η + 11 * ξ ≤ 13 / 10000 := by linarith [hξ.2, hη.2]
  have he : η ≤ ξ := by
    have hn : 0 ≤ η + 11 * ξ := by linarith [hξ.1, hη.1]
    linarith only [hineq, mul_le_mul_of_nonneg_right hsmall hn, hξ.1]
  refine ⟨he, hθ.trans (by linarith), ?_⟩
  have hsq : (η + 11 * ξ) ^ 2 ≤ (12 * ξ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hη.1, hξ.1]) (by linarith) _
  linarith only [hsq, hΩ]

private theorem corner_increment {C s Z DA Dy EA Ey ξ η Ω : ℝ}
    (hc : CornerSlopes C s Z DA Dy EA Ey) (hξ : ξ ∈ Icc 0 cornerEps)
    (hΩ : Ω ∈ Icc 0 (72 * ξ ^ 2)) (hH : Dy * η - DA * ξ = C * Ω * s) :
    0 ≤ Ey * η - EA * ξ + C * Ω * Z := by
  let l := Ey / Dy
  let m := C * (Z + l * s)
  have hl : l * Dy = Ey := div_mul_cancel₀ Ey (by linarith [hc.dy_gt])
  have he : Ω ≤ 72 * cornerEps * ξ := by
    linarith only [hΩ.2, mul_le_mul_of_nonneg_right hξ.2 hξ.1]
  have herr : min m 0 * 72 * cornerEps * ξ ≤ m * Ω := calc
    _ = min m 0 * (72 * cornerEps * ξ) := by ring
    _ ≤ min m 0 * Ω := mul_le_mul_of_nonpos_left he (min_le_right _ _)
    _ ≤ m * Ω := mul_le_mul_of_nonneg_right (min_le_left _ _) hΩ.1
  have hm : 0 ≤ (-EA + l * DA + min m 0 * 72 * cornerEps) * ξ :=
    mul_nonneg hc.margin.le hξ.1
  have h : 0 ≤ (-EA + l * DA) * ξ + m * Ω := by linarith only [hm, herr]
  unfold m at h
  linarith only [h, congrArg (fun v => v * η) hl, congrArg (fun v => l * v) hH]

theorem corner_nonneg {C T t β r φ u a b ξ η Z : ℝ} (H E : CornerTrace ξ η)
    (hC : C ∈ Ioc 0 (8 / 5)) (ht : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000))
    (hβ : ∀ j ∈ Ioo 0 P_pi2, odeObj C T (C * cos T - 1) β ≤ odeObj C T (C * cos T - 1) j)
    (hξ : ξ ∈ Icc 0 cornerEps) (hη : η ∈ Icc 0 (2 * cornerEps))
    (hr : r - T ∈ Icc 0 (ξ ^ 2)) (hφ : |φ - T| ≤ 10 * cornerEps)
    (hu : |u| ≤ sin φ) (ha : CornerAngles a b (sin φ)) (hg : 0 < cornerGap T r φ u a b)
    (hH₀ : H.val 0 = 0)
    (hE₀ : E.val 0 = faceBase C t T 1 0 (C * sin T + odeRHS C T (C * cos T - 1)))
    (hH : H.val 1 = C * (1 - cos (r - η - φ)) * sin φ)
    (check : ∀ i ∈ Icc (0 : ℝ) 1, ∀ j ∈ Icc (0 : ℝ) 1,
      ∀ k ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      CornerSlopes C (sin φ) Z (H.dA i) (H.dy j) (E.dA k) (E.dy l)) :
    0 ≤ E.val 1 + C * (1 - cos (r - η - φ)) * Z := by
  have hp := corner_angle hξ.1 hr hφ hu ha hg
  have hc : CornerSlopes C (sin φ) Z (segmentAvg H.dA) (segmentAvg H.dy)
      (segmentAvg E.dA) (segmentAvg E.dy) := by
    obtain ⟨i, hi, h₁⟩ := segmentAvg_mem H.contA
    obtain ⟨j, hj, h₂⟩ := segmentAvg_mem H.contY
    obtain ⟨k, hk, h₃⟩ := segmentAvg_mem E.contA
    obtain ⟨l, hl, h₄⟩ := segmentAvg_mem E.contY
    rw [h₁, h₂, h₃, h₄]
    exact check i hi j hj k hk l hl
  have hstat := H.increment.symm
  rw [hH₀, sub_zero, hH] at hstat
  have hΩ := (corner_stationary hξ hη hr hp hC hc.da_lt hc.dy_gt hstat).2.2
  have hinc := corner_increment hc hξ ⟨sub_nonneg.mpr (cos_le_one _), hΩ⟩ hstat
  linarith only [hinc, E.increment, hE₀, contact_nonneg ht hβ]

end

end DelaunayDirect.SignChanges
