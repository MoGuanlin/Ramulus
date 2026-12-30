import DelaunayDirect.MinimalFailure.FaceInterpolation
import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceDifferential
import DelaunayDirect.MinimalFailure.TightGuard

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations SuffixPrices
noncomputable section

variable {V δ ε : ℝ} {s r : PhysState}

theorem Scaled.abs_a_lt (hs : s.IsInterior) : |a s| < sin s.φ := by
  obtain ⟨_, _, ht, ht', _, lo, hi⟩ := hs
  have hp := sin_pos_of_pos_of_lt_pi ht ht'
  rw [cos_add] at lo
  rw [cos_sub] at hi
  rw [a, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
  constructor <;> linarith

namespace TightGuard

theorem coefficient_gt (hs : s.IsInterior) (hV : 0 < V) (sign : ε = 1 ∨ ε = -1) (δ : ℝ) :
    δ < Q V δ s.φ + ε * V * a s := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (abs_a_lt hs)
  have pos : 0 < sin s.φ + ε * a s := by rcases sign with rfl | rfl <;> linarith
  unfold Q
  linarith only [mul_pos hV pos]

theorem expand_identity (hs : s.IsInterior) (sign : ε = 1 ∨ ε = -1)
    (tight : r.φ - s.φ = ε * (s.t - r.t)) (V δ : ℝ) :
    let l := s.t - r.t
    Q V δ r.φ * cos s.t - Q V δ s.φ * cos r.t - ε * (V * s.h) * sin l =
      δ * cos s.t * (1 - cos l) - (Q V δ s.φ + ε * V * a s) * sin s.t * sin l := by
  intro l
  have hd : cos r.t = cos s.t * cos l + sin s.t * sin l := by
    rw [← cos_sub, show s.t - l = r.t from sub_sub_cancel _ _]
  have hφ : r.φ = s.φ + ε * l := by rw [← show r.φ - s.φ = ε * l from tight]; ring
  have he : cos (ε * l) = cos l ∧ sin (ε * l) = ε * sin l := by
    rcases sign with rfl | rfl <;> simp
  have ha : a s * sin s.t = s.h - cos s.φ * cos s.t :=
    div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1).ne'
  rw [Q, Q, hd, hφ, sin_add, he.1, he.2]
  linear_combination ε * V * sin l * ha

theorem half_angle {l : ℝ} (hl : 0 < l) (hp : l < π) :
    1 - cos l = tan (l / 2) * sin l := by
  have h : 0 < cos (l / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs := sin_two_mul (l / 2)
  have hc := cos_two_mul_eq_one_sub (l / 2)
  rw [two_mul, add_halves] at hs hc
  rw [hs, hc]
  linear_combination -2 * sin (l / 2) * tan_mul_cos h.ne'

theorem rhs_neg {A l T : ℝ} (hδ : 0 < δ) (hT : δ < T)
    (hl : 0 < l) (hlA : l < A) (hA : A < π) :
    δ * cos A * (1 - cos l) - T * sin A * sin l < 0 := by
  have hs := sin_pos_of_pos_of_lt_pi (hl.trans hlA) hA
  have hp := sin_pos_of_pos_of_lt_pi hl (hlA.trans hA)
  apply sub_neg.mpr
  rcases le_or_gt (cos A) 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ.le hc)
      (sub_nonneg.mpr (cos_le_one _))).trans_lt (mul_pos (mul_pos (hδ.trans hT) hs) hp)
  have hA' : A < π / 2 := lt_of_not_ge fun h =>
    hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith))
  have ht : cos A * tan (l / 2) < sin A := by
    rw [mul_comm, ← tan_mul_cos hc.ne']
    exact mul_lt_mul_of_pos_right
      (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) hA' (by linarith)) hc
  rw [half_angle hl (hlA.trans hA)]
  calc
    _ = δ * (cos A * tan (l / 2)) * sin l := by ring
    _ < δ * sin A * sin l := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht hδ) hp
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hT hs) hp

end TightGuard

namespace ProjectedMaximum

section

variable {p : List Bool} {u : Row p} {i : Fin p.length}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true) (sign : ε = 1 ∨ ε = -1)
  (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
include h hV hi

section
include sign tight

theorem tight_eq_fourteen (hne : (decode (u i.succ)).2.alpha ≠ (decode (u i.castSucc)).2.alpha) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let l := s.t - (decode (u i.succ)).2.t
    δ * cos s.t * (1 - cos l) - (Q V δ s.φ + ε * V * a s) * sin s.t * sin l = 0 := by
  intro δ s l
  let r := (decode (u i.succ)).2
  have hs : s.IsInterior := (h.tight_interior hi sign tight).1
  have eq := h.tight_identity hV hi sign tight hne
  change Q V δ s.φ * cos r.t - Q V δ r.φ * cos s.t +
    ε * (V * s.h) * (sin s.t * cos r.t - cos s.t * sin r.t) = 0 at eq
  rw [← sin_sub] at eq
  rw [← TightGuard.expand_identity (r := r) hs sign tight V δ]
  linear_combination -eq

theorem tight_alpha_at :
    (decode (u i.succ)).2.alpha = (decode (u i.castSucc)).2.alpha := by
  by_contra hne
  obtain ⟨hs, hr, hlt⟩ := h.tight_interior hi sign tight
  have gt := TightGuard.coefficient_gt hs (show 0 < V by linarith) sign
    (normalizedExcess V (start u) (moves p u) (finish u))
  have neg := TightGuard.rhs_neg (h.delta_mem hV).1 gt (sub_pos.mpr hlt)
    (sub_lt_self _ hr.2.2.1) hs.2.2.2.1
  exact neg.ne (h.tight_eq_fourteen hV hi sign tight hne)

end

theorem face_alpha_at :
    (decode (u i.succ)).2.alpha = (decode (u i.castSucc)).2.alpha := by
  rcases (h.base_allowed.guard i hi).lt_or_eq with sl | eq
  · exact h.slack_alpha_at hV i hi sl
  rcases (abs_eq ((abs_nonneg _).trans_eq eq)).mp eq with e | e
  · exact h.tight_alpha_at hV hi (ε := 1) (.inl rfl) (by rwa [one_mul])
  · exact h.tight_alpha_at hV hi (ε := -1) (.inr rfl) (by rwa [neg_one_mul])

end

variable {p : List Bool} {x y : Endpoint} {l : List MoveStep} {w : ℝ}
  (h : ProjectedMaximum V p x l y) (hV : 159 / 100 ≤ V)
include h hV

theorem face_eq_fifteen (hm : MoveStep.face w s r ∈ l) :
    r.alpha = s.alpha ∧ r.φ - s.φ = z s * sin s.t - z r * sin r.t ∧
      faceGain s r = s.t - r.t := by
  obtain ⟨u, rfl, rfl, rfl⟩ := represent h.path h.pattern
  obtain ⟨i, hi, _, rfl, rfl⟩ := face_occurrence hm
  have ha := h.face_alpha_at hV hi
  refine ⟨ha, ?_, by simp [faceGain, ha]⟩
  change (base p u).inc i = (base p u).ratio i.castSucc * sin ((base p u).t i.castSucc) -
    (base p u).ratio i.succ * sin ((base p u).t i.succ)
  rw [(h.ratio_at _).2, (h.ratio_at _).2]
  dsimp only [PhysState.alpha, decode, base] at ha ⊢
  linarith only [ha]

theorem strict_moves : ∀ m ∈ l,
    match m with
    | .face _ s r => r.t < s.t ∧ r.alpha = s.alpha
    | .trial _ _ s r => s.t < r.t := by
  intro m hm
  cases m with
  | face => exact ⟨h.face_strict hm, (h.face_eq_fifteen hV hm).1⟩
  | trial => exact h.shortest.trial_strict hm

open FaceInterpolation in
theorem face_interpolation (hm : MoveStep.face w s r ∈ l) :
    (∀ τ : ℝ, (point s r τ).alpha = s.alpha) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, (point s r τ).IsInterior) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IsFaceStep (point s r a) (point s r b)) := by
  have hf : IsFaceStep s r := (h.shortest.valid h.isEntry h.isExit hm).2
  have hn : Marked s → Marked r → False := h.shortest.no_marked_move hV hm
  exact ⟨alpha (h.face_eq_fifteen hV hm).1,
    fun _ hτ => interior (.of_physical hf.1) (.of_physical hf.2.1) hf.2.2.1 hn hτ,
    fun _ _ ha hab hb => subface hf hn ha hab hb⟩

end ProjectedMaximum

end
end DelaunayDirect.MinimalFailure
