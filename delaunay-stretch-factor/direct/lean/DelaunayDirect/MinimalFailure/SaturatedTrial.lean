import DelaunayDirect.MinimalFailure.TrialDerivatives

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations Filter
open JumpPropagation (Saturated decrease)
open scoped Topology
noncomputable section

variable {V ε : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

namespace TightGuard

theorem angle_deriv (b t : ℝ) :
    HasDerivAt (fun x => x - b * sin x) (1 - b * cos t) t :=
  (hasDerivAt_id' t).fun_sub ((hasDerivAt_sin t).const_mul b)

theorem angle_deriv_pos {b t : ℝ} (hb : |b| ≤ 1) (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    0 < 1 - b * cos t := by
  have hc : |cos t| < 1 := by
    rw [abs_lt]
    constructor
    · simpa using cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
    · simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  apply sub_pos.mpr
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans_lt hc

theorem angle_strictMonoOn {b : ℝ} (hb : |b| ≤ 1) :
    StrictMonoOn (fun t => t - b * sin t) (Set.Ioo 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by fun_prop)
  intro t ht
  rw [(angle_deriv b t).deriv]
  exact angle_deriv_pos hb (interior_subset ht)

theorem angle_order {A B b c : ℝ} (hB : 0 < B) (hlt : B < A) (hA : A < π)
    (hb : |b| ≤ 1) (he : A - b * sin A = B - c * sin B) : c < b := by
  have hs := sin_pos_of_pos_of_lt_pi hB (hlt.trans hA)
  have lt : B - b * sin B < A - b * sin A :=
    angle_strictMonoOn hb ⟨hB, hlt.trans hA⟩ ⟨hB.trans hlt, hA⟩ hlt
  rw [he, sub_lt_sub_iff_left] at lt
  exact lt_of_mul_lt_mul_right lt hs.le

theorem endpoint_signs {z Z : ℝ} (sign : ε = 1 ∨ ε = -1)
    (hz : |z| ≤ 1) (hZ : |Z| ≤ 1) (hlt : ε * Z < ε * z) :
    (|z| = 1 → z = ε) ∧ (|Z| = 1 → Z = -ε) := by
  have ends {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (lt : y < x) :
      (|x| = 1 → x = 1) ∧ (|y| = 1 → y = -1) :=
    ⟨fun e => ((abs_eq zero_le_one).mp e).resolve_right ((abs_le.mp hy).1.trans_lt lt).ne',
     fun e => ((abs_eq zero_le_one).mp e).resolve_left (lt.trans_le (abs_le.mp hx).2).ne⟩
  rcases sign with rfl | rfl
  · rw [one_mul, one_mul] at hlt
    exact ends hz hZ hlt
  · rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff] at hlt
    rw [neg_neg]
    exact (ends hZ hz hlt).symm

end TightGuard

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true)
include h hV hi

theorem face_increment_at :
    let v := base p u
    v.inc i = v.ratio i.castSucc * sin (v.t i.castSucc) - v.ratio i.succ * sin (v.t i.succ) := by
  have hm := (step_at h.path i).1
  rw [hi, step] at hm
  exact (h.face_eq_fifteen hV hm).2.1

variable (sign : ε = 1 ∨ ε = -1) (tight : (base p u).inc i = ε * decrease u i)
include sign tight

theorem tight_eq_nineteen :
    let v := base p u
    v.t i.castSucc - ε * v.ratio i.castSucc * sin (v.t i.castSucc) =
      v.t i.succ - ε * v.ratio i.succ * sin (v.t i.succ) ∧
    ε * v.ratio i.succ < ε * v.ratio i.castSucc := by
  intro v
  obtain ⟨hs, hr, lt⟩ := h.tight_interior hi sign tight
  have hb : |ε * v.ratio i.castSucc| ≤ 1 := by
    rw [abs_mul, (abs_eq zero_le_one).mpr sign, one_mul]
    exact h.base_allowed.bound _
  have eq : v.t i.castSucc - ε * v.ratio i.castSucc * sin (v.t i.castSucc) =
      v.t i.succ - ε * v.ratio i.succ * sin (v.t i.succ) := by
    have hp := h.face_increment_at hV hi
    change v.inc i = ε * (v.t i.castSucc - v.t i.succ) at tight
    rcases sign with rfl | rfl <;> linarith only [hp, tight]
  exact ⟨eq, TightGuard.angle_order hr.2.2.1 lt hs.2.2.2.1 hb eq⟩

theorem tight_saturated_signs :
    let v := base p u
    (|v.ratio i.castSucc| = 1 → v.ratio i.castSucc = ε) ∧
    (|v.ratio i.succ| = 1 → v.ratio i.succ = -ε) :=
  TightGuard.endpoint_signs sign (h.base_allowed.bound _) (h.base_allowed.bound _)
    (h.tight_eq_nineteen hV hi sign tight).2

end ProjectedMaximum

namespace TrialVariation

theorem inward_lt {z l w : ℝ} (hz : |z| = 1) (hl : 0 < l) (hw : 0 < w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |z * l + -z * t / w| < l := by
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨l * w, mul_pos hl hw, ?_⟩
  intro t ht
  have pos := sub_pos.mpr ((div_lt_iff₀ hw).mpr ht.2)
  rw [neg_mul, neg_div, ← sub_eq_add_neg, mul_div_assoc, ← mul_sub,
    abs_mul, hz, one_mul, abs_of_pos pos]
  exact sub_lt_self _ (div_pos ht.1 hw)

end TrialVariation
open TrialVariation

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
include h hV

theorem inward_guard (hi : p[i] = true) {w σ : ℝ} (hw : 0 < w) (hσ : |σ| = 1)
    (side : σ = -(base p u).ratio i.castSucc ∨ σ = (base p u).ratio i.succ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |(base p u).inc i + σ * t / w| < decrease u i := by
  rcases (h.base_allowed.guard i hi).lt_or_eq with sl | eq
  · have lim : Tendsto (fun t => σ * t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero σ)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨l, small, large⟩ := exists_between sl
    exact (lim.eventually (slack_near small w)).mono fun _ ht => ht.trans_lt large
  obtain ⟨ε, sign, tight⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (base p u).inc i = ε * decrease u i := by
    rcases (abs_eq ((abs_nonneg _).trans_eq eq)).mp eq with e | e
    · exact ⟨1, .inl rfl, by rw [one_mul]; exact e⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_mul]; exact e⟩
  obtain ⟨src, dst⟩ := h.tight_saturated_signs hV hi sign tight
  have speed : σ = -ε := by
    rcases side with hs | hd
    · rw [hs, abs_neg] at hσ
      rw [hs, src hσ]
    · rw [hd] at hσ
      exact hd.trans (dst hσ)
  have hl : 0 < decrease u i := sub_pos.mpr (h.tight_interior hi sign tight).2.2
  rw [tight, speed]
  exact inward_lt ((abs_eq zero_le_one).mpr sign) hl hw

theorem saturated_admissible (e : Saturated u) :
    let n := h.trial_neighbors e.1
    let z := (base p u).ratio e.1.1.castSucc
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Admissible u n (-z * t) := by
  intro n z
  have hz : |-z| = 1 := by rw [abs_neg]; exact e.2
  have left := h.inward_guard hV n.left_face (h.cut_weight_pos e.1.1.castSucc) e.2
    (.inr (by rw [n.left_end]))
  have right := h.inward_guard hV n.right_face (h.cut_weight_pos e.1.1.succ) hz
    (.inl (by rw [n.right_start, ← h.base_allowed.common _ e.1.2]))
  filter_upwards [inward_lt e.2 zero_lt_one (h.trial_width e.1).1, left, right]
    with t ht hl hr
  refine ⟨?_, ?_, hr.le⟩
  · simpa only [mul_one] using ht.le
  · simpa only [neg_mul, neg_div, sub_neg_eq_add] using hl.le

theorem saturated_height (e : Saturated u) :
    let a := e.1.1
    let d := (decode (u a.castSucc)).2.h - (decode (u a.succ)).2.h
    0 < (base p u).ratio a.castSucc * d ∧ 0 < (base p u).ratio a.succ * d := by
  intro a d
  have hz := neg_ne_zero.mpr (abs_ne_zero.mp (e.2.trans_ne one_ne_zero))
  have ht := h.trial_ray_neg (h.trial_neighbors e.1) hV hz (h.saturated_admissible hV e)
  rw [neg_mul, neg_lt_zero] at ht
  rw [← h.base_allowed.common a e.1.2]
  exact ⟨ht, ht⟩

theorem saturated_face_heights (e : Saturated u) :
    let n := h.trial_neighbors e.1
    let height := fun i : Fin p.length => (decode (u i.castSucc)).2.h
    0 < (base p u).ratio e.1.1.castSucc * (height n.left - height n.right) := by
  intro n height
  have hm := (step_at h.path n.left).1
  rw [n.left_face, step] at hm
  have hh : height n.left = (decode (u n.left.succ)).2.h := (h.path.move hm).2.2.2.1
  rw [hh, n.left_end]
  dsimp only [height]
  rw [n.right_start]
  exact (h.saturated_height hV e).1

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
