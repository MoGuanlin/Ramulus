module

public import DelaunayChains.LabelExtension.RunFrame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def conjPt : Pt ≃ₗᵢ[ℝ] Pt where
  toFun p := !₂[p 0, -p 1]
  invFun p := !₂[p 0, -p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]

@[simp] theorem x_conjPt (p : Pt) : x (conjPt p) = x p := rfl
@[simp] theorem y_conjPt (p : Pt) : y (conjPt p) = -y p := rfl
@[simp] theorem conjPt_conjPt (p : Pt) : conjPt (conjPt p) = p := conjPt.symm_apply_apply p

namespace PositiveRun

private theorem coord_deriv {f : ℝ → Pt} {v : Pt} {S : Set ℝ} {s : ℝ}
    (k : Fin 2) (h : HasDerivWithinAt f v S s) :
    HasDerivWithinAt (fun u => f u k) (v k) S s :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt s h

private theorem increasing {f v : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hd : ∀ s ∈ S, HasDerivWithinAt f (v s) S s) (hsub : Icc a b ⊆ S)
    (hv : ∀ s ∈ Ioo a b, 0 < v s) : StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
    (fun s hs => ((hd s (hsub hs)).mono hsub).continuousWithinAt)
    (fun s hs => (hd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)) ?_
  rwa [interior_Icc]

private theorem decreasing {f v : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hd : ∀ s ∈ S, HasDerivWithinAt f (v s) S s) (hsub : Icc a b ⊆ S)
    (hv : ∀ s ∈ Ioo a b, v s < 0) : StrictAntiOn f (Icc a b) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
    (fun s hs => ((hd s (hsub hs)).mono hsub).continuousWithinAt)
    (fun s hs => (hd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)) ?_
  rwa [interior_Icc]

variable (R : PositiveRun) {s : ℝ}

structure Shape : Prop where
  time : ∀ s ∈ Icc R.a R.g, s ∈ Ioo (-(π / 2)) 0
  profile : StrictAntiOn R.t (Icc R.a R.g)
  angles : ∀ s ∈ Icc R.a R.g,
    let p := arcsin (R.t s)
    25 / 100 < sin (s + p) ∧ sin (s + p) < 34 / 100 ∧
    93 / 100 < cos (s + p) ∧ 7 / 10 < -sin (s - p) ∧
    (-400 / 1000 ≤ s → 4 / 10 < cos (s - p))

theorem site_coord_deriv (i : RunSite) (k : Fin 2) (s : ℝ) (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (fun u => R.site i u k)
      (i.velocity s (arcsin (R.t s)) (R.disk s).radius k) (Icc R.a R.g) s :=
  coord_deriv k (R.site_deriv i s hs)

theorem center_coord_deriv (k : Fin 2) (s : ℝ) (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (fun u => (R.disk u).center k) (R.rate s * normal s k) (Icc R.a R.g) s :=
  coord_deriv k (R.center_deriv s hs)

theorem cos_angle_pos (hs : s ∈ Icc R.a R.g) : 0 < cos (arcsin (R.t s)) := by
  obtain ⟨hl, hu⟩ := R.angle_bounds hs
  exact cos_pos_of_mem_Ioo ⟨by linarith, hu⟩

theorem speeds_pos (hs : s ∈ Icc R.a R.g) :
    0 < (R.disk s).radius * (1 / cos (arcsin (R.t s)) - 1) ∧
    0 < (R.disk s).radius * (1 / cos (arcsin (R.t s)) + 1) := by
  obtain ⟨hl, hu⟩ := R.angle_bounds hs
  have hc := R.cos_angle_pos hs
  have hc' : cos (arcsin (R.t s)) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hu.le (by linarith)
  exact ⟨mul_pos (R.disk s).radius_pos (sub_pos.mpr (one_lt_one_div hc hc')),
    mul_pos (R.disk s).radius_pos (add_pos (one_div_pos.mpr hc) zero_lt_one)⟩

theorem radius_strictAntiOn : StrictAntiOn (fun s => (R.disk s).radius) (Icc R.a R.g) := by
  refine decreasing R.radius_deriv Subset.rfl fun s hs => ?_
  have hm := Ioo_subset_Icc_self hs
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (R.rate_pos s hm)) (R.cos_angle_pos hm)

private theorem long_y_increasing {a b : ℝ} (hsub : Icc a b ⊆ Icc R.a R.g)
    (hc : ∀ s ∈ Ioo a b, 0 < cos (s - arcsin (R.t s))) :
    StrictMonoOn (fun s => y (R.site .long s)) (Icc a b) := by
  refine increasing (R.site_coord_deriv .long 1) hsub fun s hs => ?_
  exact mul_pos (R.speeds_pos (hsub (Ioo_subset_Icc_self hs))).2 (hc s hs)

namespace Shape

variable {R} (h : R.Shape)
include h

theorem site_x_strictMonoOn (i : RunSite) :
    StrictMonoOn (fun s => x (R.site i s)) (Icc R.a R.g) := by
  refine increasing (R.site_coord_deriv i 0) Subset.rfl fun s hs => ?_
  have hm := Ioo_subset_Icc_self hs
  obtain ⟨ha, _, _, hb, _⟩ := h.angles s hm
  cases i with
  | short =>
    simpa [RunSite.velocity, tangent] using
      mul_pos (R.speeds_pos hm).1 (lt_trans (by norm_num) ha)
  | long =>
    simpa [RunSite.velocity, tangent] using
      mul_pos (R.speeds_pos hm).2 (lt_trans (by norm_num) hb)

theorem short_y_strictAntiOn :
    StrictAntiOn (fun s => y (R.site .short s)) (Icc R.a R.g) := by
  refine decreasing (R.site_coord_deriv .short 1) Subset.rfl fun s hs => ?_
  have hm := Ioo_subset_Icc_self hs
  have hc := (h.angles s hm).2.2.1
  simpa [RunSite.velocity, tangent] using
    mul_neg_of_pos_of_neg (R.speeds_pos hm).1 (neg_lt_zero.mpr (lt_trans (by norm_num) hc))

theorem center_x_strictMonoOn :
    StrictMonoOn (fun s => x (R.disk s).center) (Icc R.a R.g) := by
  refine increasing (R.center_coord_deriv 0) Subset.rfl fun s hs => ?_
  have hm := Ioo_subset_Icc_self hs
  obtain ⟨hl, hu⟩ := h.time s hm
  exact mul_pos (R.rate_pos s hm) (cos_pos_of_mem_Ioo ⟨hl, hu.trans pi_div_two_pos⟩)

theorem center_y_strictAntiOn :
    StrictAntiOn (fun s => y (R.disk s).center) (Icc R.a R.g) := by
  refine decreasing (R.center_coord_deriv 1) Subset.rfl fun s hs => ?_
  have hm := Ioo_subset_Icc_self hs
  obtain ⟨hl, hu⟩ := h.time s hm
  exact mul_neg_of_pos_of_neg (R.rate_pos s hm) (sin_neg_of_neg_of_neg_pi_lt hu (by linarith))

theorem beta_mem (hs : s ∈ Icc R.a R.g) : s - arcsin (R.t s) ∈ Ioo (-π) 0 := by
  obtain ⟨hl, hu⟩ := h.time s hs
  obtain ⟨hp, hp'⟩ := R.angle_bounds hs
  constructor <;> linarith

theorem beta_strictMonoOn :
    StrictMonoOn (fun s => s - arcsin (R.t s)) (Icc R.a R.g) := by
  intro s hs u hu hsu
  have hp := arcsin_le_arcsin (h.profile hs hu hsu).le
  dsimp
  linarith

theorem cos_beta_strictMonoOn :
    StrictMonoOn (fun s => cos (s - arcsin (R.t s))) (Icc R.a R.g) := by
  intro s hs u hu hsu
  have hb : s - arcsin (R.t s) < u - arcsin (R.t u) := h.beta_strictMonoOn hs hu hsu
  simpa only [cos_neg] using cos_lt_cos_of_nonneg_of_le_pi
    (neg_nonneg.mpr (h.beta_mem hu).2.le) (neg_le.mpr (h.beta_mem hs).1.le) (neg_lt_neg hb)

theorem long_y_le_max (hs : s ∈ Icc R.a R.g) :
    y (R.site .long s) ≤ max (y (R.site .long R.a)) (y (R.site .long R.g)) := by
  rcases le_or_gt (cos (s - arcsin (R.t s))) 0 with hc | hc
  · have hsub : Icc R.a s ⊆ Icc R.a R.g := Icc_subset_Icc le_rfl hs.2
    have hdec : StrictAntiOn (fun u => y (R.site .long u)) (Icc R.a s) := by
      refine decreasing (R.site_coord_deriv .long 1) hsub fun u hu => ?_
      have hm := hsub (Ioo_subset_Icc_self hu)
      exact mul_neg_of_pos_of_neg (R.speeds_pos hm).2
        ((h.cos_beta_strictMonoOn hm hs hu.2).trans_le hc)
    exact le_max_of_le_left
      (hdec.antitoneOn (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1)
  · have hsub : Icc s R.g ⊆ Icc R.a R.g := Icc_subset_Icc hs.1 le_rfl
    have hinc := R.long_y_increasing hsub fun _ hu =>
      hc.trans (h.cos_beta_strictMonoOn hs (hsub (Ioo_subset_Icc_self hu)) hu.1)
    exact le_max_of_le_right
      (hinc.monotoneOn (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2)

theorem center_signs {c : ℝ} (hc : 0 < c) (he : (R.disk R.a).center = c • normal R.a)
    (hs : s ∈ Icc R.a R.g) : 0 < x (R.disk s).center ∧ y (R.disk s).center < 0 := by
  have ha := left_mem_Icc.mpr R.ordered.le
  obtain ⟨hl, hu⟩ := h.time R.a ha
  refine ⟨lt_of_lt_of_le ?_ (h.center_x_strictMonoOn.monotoneOn ha hs hs.1),
    lt_of_le_of_lt (h.center_y_strictAntiOn.antitoneOn ha hs hs.1) ?_⟩
  · rw [he]
    exact mul_pos hc (cos_pos_of_mem_Ioo ⟨hl, hu.trans pi_div_two_pos⟩)
  · rw [he]
    exact mul_neg_of_pos_of_neg hc (sin_neg_of_neg_of_neg_pi_lt hu (by linarith))

theorem conj_site_x_strictMonoOn (i : RunSite) :
    StrictMonoOn (fun s => x (conjPt (R.site i s))) (Icc R.a R.g) :=
  h.site_x_strictMonoOn i

theorem conj_short_y_strictMonoOn :
    StrictMonoOn (fun s => y (conjPt (R.site .short s))) (Icc R.a R.g) :=
  h.short_y_strictAntiOn.neg

theorem conj_long_y_strictAntiOn (ha : -400 / 1000 ≤ R.a) :
    StrictAntiOn (fun s => y (conjPt (R.site .long s))) (Icc R.a R.g) := by
  refine (R.long_y_increasing Subset.rfl ?_).neg
  intro s hs
  exact lt_trans (by norm_num) ((h.angles s (Ioo_subset_Icc_self hs)).2.2.2.2 (ha.trans hs.1.le))

theorem conj_center_x_strictMonoOn :
    StrictMonoOn (fun s => x (conjPt (R.disk s).center)) (Icc R.a R.g) :=
  h.center_x_strictMonoOn

theorem conj_center_y_strictMonoOn :
    StrictMonoOn (fun s => y (conjPt (R.disk s).center)) (Icc R.a R.g) :=
  h.center_y_strictAntiOn.neg

end Shape
end PositiveRun
end DelaunayChains.LabelExtension
