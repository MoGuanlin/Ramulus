import DelaunayDirect.MinimalFailure.LocalFeasibility

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Filter
open scoped Topology
noncomputable section

namespace DirectionVariation

abbrev Entry := (ℝ × ℝ) × ℝ

def affine (ds : List Entry) (τ : ℝ) : List (ℝ × ℝ) :=
  ds.map fun j => (j.1.1, j.1.2 + τ * j.2)

theorem affine_zero (ds : List Entry) : affine ds 0 = ds.map Prod.fst := by
  simp [affine]

theorem scale_fixed (ds : List Entry) (τ : ℝ) :
    moment (fun _ => 1) (affine ds τ) = moment (fun _ => 1) (ds.map Prod.fst) := by
  simp only [moment, affine, List.map_map, Function.comp_def]

def weighted (f g : ℝ → ℝ) (ds : List Entry) (τ : ℝ) : ℝ :=
  (ds.map fun j => j.1.1 * f (j.1.2 + τ * j.2) * g j.2).sum

theorem weighted_one (f : ℝ → ℝ) (ds : List Entry) :
    weighted f (fun _ => 1) ds = fun τ => moment f (affine ds τ) := by
  funext τ
  simp [weighted, moment, affine, Function.comp_def]

theorem weighted_sin (g : ℝ → ℝ) (ds : List Entry) (τ : ℝ) :
    HasDerivAt (weighted sin g ds) (weighted cos (fun v => v * g v) ds τ) τ := by
  induction ds with
  | nil => exact hasDerivAt_const τ (0 : ℝ)
  | cons j ds ih =>
    have hφ := (hasDerivAt_mul_const (x := τ) j.2).const_add j.1.2
    apply (((hφ.sin.const_mul j.1.1).mul_const (g j.2)).fun_add ih).congr_deriv
    simp only [weighted, List.map_cons, List.sum_cons]
    ring

theorem weighted_cos (g : ℝ → ℝ) (ds : List Entry) (τ : ℝ) :
    HasDerivAt (weighted cos g ds) (-weighted sin (fun v => v * g v) ds τ) τ := by
  induction ds with
  | nil => simpa [weighted] using! hasDerivAt_const τ (0 : ℝ)
  | cons j ds ih =>
    have hφ := (hasDerivAt_mul_const (x := τ) j.2).const_add j.1.2
    apply (((hφ.cos.const_mul j.1.1).mul_const (g j.2)).fun_add ih).congr_deriv
    simp only [weighted, List.map_cons, List.sum_cons]
    ring

theorem sin_deriv (ds : List Entry) (τ : ℝ) :
    HasDerivAt (fun t => moment sin (affine ds t)) (weighted cos id ds τ) τ := by
  simpa only [weighted_one, mul_one] using! weighted_sin (fun _ => 1) ds τ

theorem cos_deriv (ds : List Entry) (τ : ℝ) :
    HasDerivAt (fun t => moment cos (affine ds t)) (-weighted sin id ds τ) τ := by
  simpa only [weighted_one, mul_one] using! weighted_cos (fun _ => 1) ds τ

theorem sin_second (ds : List Entry) (τ : ℝ) :
    HasDerivAt (deriv fun t => moment sin (affine ds t)) (-weighted sin (· ^ 2) ds τ) τ := by
  rw [funext fun t => (sin_deriv ds t).deriv]
  simpa only [sq, id] using weighted_cos id ds τ

theorem cos_second (ds : List Entry) (τ : ℝ) :
    HasDerivAt (deriv fun t => moment cos (affine ds t)) (-weighted cos (· ^ 2) ds τ) τ := by
  rw [funext fun t => (cos_deriv ds t).deriv]
  simpa only [sq, id] using (weighted_sin id ds τ).fun_neg

section Norm

variable {x c : ℝ → ℝ} {u dx dc ddx ddc : ℝ}

theorem norm_deriv (hx : HasDerivAt x dx u) (hc : HasDerivAt c dc u) (hp : 0 < x u) :
    HasDerivAt (fun t => √(x t ^ 2 + c t ^ 2))
      ((x u * dx + c u * dc) / √(x u ^ 2 + c u ^ 2)) u := by
  have hq : 0 < x u ^ 2 + c u ^ 2 := by positivity
  apply (((hx.fun_pow 2).fun_add (hc.fun_pow 2)).sqrt hq.ne').congr_deriv
  norm_num [mul_assoc]
  rw [← mul_add, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem norm_deriv_balanced (hx : HasDerivAt x dx u) (hc : HasDerivAt c dc u)
    (hp : 0 < x u) (hz : c u = 0) :
    HasDerivAt (fun t => √(x t ^ 2 + c t ^ 2)) dx u := by
  apply (norm_deriv hx hc hp).congr_deriv
  rw [hz, zero_mul, add_zero, zero_pow (by decide), add_zero, Real.sqrt_sq hp.le,
    mul_div_cancel_left₀ _ hp.ne']

theorem norm_second_balanced (hx : Differentiable ℝ x) (hc : Differentiable ℝ c)
    (hxx : HasDerivAt (deriv x) ddx u) (hcc : HasDerivAt (deriv c) ddc u)
    (hp : 0 < x u) (hz : c u = 0) :
    HasDerivAt (deriv fun t => √(x t ^ 2 + c t ^ 2)) (ddx + (deriv c u) ^ 2 / x u) u := by
  have hn := norm_deriv_balanced (hx u).hasDerivAt (hc u).hasDerivAt hp hz
  have he : √(x u ^ 2 + c u ^ 2) = x u := by
    rw [hz, zero_pow (by decide), add_zero, Real.sqrt_sq hp.le]
  have hnum := ((hx u).hasDerivAt.fun_mul hxx).fun_add ((hc u).hasDerivAt.fun_mul hcc)
  have hquot := hnum.fun_div hn (he.trans_ne hp.ne')
  refine (hquot.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(hx u).continuousAt.tendsto.eventually_const_lt hp] with t ht
    exact (norm_deriv (hx t).hasDerivAt (hc t).hasDerivAt ht).deriv
  · rw [he, hz]
    field_simp
    ring

end Norm

def horizontal (ds : List Entry) (τ : ℝ) : ℝ :=
  √(moment sin (affine ds τ) ^ 2 + moment cos (affine ds τ) ^ 2)

def meanVelocity (ds : List Entry) : ℝ :=
  weighted sin id ds 0 / moment sin (ds.map Prod.fst)

def centeredSum (ds : List Entry) : ℝ :=
  weighted sin (fun v => (v - meanVelocity ds) ^ 2) ds 0

def Nonconstant (ds : List Entry) : Prop := ¬ ∃ v, ∀ j ∈ ds, j.2 = v

theorem centered_expand (ds : List Entry) (b : ℝ) :
    weighted sin (fun v => (v - b) ^ 2) ds 0 =
      weighted sin (· ^ 2) ds 0 - 2 * b * weighted sin id ds 0 +
        b ^ 2 * moment sin (ds.map Prod.fst) := by
  induction ds with
  | nil => simp [weighted, moment]
  | cons j ds ih =>
    simp only [weighted, List.map_cons, List.sum_cons, moment_cons, zero_mul,
      add_zero, id_eq] at ih ⊢
    rw [ih]
    ring

variable {ds : List Entry}

theorem center_identity (hp : 0 < moment sin (ds.map Prod.fst)) :
    -weighted sin (· ^ 2) ds 0 + (weighted sin id ds 0) ^ 2 / moment sin (ds.map Prod.fst) =
      -centeredSum ds := by
  rw [centeredSum, centered_expand, meanVelocity]
  field_simp
  ring

theorem centered_pos (hw : ∀ d ∈ ds.map Prod.fst, 0 < d.1 * sin d.2)
    (hne : Nonconstant ds) : 0 < centeredSum ds := by
  let term (j : Entry) := j.1.1 * sin j.1.2 * (j.2 - meanVelocity ds) ^ 2
  have pos (j : Entry) (hj : j ∈ ds) : 0 < j.1.1 * sin j.1.2 :=
    hw j.1 (List.mem_map_of_mem hj)
  have nn : ∀ a ∈ ds.map term, 0 ≤ a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (pos j hj).le (sq_nonneg _)
  obtain ⟨j, hj, hv⟩ : ∃ j ∈ ds, j.2 ≠ meanVelocity ds := by
    by_contra! he
    exact hne ⟨_, he⟩
  have ht : 0 < term j := mul_pos (pos j hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))
  simpa only [centeredSum, weighted, zero_mul, add_zero, term] using
    ht.trans_le (List.single_le_sum nn (term j) (List.mem_map_of_mem hj))

theorem horizontal_differentiable_near (hp : 0 < moment sin (ds.map Prod.fst)) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (horizontal ds) t := by
  have hp₀ : 0 < moment sin (affine ds 0) := by rwa [affine_zero]
  filter_upwards [(sin_deriv ds 0).continuousAt.tendsto.eventually_const_lt hp₀] with t ht
  exact (norm_deriv (sin_deriv ds t) (cos_deriv ds t) ht).differentiableAt

theorem horizontal_deriv (hp : 0 < moment sin (ds.map Prod.fst))
    (hz : moment cos (ds.map Prod.fst) = 0) :
    HasDerivAt (horizontal ds) (weighted cos id ds 0) 0 :=
  norm_deriv_balanced (sin_deriv ds 0) (cos_deriv ds 0) (by rwa [affine_zero])
    (by rwa [affine_zero])

theorem horizontal_second (hp : 0 < moment sin (ds.map Prod.fst))
    (hz : moment cos (ds.map Prod.fst) = 0) :
    HasDerivAt (deriv (horizontal ds))
      (-weighted sin (· ^ 2) ds 0 +
        (weighted sin id ds 0) ^ 2 / moment sin (ds.map Prod.fst)) 0 := by
  have hx : Differentiable ℝ (fun t => moment sin (affine ds t)) :=
    fun t => (sin_deriv ds t).differentiableAt
  have hc : Differentiable ℝ (fun t => moment cos (affine ds t)) :=
    fun t => (cos_deriv ds t).differentiableAt
  have h := norm_second_balanced hx hc (sin_second ds 0) (cos_second ds 0)
    (by rwa [affine_zero]) (by rwa [affine_zero])
  rw [(cos_deriv ds 0).deriv, neg_sq, affine_zero] at h
  exact h

theorem horizontal_second_centered (hp : 0 < moment sin (ds.map Prod.fst))
    (hz : moment cos (ds.map Prod.fst) = 0) :
    HasDerivAt (deriv (horizontal ds)) (-centeredSum ds) 0 :=
  (horizontal_second hp hz).congr_deriv (center_identity hp)

theorem horizontal_second_neg (hp : 0 < moment sin (ds.map Prod.fst))
    (hz : moment cos (ds.map Prod.fst) = 0) (hw : ∀ d ∈ ds.map Prod.fst, 0 < d.1 * sin d.2)
    (hne : Nonconstant ds) : deriv (deriv (horizontal ds)) 0 < 0 := by
  rw [(horizontal_second_centered hp hz).deriv]
  exact neg_lt_zero.mpr (centered_pos hw hne)

end DirectionVariation
open DirectionVariation Coordinates

theorem Variations.objective_affine {p : List Bool} {r : Row p} {ds : List Entry} {τ : ℝ}
    (V δ : ℝ) (hd : directions (start r) (moves p r) (finish r) = affine ds τ) :
    objective V δ p r = totalFaceGain (moves p r) - V * horizontal ds τ -
      δ * moment (fun _ => 1) (ds.map Prod.fst) := by
  dsimp only [objective, S]
  rw [hd, scale_fixed, horizontal]

theorem ProjectedMaximum.direction_derivatives {V : ℝ} {pat : List Bool}
    {a c : Endpoint} {l : List MoveStep} (h : ProjectedMaximum V pat a l c)
    {ds : List Entry} (hd : ds.map Prod.fst = directions a l c) :
    HasDerivAt (horizontal ds) (weighted cos id ds 0) 0 ∧
    HasDerivAt (deriv (horizontal ds)) (-centeredSum ds) 0 ∧
    (Nonconstant ds → deriv (deriv (horizontal ds)) 0 < 0) := by
  obtain ⟨hp, hz, _⟩ := h.rotation_base
  rw [← hd] at hp hz
  refine ⟨horizontal_deriv hp hz, horizontal_second_centered hp hz, horizontal_second_neg hp hz ?_⟩
  rw [hd]
  intro d hmem
  obtain ⟨hw, hlo, hi⟩ := h.direction_pos hmem
  exact mul_pos hw (sin_pos_of_pos_of_lt_pi hlo hi)

end
end DelaunayDirect.MinimalFailure
