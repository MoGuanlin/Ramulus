import DelaunayChains.LabelExtension.PieceLabels

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

theorem hasDerivAt_tangent (s : ℝ) : HasDerivAt tangent (-normal s) s := by
  have he : tangent = fun t => (-sin t) • (!₂[1, 0] : Pt) + cos t • (!₂[0, 1] : Pt) := by
    ext t i
    fin_cases i <;> simp [tangent]
  rw [he]
  refine (((hasDerivAt_sin s).neg.smul_const _).fun_add
    ((hasDerivAt_cos s).smul_const _)).congr_deriv ?_
  ext i
  fin_cases i <;> simp [normal]

theorem inner_tangent_tangent (s t : ℝ) : ⟪tangent s, tangent t⟫_ℝ = cos (s - t) := by
  simp [tangent, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]
  ring

namespace PositiveRun

variable (R : PositiveRun) {s : ℝ}

theorem hasDerivWithinAt_chord_length (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (fun t => 2 * ((R.disk t).radius * R.t t))
      (-2 * (R.disk s).radius) (Icc R.a R.g) s := by
  have hd := ((R.site_deriv .short s hs).fun_sub (R.site_deriv .long s hs)).inner ℝ
    (hasDerivAt_tangent s).hasDerivWithinAt
  refine (hd.congr_of_mem ?_ hs).congr_deriv ?_
  · intro t ht
    rw [R.site_sub ht, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_tangent,
      one_pow, mul_one]
  · rw [R.site_sub hs, real_inner_smul_left, inner_neg_right, inner_tangent_normal,
      sub_self, sin_zero, neg_zero, mul_zero, zero_add, inner_sub_left,
      RunSite.velocity, RunSite.velocity, real_inner_smul_left, real_inner_smul_left,
      inner_neg_left, inner_tangent_tangent, inner_tangent_tangent, add_sub_cancel_left,
      sub_right_comm s _ s, sub_self, zero_sub, cos_neg]
    have hc := (R.cos_angle_pos hs).ne'
    field_simp
    ring

def speed (i : RunSite) (s : ℝ) : ℝ :=
  ‖i.velocity s (arcsin (R.t s)) (R.disk s).radius‖

theorem speed_short (hs : s ∈ Icc R.a R.g) :
    R.speed .short s = (R.disk s).radius * (1 / cos (arcsin (R.t s)) - 1) := by
  rw [speed, RunSite.velocity, norm_smul, norm_neg, norm_tangent, mul_one,
    Real.norm_of_nonneg (R.speeds_pos hs).1.le]

theorem speed_long (hs : s ∈ Icc R.a R.g) :
    R.speed .long s = (R.disk s).radius * (1 / cos (arcsin (R.t s)) + 1) := by
  rw [speed, RunSite.velocity, norm_smul, norm_tangent, mul_one,
    Real.norm_of_nonneg (R.speeds_pos hs).2.le]

theorem speed_pos (i : RunSite) (hs : s ∈ Icc R.a R.g) : 0 < R.speed i s := by
  cases i
  · rw [R.speed_short hs]; exact (R.speeds_pos hs).1
  · rw [R.speed_long hs]; exact (R.speeds_pos hs).2

namespace ShortLabel

variable {R} {b : ℝ} (F : R.ShortLabel b)

theorem hasDerivWithinAt_along (i : RunSite) (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (F.along i) (R.speed i s) (Icc R.a R.g) s := by
  cases i with
  | short => rw [R.speed_short hs]; exact F.deriv s hs
  | long =>
    rw [R.speed_long hs, along]
    exact ((F.deriv s hs).fun_sub (R.hasDerivWithinAt_chord_length hs)).congr_deriv (by ring)

theorem strictMonoOn_along (i : RunSite) : StrictMonoOn (F.along i) (Icc R.a R.g) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..) (F.continuousOn_along i)
    (fun _ hs => (F.hasDerivWithinAt_along i (interior_subset hs)).mono interior_subset)
    (fun _ hs => R.speed_pos i (interior_subset hs))

theorem start_lt_end : b < F.value R.g := by
  refine lt_of_eq_of_lt F.start.symm ?_
  exact F.strictMonoOn_along .short (left_mem_Icc.mpr R.ordered.le)
    (right_mem_Icc.mpr R.ordered.le) R.ordered

theorem along_bounds (hb : b = 2 * ((R.disk R.a).radius * R.t R.a))
    (i : RunSite) (hs : s ∈ Icc R.a R.g) : F.along i s ∈ Icc 0 (F.value R.g) := by
  have h₀ : F.along .long R.a = 0 := by simp only [along, F.start, hb, sub_self]
  have hl := ((F.strictMonoOn_along .long).monotoneOn.mapsTo_Icc hs).1
  rw [h₀] at hl
  have hu := ((F.strictMonoOn_along .short).monotoneOn.mapsTo_Icc hs).2
  have hle := sub_nonneg.mp ((F.along_sub hs).symm ▸ dist_nonneg)
  cases i
  · exact ⟨hl.trans hle, hu⟩
  · exact ⟨hl, hle.trans hu⟩

theorem growth_lt (hr : R.Shape) :
    93 / 100 * (F.value R.g - b) < y (R.site .short R.a) - y (R.site .short R.g) := by
  let f := fun s => y (R.site .short s) + 93 / 100 * F.value s
  have hd (s : ℝ) (hs : s ∈ Icc R.a R.g) :
      HasDerivWithinAt f (R.speed .short s * (93 / 100 - cos (s + arcsin (R.t s))))
        (Icc R.a R.g) s := by
    refine ((R.site_coord_deriv .short 1 s hs).fun_add
      ((F.deriv s hs).const_mul (93 / 100))).congr_deriv ?_
    rw [R.speed_short hs]
    simp [RunSite.velocity, tangent]
    ring
  have hm : StrictAntiOn f (Icc R.a R.g) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_neg_of_pos_of_neg (R.speed_pos .short (interior_subset hs))
        (sub_neg.mpr (hr.angles s (interior_subset hs)).2.2.1))
  have he := hm (left_mem_Icc.mpr R.ordered.le) (right_mem_Icc.mpr R.ordered.le) R.ordered
  unfold f at he
  rw [F.start] at he
  linarith only [he]

end ShortLabel
end PositiveRun
end DelaunayChains.LabelExtension
