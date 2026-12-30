import DelaunayChains.LabelExtension.RunCoordinates
import DelaunayChains.LabelExtension.NumericAux
import DelaunayChains.NumericInterface

namespace DelaunayChains.LabelExtension.PositiveRun

open ODEModel Real Set

structure Anchored (R : PositiveRun) (N : LimitFigureBounds) : Prop where
  finish : R.g = N.g_star
  profile : EqOn R.t (N.tFam N.C_star) (Icc R.a R.g)

namespace Anchored

variable {R : PositiveRun} {N : LimitFigureBounds} (h : R.Anchored N)
include h

theorem shape (ha : -N.H ≤ R.a) : R.Shape := by
  have hg : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.1
  have hsub : Icc R.a R.g ⊆ J_anchor N.H :=
    Icc_subset_Icc ha (by linarith [h.finish, (abs_le.mp hg).2])
  have hreg := N.hrootA.2.2.1.1
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hl, hu⟩ := hsub hs
    exact ⟨by linarith [N.hH_root.2.1, one_le_pi_div_two],
      hu.trans_lt (by norm_num [g0_center])⟩
  · suffices ht : StrictAntiOn (N.tFam N.C_star) (J_anchor N.H) from
      (ht.mono hsub).congr h.profile.symm
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun s hs => (hreg s hs).2.2.2.continuousWithinAt) fun s hs => ?_
    have hm := interior_subset hs
    rw [((hreg s hm).2.2.2.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    exact ((N.hstrip_t _ N.hrootA.1 s hm).2.2.2.1).trans (by norm_num)
  · intro s hs
    rw [h.profile hs]
    exact N.hstrip_angles _ N.hrootA.1 s (hsub hs)

theorem shape_U (ha : R.a = j_arg N.wfun N.g_star N.q_star) :
    R.Shape ∧ -400 / 1000 ≤ R.a := by
  have hu : N.g_star + N.q_star - N.wfun N.q_star < 399 / 1000 :=
    (N.hstrip_u _ N.hrootA.2.1).2
  unfold j_arg at ha
  have hj : -400 / 1000 ≤ R.a := by linarith
  exact ⟨h.shape (by linarith [N.hH_bounds.1]), hj⟩

section Main

variable (ha : R.a = -N.H) (hY : R.site .long R.a = !₂[0, -1])
include ha hY

theorem initial_center (hr : (R.disk R.a).radius = N.H / R.t R.a) :
    (R.disk R.a).center =
      (sin N.H - N.H * ell (N.tFam N.C_star (-N.H)) / N.tFam N.C_star (-N.H)) •
        normal R.a := by
  have hm := left_mem_Icc.mpr R.ordered.le
  let t := R.t R.a
  have ht : N.tFam N.C_star (-N.H) = t := by
    unfold t
    rw [h.profile hm, ha]
  have ht₀ : 0 < t := lt_trans (by norm_num) (R.strip R.a hm).1
  have hp : sin (arcsin t) = t := R.sin_angle hm
  have hcos := N.hH_root.2.2
  have hunit := sin_sq_add_cos_sq N.H
  rw [hcos] at hunit
  rw [ht, ← sub_sub_cancel (R.site .long R.a) (R.disk R.a).center,
    R.radial .long R.a hm, hY, hr]
  change !₂[0, -1] - (N.H / t) • normal (R.a - arcsin t) =
    (sin N.H - N.H * ell t / t) • normal R.a
  rw [ha]
  ext k
  fin_cases k <;> simp [normal, cos_sub, sin_sub, hp, hcos, cos_arcsin, ell] <;> field_simp
  · ring
  · linear_combination t * hunit

theorem main_center_signs (hr : (R.disk R.a).radius = N.H / R.t R.a)
    {s : ℝ} (hs : s ∈ Icc R.a R.g) : 0 < x (R.disk s).center ∧ y (R.disk s).center < 0 :=
  (h.shape ha.ge).center_signs N.hgeom_init_center (h.initial_center ha hY hr) hs

theorem main_ordinates (he : MainEndOrdinates (R.site .short R.g) (R.site .long R.g))
    {s : ℝ} (hs : s ∈ Icc R.a R.g) :
    -76 / 1000 < y (R.site .short s) ∧ y (R.site .long s) < -817 / 1000 := by
  have hm := h.shape ha.ge
  refine ⟨he.short_lo.trans_le
    (hm.short_y_strictAntiOn.antitoneOn hs (right_mem_Icc.mpr R.ordered.le) hs.2),
    (hm.long_y_le_max hs).trans_lt (max_lt ?_ he.long_hi)⟩
  rw [hY]
  norm_num [y]

end Main
end Anchored
end DelaunayChains.LabelExtension.PositiveRun
