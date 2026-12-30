import DelaunayChains.LabelExtension.ProductLeafData
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.LevelComparison
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.ProjectionBounds
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BoundaryProducts

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

theorem norm_horizontal : ‖(!₂[1, 0] : Pt)‖ = 1 := by
  simpa [normal] using norm_normal 0

theorem inner_horizontal (X : Pt) : ⟪X, (!₂[1, 0] : Pt)⟫_ℝ = x X := by
  simp [inner_coordinates, x, y]

theorem projectionGap_horizontal (X : Pt) (a : ℝ) :
    projectionGap !₂[1, 0] X a = K₀ * x X - a := by
  rw [projectionGap, inner_horizontal, norm_horizontal, one_mul]

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {P : UnitPeriod N}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  {τ d : Pt} {κ : ℝ} (h : P.Tests τ) (hk : PeriodScaleBounds κ)
  (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)
  {c c' : BoundaryCurve} {l r u v s : ℝ} {D : Pt}

local notation "Ψ" => boundaryLabel M F G h hk hj ho
local notation "Z" => curvePoint M P τ κ
local notation "B" => curveValue M F G κ
local notation "V" => curveTangent M P

include hj in
theorem curvePoint_nextFamily {i j : Option (Fin 4)} (hn : BoundaryCurve.NextFamily i j) :
    Z (i, 1) 1 = Z (j, 2) 0 ∧ Z (i, 2) 1 = Z (j, 0) 0 := by
  cases j with
  | none => exact False.elim hn
  | some j =>
    cases i with
    | none =>
      change j = 0 at hn
      subst j
      simp [curvePoint, rootPoint, UnitPeriod.curvePoint, M.short_end, M.long_end, P.long_start]
    | some i =>
      change j.val = i.val + 1 at hn
      have hE := hj.periodMap_one_entry .short
      have hB := hj.periodMap_one_entry .long
      simp only [Switch.entry] at hE hB
      simp [curvePoint, UnitPeriod.curvePoint, hn, periodMap_add, P.long_start, hE, hB]

include hj in
theorem curvePoint_follows (hf : c.Follows c') : Z c 1 = Z c' 0 := by
  rcases c with ⟨i, a⟩
  rcases c' with ⟨j, b⟩
  simp only [BoundaryCurve.Follows] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨hn, hab⟩
  · cases i
    · simp [curvePoint, rootPoint, M.short_start, Central.endpoint]
    · simp [curvePoint, UnitPeriod.curvePoint, P.short_start]
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (M.curvePoint_nextFamily hj hn).1
    · exact (M.curvePoint_nextFamily hj hn).2

include h hk hj ho in
theorem curveValue_follows (hf : c.Follows c') : B c 1 = B c' 0 := by
  rw [← M.boundaryLabel_curvePoint F G h hk hj ho c (right_mem_Icc.mpr zero_le_one),
    ← M.boundaryLabel_curvePoint F G h hk hj ho c' (left_mem_Icc.mpr zero_le_one),
    M.curvePoint_follows hj hf]

theorem comparesOn_curve_of_projection
    (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hJ : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hp : ProjectionTest (V c) (min l u) (max r v) D) :
    ComparesOn Ψ (Z c '' Icc l r) (Z c '' Icc u v) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [M.boundaryLabel_curvePoint F G h hk hj ho c (hI hs),
    M.boundaryLabel_curvePoint F G h hk hj ho c (hJ ht)]
  obtain ⟨hl, hr⟩ := (Icc_subset_Icc_iff (hs.1.trans hs.2)).mp hI
  obtain ⟨hu, hv⟩ := (Icc_subset_Icc_iff (ht.1.trans ht.2)).mp hJ
  exact (M.curveMotion F G τ hk.pos c).dist_le_of_projection
    (Icc_subset_Icc (le_min hl hu) (max_le hr hv)) hp
    (Icc_subset_Icc (min_le_left ..) (le_max_left ..) hs)
    (Icc_subset_Icc (min_le_right ..) (le_max_right ..) ht)

def joinTest (P : UnitPeriod N) (c c' : BoundaryCurve) (l v : ℝ) (D : Pt) : Prop :=
  c.Follows c' ∧ ProjectionTest (M.curveTangent P c) l 1 D ∧
    ProjectionTest (M.curveTangent P c') 0 v D

theorem comparesOn_curves_of_follows
    (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hJ : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hp : M.joinTest P c c' l v D) :
    ComparesOn Ψ (Z c '' Icc l r) (Z c' '' Icc u v) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [M.boundaryLabel_curvePoint F G h hk hj ho c (hI hs),
    M.boundaryLabel_curvePoint F G h hk hj ho c' (hJ ht)]
  exact (M.curveMotion F G τ hk.pos c).dist_le_of_join_projection
    (M.curveMotion F G τ hk.pos c') (M.curvePoint_follows hj hp.1)
    (M.curveValue_follows F G h hk hj ho hp.1)
    (hI (left_mem_Icc.mpr (hs.1.trans hs.2))).1 (hJ (right_mem_Icc.mpr (ht.1.trans ht.2))).2
    hp.2.1 hp.2.2 ⟨hs.1, (hI hs).2⟩ ⟨(hJ ht).1, ht.2⟩

theorem comparesOn_curves_of_join
    (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hJ : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hp : M.joinTest P c c' l v D ∨ M.joinTest P c' c u r D) :
    ComparesOn Ψ (Z c '' Icc l r) (Z c' '' Icc u v) := by
  rcases hp with hp | hp
  · exact M.comparesOn_curves_of_follows F G h hk hj ho hI hJ hp
  · exact (M.comparesOn_curves_of_follows F G h hk hj ho hJ hI hp).symm

theorem curve_axial_start (hc : c = (none, 0) ∨ c = (none, 2)) :
    Z c 0 ∈ axialRays ∧ B c 0 = 0 := by
  rcases hc with rfl | rfl
  · simp [curvePoint, rootPoint, axialRays, curveValue, rootValue]
  · simp [curvePoint, rootPoint, M.long_start, axialRays, Central.apex, x, y,
      curveValue, rootValue, PositiveRun.ShortLabel.along, F.start, M.start_height]

include hk in
theorem curveValue_le_horizontal (hc : c = (none, 0) ∨ c = (none, 2))
    (hI : Icc 0 r ⊆ Icc (0 : ℝ) 1) (hp : ProjectionTest (V c) 0 r !₂[1, 0])
    (hs : s ∈ Icc 0 r) : |B c s| ≤ K₀ * x (Z c s) := by
  obtain ⟨ha, hb⟩ := M.curve_axial_start F G (τ := τ) (κ := κ) hc
  have hm := M.curveMotion F G τ hk.pos c
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  have hgap := (hm.strictMonoOn_projectionGap hI hp).monotoneOn h₀ hs hs.1
  rw [projectionGap_horizontal, projectionGap_horizontal, ha.1, hb, mul_zero, sub_zero] at hgap
  rw [abs_of_nonneg (hb.ge.trans (hm.strictMonoOn_value.monotoneOn (hI h₀) (hI hs) hs.1))]
  exact sub_nonneg.mp hgap

theorem comparesOn_curve_rays_of_projection (hc : c = (none, 0) ∨ c = (none, 2))
    (hI : Icc 0 r ⊆ Icc (0 : ℝ) 1) (hp : ProjectionTest (V c) 0 r !₂[1, 0]) :
    ComparesOn Ψ (Z c '' Icc 0 r) axialRays := by
  rintro _ ⟨s, hs, rfl⟩ Y hY
  rw [M.boundaryLabel_curvePoint F G h hk hj ho c (hI hs), M.boundaryLabel_rays F G h hk hj ho hY,
    Pi.zero_apply, Real.dist_eq, sub_zero]
  have hd : dist (x (Z c s)) (x Y) ≤ dist (Z c s) Y := PiLp.dist_apply_le _ _ 0
  rw [hY.1, Real.dist_eq, sub_zero] at hd
  exact (M.curveValue_le_horizontal F G hk hc hI hp hs).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) K₀.coe_nonneg)

theorem long_midpoint_x_gt :
    895 / 1000 < x (M.run.normalizedTangent .long (1 / 16)) := by
  let t := curveParam M.run.a M.run.g (1 / 16)
  have ht : t ∈ Icc M.run.a M.run.g := curveParam_mem M.run.ordered (by norm_num)
  have hl : 14 / 10 ≤ -2 * t := by
    unfold t curveParam
    linarith only [M.start, M.run.span, N.hH_bounds.1]
  have hu : -2 * t ≤ 2 * N.H := by linarith only [ht.1, M.start]
  have hs : 94 / 100 < sin (-2 * t) := by
    refine lt_of_lt_of_le ?_ (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos])
      (hu.trans (Central.angle_lt N).le) hl)
    exact lt_trans (by norm_num) (sin_gt_sub_cube (by norm_num))
  have hc : 9 / 100 < cos (-2 * t) := by
    refine lt_of_lt_of_le ?_ (cos_le_cos_of_nonneg_of_le_pi (by linarith only [hl])
      ((Central.angle_lt N).trans (half_lt_self pi_pos)).le hu)
    rw [cos_two_mul, N.hH_root.2.2]
    linarith only [(sq_lt_sq₀ (by norm_num) N.hH_root.1.le).mpr N.hH_bounds.1]
  obtain ⟨ha, _, hb, _⟩ := (M.anchored.shape M.start.ge).angles t ht
  change _ < -sin (t - arcsin (M.run.t t))
  rw [← sin_neg, show -(t - arcsin (M.run.t t)) = -2 * t + (t + arcsin (M.run.t t)) by ring,
    sin_add]
  exact lt_trans (by norm_num) (add_lt_add
    (mul_lt_mul_of_pos hs hb (by norm_num) (by linarith only [hb]))
    (mul_lt_mul_of_pos hc ha (by norm_num) (by linarith only [ha])))

theorem axial_projectionTest (hc : c = (none, 0) ∨ c = (none, 2)) :
    ProjectionTest (V c) 0 (1 / 8) !₂[1, 0] := by
  have hx : 895 / 1000 < x (V c (1 / 16)) := by
    rcases hc with rfl | rfl
    · change _ < cos (-(curveParam 0 (2 * N.H) (1 / 16)))
      rw [cos_neg, Central.right_param, show 2 * N.H * (1 / 16) = N.H / 8 by ring]
      refine lt_of_lt_of_le ?_ one_sub_sq_div_two_le_cos
      have hu : N.H / 8 < 1 / 10 := by linarith only [N.hH_bounds.2]
      have hsq := (sq_lt_sq₀ (div_nonneg N.hH_root.1.le (by norm_num)) (by norm_num)).mpr hu
      linarith only [hsq]
    · exact M.long_midpoint_x_gt
  refine ⟨by rw [norm_horizontal]; exact zero_lt_one, ?_⟩
  rw [norm_horizontal, inner_horizontal, show (0 + 1 / 8 : ℝ) / 2 = 1 / 16 by norm_num,
    show (K₀ : ℝ) = 13 / 10 by norm_num [K₀]]
  linarith only [hx]

theorem comparesOn_axial_eighth (hc : c = (none, 0) ∨ c = (none, 2)) :
    ComparesOn Ψ (Z c '' Icc 0 (1 / 8)) axialRays :=
  M.comparesOn_curve_rays_of_projection F G h hk hj ho hc
    (Icc_subset_Icc le_rfl (by norm_num)) (M.axial_projectionTest hc)

end MainRun
end DelaunayChains.LabelExtension
