import DelaunayChains.LabelExtension.BallBounds
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.LevelComparison
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BoundaryProducts
import DelaunayChains.LabelExtension.LabelBounds

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

structure ProductBall where
  point : Pt
  value : ℝ
  radius : ℝ

namespace ProductBall

def Covers (p : ProductBall) (f : Pt → ℝ) (A : Set Pt) : Prop :=
  ∀ X ∈ A, dist X p.point ≤ p.radius ∧ dist (f X) p.value ≤ p.radius

def test (p q : ProductBall) : Prop :=
  |p.value - q.value| + p.radius + q.radius <
    K₀ * (dist p.point q.point - p.radius - q.radius)

def rayTest (p : ProductBall) : Prop :=
  |p.value| + p.radius < K₀ * (rayDistance p.point - p.radius)

variable {p q : ProductBall} {f : Pt → ℝ} {A B : Set Pt}

theorem Covers.comparesOn (hp : p.Covers f A) (hq : q.Covers f B) (ht : p.test q) :
    ComparesOn f A B := by
  intro X hX Y hY
  obtain ⟨hx, hf⟩ := hp X hX
  obtain ⟨hy, hg⟩ := hq Y hY
  have hb := dist_triangle4_right (f X) (f Y) p.value q.value
  rw [Real.dist_eq p.value q.value] at hb
  refine le_trans ?_ (ht.le.trans (mul_le_mul_of_nonneg_left ?_ K₀.coe_nonneg))
  · linarith only [hb, hf, hg]
  · linarith only [dist_triangle4_left X Y p.point q.point, hx, hy]

theorem Covers.comparesOn_rays (hp : p.Covers f A) (hf : EqOn f 0 axialRays)
    (ht : p.rayTest) : ComparesOn f A axialRays := by
  intro X hX Y hY
  have hy : Covers ⟨Y, 0, 0⟩ f {Y} := by
    rintro _ rfl
    simp [hf hY]
  refine hp.comparesOn hy ?_ X hX Y rfl
  simp only [test, sub_zero, add_zero]
  exact lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left
    (sub_le_sub (rayDistance_le_dist p.point hY) le_rfl) K₀.coe_nonneg)

end ProductBall

theorem Central.endpoint_x_gt (N : LimitFigureBounds) : 995 / 1000 < x (Central.endpoint N) := by
  have hx : 0 < x (Central.endpoint N) := by
    rw [Central.endpoint, Central.x_point]
    exact sin_pos_of_pos_of_lt_pi (mul_pos zero_lt_two N.hH_root.1)
      ((Central.angle_lt N).trans (half_lt_self pi_pos))
  have hy := Central.arc_y_pos N (Central.endpoint_mem_arc N)
  have hc : x (Central.endpoint N) ^ 2 + y (Central.endpoint N) ^ 2 = 1 := by
    rw [Central.endpoint, Central.x_point, Central.y_point, sin_sq_add_cos_sq]
  rw [← sq_lt_sq₀ (by norm_num) hx.le]
  linarith only [hc, (sq_lt_sq₀ hy.le (by norm_num)).mpr (Central.endpoint_y_lt N)]

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {P : UnitPeriod N}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))

def curveBall (τ : Pt) (κ : ℝ) (c : BoundaryCurve) (l r a : ℝ) : ProductBall :=
  ⟨M.curvePoint P τ κ c ((l + r) / 2), M.curveValue F G κ c ((l + r) / 2), a⟩

def tailBall (τ : Pt) (κ : ℝ) : ProductBall :=
  ⟨M.place τ, M.tipLabel F G κ, M.tailRadius κ⟩

variable {τ d : Pt} {κ : ℝ} (h : P.Tests τ) (hk : PeriodScaleBounds κ)
  (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)
  {c c' : BoundaryCurve} {l r a u v a' : ℝ}

local notation "Ψ" => boundaryLabel M F G h hk hj ho
local notation "Z" => curvePoint M P τ κ
local notation "B" => curveValue M F G κ

theorem curveBall_covers (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (ha : midpointRadius (B c) l r ≤ a) :
    (M.curveBall F G τ κ c l r a).Covers Ψ (Z c '' Icc l r) := by
  rintro _ ⟨s, hs, rfl⟩
  rw [M.boundaryLabel_curvePoint F G h hk hj ho c (hI hs)]
  exact (M.curveMotion F G τ hk.pos c).midpoint_bounds hI ha hs

theorem tailBall_covers : (M.tailBall F G τ κ).Covers Ψ (M.tailSites P τ κ) := by
  intro X hX
  have hr : X ∈ M.rightSites P τ κ := by
    rw [M.rightSites_eq_curves_tail h hk ho]
    exact Or.inr hX
  obtain ⟨hz, hb⟩ := M.tail_bounds F G h hk hj ho hX
  rw [M.boundaryLabel_sites F G h hk hj ho hr.1, Real.dist_eq]
  exact ⟨hz.le, hb.le⟩

theorem comparesOn_curves_of_ball
    (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hJ : Icc u v ⊆ Icc (0 : ℝ) 1)
    (ha : midpointRadius (B c) l r ≤ a) (ha' : midpointRadius (B c') u v ≤ a')
    (ht : (M.curveBall F G τ κ c l r a).test (M.curveBall F G τ κ c' u v a')) :
    ComparesOn Ψ (Z c '' Icc l r) (Z c' '' Icc u v) :=
  (M.curveBall_covers F G h hk hj ho hI ha).comparesOn
    (M.curveBall_covers F G h hk hj ho hJ ha') ht

theorem comparesOn_curve_tail_of_ball (hI : Icc l r ⊆ Icc (0 : ℝ) 1)
    (ha : midpointRadius (B c) l r ≤ a)
    (ht : (M.curveBall F G τ κ c l r a).test (M.tailBall F G τ κ)) :
    ComparesOn Ψ (Z c '' Icc l r) (M.tailSites P τ κ) :=
  (M.curveBall_covers F G h hk hj ho hI ha).comparesOn (M.tailBall_covers F G h hk hj ho) ht

theorem comparesOn_curve_rays_of_ball (hI : Icc l r ⊆ Icc (0 : ℝ) 1)
    (ha : midpointRadius (B c) l r ≤ a) (ht : (M.curveBall F G τ κ c l r a).rayTest) :
    ComparesOn Ψ (Z c '' Icc l r) axialRays :=
  (M.curveBall_covers F G h hk hj ho hI ha).comparesOn_rays
    (M.boundaryLabel_rays F G h hk hj ho) ht

variable (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))

include h in
theorem tip_x_gt : 995 / 1000 < x (M.place τ) := by
  have hx := (M.anchored.shape M.start.ge).site_x_strictMonoOn .short
    (left_mem_Icc.mpr M.run.ordered.le) (right_mem_Icc.mpr M.run.ordered.le) M.run.ordered
  dsimp only at hx
  rw [M.short_start, M.short_end, M.x_place] at hx
  have hE : x (Switch.apex N) < x τ :=
    (Switch.apex_x_lt N h.fan).trans (lt_trans (by norm_num) h.tip.abscissa.1)
  rw [M.x_place]
  exact ((Central.endpoint_x_gt N).trans hx).trans
    (add_lt_add_right (mul_lt_mul_of_pos_left hE M.scale_pos) _)

include h ho he in
theorem tip_y_gt : -107 / 1000 < y (M.place τ) := by
  have ha := he.short_lo
  rw [M.short_end, M.y_place] at ha
  have hd : y (Switch.apex N) - y τ < 511 / 10000 := by
    linarith only [h.fan.apex_y.2, h.tip.ordinate.1]
  have hm := (mul_lt_mul_of_pos_left hd M.scale_pos).trans
    (mul_lt_mul_of_pos_right ho.scale_hi (by norm_num))
  rw [M.y_place]
  linarith only [ha, hm]

include h ho he in
theorem tip_rayDistance_gt : 1335 / 1000 < rayDistance (M.place τ) := by
  have hx := M.tip_x_gt h
  have hy : 893 / 1000 < max 0 (1 - |y (M.place τ)|) := by
    rw [abs_of_neg ((M.tip_bounds ho h.tip).2.trans (by norm_num))]
    exact lt_of_lt_of_le (by linarith only [M.tip_y_gt h ho he]) (le_max_right _ _)
  apply Real.lt_sqrt_of_sq_lt
  refine lt_trans ?_ (add_lt_add (pow_lt_pow_left₀ hx (by norm_num) (by decide))
    (pow_lt_pow_left₀ hy (by norm_num) (by decide)))
  norm_num

include hk ho in
theorem tailRadius_lt : M.tailRadius κ < 3 / 10 ^ 6 := by
  have hp := pow_lt_pow_left₀ hk.upper hk.pos.le (by decide : (4 : ℕ) ≠ 0)
  exact (mul_lt_mul_of_pos (mul_lt_mul_of_pos_left ho.scale_hi zero_lt_two) hp
    (mul_pos zero_lt_two M.scale_pos) (by norm_num)).trans (by norm_num)

include h hk ho he in
theorem tailBall_rayTest : (M.tailBall F G τ κ).rayTest := by
  have hb := (M.scalar_bounds_for_rays F G h hk ho he).2
  have hK : (K₀ : ℝ) = 13 / 10 := by norm_num [K₀]
  change |M.tipLabel F G κ| + M.tailRadius κ <
    (K₀ : ℝ) * (rayDistance (M.place τ) - M.tailRadius κ)
  rw [abs_of_pos hb.1, hK]
  linarith only [hb.2, M.tip_rayDistance_gt h ho he, M.tailRadius_lt hk ho]

include he in
theorem comparesOn_tail_rays :
    ComparesOn (M.boundaryLabel F G h hk hj ho) (M.tailSites P τ κ) axialRays :=
  (M.tailBall_covers F G h hk hj ho).comparesOn_rays (M.boundaryLabel_rays F G h hk hj ho)
    (M.tailBall_rayTest F G h hk ho he)

include he in
theorem lipschitzOnWith_right_iff_products :
    LipschitzOnWith K₀ (M.boundaryLabel F G h hk hj ho) (M.rightSites P τ κ ∪ axialRays) ↔
      ∀ t, M.productCheck P τ κ (M.boundaryLabel F G h hk hj ho) t :=
  (M.lipschitzOnWith_right_iff F G h hk hj ho).trans
    (and_iff_left (M.comparesOn_tail_rays F G h hk hj ho he))

end MainRun
end DelaunayChains.LabelExtension
