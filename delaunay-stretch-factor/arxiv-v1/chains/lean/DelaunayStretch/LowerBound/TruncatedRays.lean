module

public import DelaunayStretch.LowerBound.SupportRays
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set
open scoped InnerProductSpace

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) {p : Pt} {b : ℝ}

def pathBox (R : ODERootData) : Set Pt :=
  {p | x p ∈ Icc (-8 : ℝ) 8 ∧ y p + R.y₀ ∈ Icc (-8 : ℝ) 8}

theorem isClosed_pathBox (R : ODERootData) : IsClosed (pathBox R) := by
  have hx : Continuous x := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hy : Continuous y := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isClosed_Icc.preimage hx).inter (isClosed_Icc.preimage (hy.add continuous_const))

theorem closedBall_subset_pathBox (hn : 0 < n) (hp : p ∈ (twoWingChain C n).diskUnion) :
    Metric.closedBall p 6 ⊆ pathBox R := by
  intro q hq
  obtain ⟨⟨hxl, hxu⟩, hyl, hyu⟩ := diskUnion_subset_box C hn hp
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_x_sub_le_dist q p).trans (Metric.mem_closedBall.mp hq))
  obtain ⟨h₃, h₄⟩ := abs_le.mp ((abs_y_sub_le_dist q p).trans (Metric.mem_closedBall.mp hq))
  exact ⟨⟨by linarith only [hxl, h₁], by linarith only [hxu, h₂]⟩,
    by linarith only [hyl, h₃], by linarith only [hyu, h₄]⟩

theorem diskUnion_subset_pathBox (hn : 0 < n) : (twoWingChain C n).diskUnion ⊆ pathBox R :=
  fun _ hp => closedBall_subset_pathBox C hn hp (Metric.mem_closedBall_self (by norm_num))

theorem pathBox_subset_outerBall (R : ODERootData) :
    pathBox R ⊆ Metric.ball (rootDisk R).center 20 := by
  rintro p ⟨hx, hy⟩
  have hs {t : ℝ} (ht : t ∈ Icc (-8 : ℝ) 8) : t ^ 2 ≤ (8 : ℝ) ^ 2 :=
    sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self _))
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 20),
    dist_sq_coordinates]
  change (x p - 0) ^ 2 + (y p - -R.y₀) ^ 2 < (20 : ℝ) ^ 2
  rw [sub_zero, sub_neg_eq_add]
  exact (add_le_add (hs hx) (hs hy)).trans_lt (by norm_num)

theorem isCompact_pathBox (R : ODERootData) : IsCompact (pathBox R) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_pathBox R)
    ((pathBox_subset_outerBall R).trans Metric.ball_subset_closedBall)

theorem diskUnion_subset_outerBall (hn : 0 < n) :
    (twoWingChain C n).diskUnion ⊆ Metric.ball (rootDisk R).center 20 :=
  (diskUnion_subset_pathBox C hn).trans (pathBox_subset_outerBall R)

theorem rootCenter_mem_interior_diskUnion (n : ℕ) :
    (rootDisk R).center ∈ interior (twoWingChain C n).diskUnion := by
  have h := (twoWingChain C n).closedDisk_subset_diskUnion (rootIndex _)
  rw [disk_root] at h
  exact interior_mono h (Metric.ball_subset_interior_closedBall
    (Metric.mem_ball_self (rootDisk R).radius_pos))

variable (hn : 0 < n)

theorem dist_supportRayPoint_sq (i : Fin 5) (b : ℝ) (p : Pt) :
    dist (supportRayPoint C hn i b) p ^ 2 =
      dist (supportPoint C hn i) p ^ 2 +
        2 * (b * ⟪supportPoint C hn i - p, supportNormal i⟫_ℝ) + b ^ 2 := by
  rw [supportRayPoint, dist_eq_norm, add_sub_right_comm, norm_add_sq_real,
    real_inner_smul_right, norm_smul, norm_supportNormal, mul_one, Real.norm_eq_abs,
    sq_abs, dist_eq_norm]

theorem strictMonoOn_dist_supportRayPoint (i : Fin 5) (hp : p ∈ (twoWingChain C n).diskUnion) :
    StrictMonoOn (fun b => dist (supportRayPoint C hn i b) p) (Ici 0) := by
  intro a ha b hb hab
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_supportRayPoint_sq, dist_supportRayPoint_sq]
  have hc := mul_le_mul_of_nonneg_right hab.le (supportPoint_halfplane C hn i hp)
  exact add_lt_add_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hc zero_le_two) _)
    ((sq_lt_sq₀ ha hb).mpr hab)

theorem strictMonoOn_dist_rootCenter (i : Fin 5) :
    StrictMonoOn (fun b => dist (supportRayPoint C hn i b) (rootDisk R).center) (Ici 0) :=
  strictMonoOn_dist_supportRayPoint C hn i (interior_subset (rootCenter_mem_interior_diskUnion C n))

theorem existsUnique_rayCut (i : Fin 5) :
    ∃! b : ℝ, 0 < b ∧ dist (supportRayPoint C hn i b) (rootDisk R).center = 20 := by
  have hc : Continuous (fun b => dist (supportRayPoint C hn i b) (rootDisk R).center) :=
    (supportRayPoint_isometry C hn i).continuous.dist continuous_const
  have h₀ : dist (supportRayPoint C hn i 0) (rootDisk R).center < 20 := by
    rw [supportRayPoint_zero]
    exact diskUnion_subset_outerBall C hn (supportPoint_mem_diskUnion C hn i)
  have h : (0 : ℝ) ≤ 20 := by norm_num
  have ho := interior_subset (rootCenter_mem_interior_diskUnion C n)
  have h₂₀ : 20 ≤ dist (supportRayPoint C hn i 20) (rootDisk R).center :=
    (sq_le_sq₀ h dist_nonneg).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (supportRayPoint_dist_sq_le C hn i h ho))
  obtain ⟨b, hb, he⟩ := intermediate_value_Ioc h hc.continuousOn
    (show (20 : ℝ) ∈ Ioc _ _ from ⟨h₀, h₂₀⟩)
  refine ⟨b, ⟨hb.1, he⟩, fun a ha => ?_⟩
  exact (strictMonoOn_dist_rootCenter C hn i).injOn ha.1.le hb.1.le (ha.2.trans he.symm)

def rayCut (i : Fin 5) : ℝ := (existsUnique_rayCut C hn i).exists.choose

theorem rayCut_pos (i : Fin 5) : 0 < rayCut C hn i :=
  (existsUnique_rayCut C hn i).exists.choose_spec.1

def rayTip (i : Fin 5) : Pt := supportRayPoint C hn i (rayCut C hn i)

theorem dist_rayTip_rootCenter (i : Fin 5) : dist (rayTip C hn i) (rootDisk R).center = 20 :=
  (existsUnique_rayCut C hn i).exists.choose_spec.2

def truncatedRay (i : Fin 5) : Set Pt :=
  supportRayPoint C hn i '' Icc 0 (rayCut C hn i)

theorem truncatedRay_eq_segment (i : Fin 5) :
    truncatedRay C hn i = segment ℝ (supportPoint C hn i) (rayTip C hn i) := by
  let f : ℝ →ᵃ[ℝ] Pt := AffineMap.const ℝ ℝ (supportPoint C hn i) +
    (LinearMap.toSpanSingleton ℝ Pt (supportNormal i)).toAffineMap
  have hf : (f : ℝ → Pt) = supportRayPoint C hn i := rfl
  simpa only [truncatedRay, rayTip, segment_eq_Icc (rayCut_pos C hn i).le, hf,
    supportRayPoint_zero] using image_segment ℝ f 0 (rayCut C hn i)

theorem truncatedRay_subset_supportRay (i : Fin 5) :
    truncatedRay C hn i ⊆ supportRay C hn i :=
  image_mono Icc_subset_Ici_self

theorem isCompact_truncatedRay (i : Fin 5) : IsCompact (truncatedRay C hn i) :=
  isCompact_Icc.image (supportRayPoint_isometry C hn i).continuous

theorem supportPoint_mem_truncatedRay (i : Fin 5) : supportPoint C hn i ∈ truncatedRay C hn i :=
  ⟨0, left_mem_Icc.mpr (rayCut_pos C hn i).le, supportRayPoint_zero C hn i⟩

end DelaunayStretch.LowerBound.TwoWingChain
