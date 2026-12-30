import DelaunayChains.LabelExtension.SwitchChord
import DelaunayChains.NumericInterface

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def starPt : Pt ≃ₗᵢ[ℝ] Pt := conjPt.trans (LinearIsometryEquiv.neg ℝ)

@[simp] theorem x_starPt (X : Pt) : x (starPt X) = -x X := rfl

@[simp] theorem y_starPt (X : Pt) : y (starPt X) = y X := neg_neg _

@[simp] theorem starPt_starPt (X : Pt) : starPt (starPt X) = X := by
  change -conjPt (-conjPt X) = X
  rw [map_neg, neg_neg, conjPt_conjPt]

@[simp] theorem unitDisk_power_starPt (X : Pt) :
    unitDisk.power (starPt X) = unitDisk.power X := by
  rw [unitDisk_power, unitDisk_power, starPt.norm_map]

namespace Central

def apex : Pt := !₂[0, -1]

def point (s : ℝ) : Pt := tangent (-s)

@[simp] theorem x_point (s : ℝ) : x (point s) = sin s := by
  simp [point, tangent, x]

@[simp] theorem y_point (s : ℝ) : y (point s) = cos s := by
  simp [point, tangent, y]

@[simp] theorem star_apex : starPt apex = apex := by
  ext k
  fin_cases k <;> simp [starPt, conjPt, apex]

@[simp] theorem star_point (s : ℝ) : starPt (point s) = point (-s) := by
  ext k
  fin_cases k <;> simp [starPt, conjPt, point, tangent]

variable (N : LimitFigureBounds)

def endpoint : Pt := point (2 * N.H)

def arc : Set Pt := point '' Icc (-(2 * N.H)) (2 * N.H)

def sites : Set Pt := insert apex (arc N)

theorem endpoint_mem_arc : endpoint N ∈ arc N :=
  ⟨_, right_mem_Icc.mpr (by linarith only [N.hH_root.1]), rfl⟩

theorem starts_subset : {endpoint N, apex} ⊆ sites N :=
  pair_subset_iff.mpr ⟨mem_insert_of_mem _ (endpoint_mem_arc N), mem_insert ..⟩

theorem chord : endpoint N - apex = (2 * N.H) • tangent (-N.H) := by
  ext k
  fin_cases k <;>
    simp [endpoint, point, tangent, apex, sin_two_mul, cos_two_mul, N.hH_root.2.2] <;> ring

theorem angle_lt : 2 * N.H < π / 2 := by
  by_contra! h
  have hc := cos_nonpos_of_pi_div_two_le_of_le h
    (by linarith only [N.hH_root.2.1, one_le_pi_div_two])
  rw [cos_two_mul, N.hH_root.2.2] at hc
  linarith only [hc, (sq_lt_sq₀ (by norm_num) N.hH_root.1.le).mpr N.hH_bounds.1]

theorem arc_x_strictMonoOn :
    StrictMonoOn (fun s => x (point s)) (Icc (-(2 * N.H)) (2 * N.H)) := by
  simp only [x_point]
  exact strictMonoOn_sin.mono (Icc_subset_Icc (neg_le_neg (angle_lt N).le) (angle_lt N).le)

theorem arc_injOn : InjOn point (Icc (-(2 * N.H)) (2 * N.H)) :=
  fun _ hs _ ht he => (arc_x_strictMonoOn N).injOn hs ht (congrArg x he)

theorem arc_y_pos {X : Pt} (hX : X ∈ arc N) : 0 < y X := by
  obtain ⟨s, hs, rfl⟩ := hX
  rw [y_point]
  exact cos_pos_of_mem_Ioo ⟨(neg_lt_neg (angle_lt N)).trans_le hs.1, hs.2.trans_lt (angle_lt N)⟩

theorem apex_notMem_arc : apex ∉ arc N := by
  intro h
  exact (by norm_num [apex, y] : ¬ 0 < y apex) (arc_y_pos N h)

theorem star_mem {X : Pt} (hX : X ∈ sites N) : starPt X ∈ sites N := by
  rcases hX with rfl | ⟨s, hs, rfl⟩
  · rw [star_apex]
    exact mem_insert ..
  · rw [star_point]
    exact mem_insert_of_mem _ ⟨-s, ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩, rfl⟩

theorem power_eq_zero {X : Pt} (hX : X ∈ sites N) : unitDisk.power X = 0 := by
  rw [unitDisk_power]
  rcases hX with rfl | ⟨s, _, rfl⟩
  · simp [EuclideanSpace.real_norm_sq_eq, apex, Fin.sum_univ_two]
  · rw [point, norm_tangent, one_pow, sub_self]

theorem contacts :
    Disjoint unitDisk.openDisk (sites N) ∧ unitDisk.closedDisk ∩ sites N = sites N := by
  refine ⟨Set.disjoint_left.mpr fun _ hd hX =>
    ((Disk.power_neg_iff ..).mpr hd).ne (power_eq_zero N hX), inter_eq_right.mpr ?_⟩
  exact fun _ hX => (Disk.power_nonpos_iff ..).mp (power_eq_zero N hX).le

end Central
end DelaunayChains.LabelExtension
