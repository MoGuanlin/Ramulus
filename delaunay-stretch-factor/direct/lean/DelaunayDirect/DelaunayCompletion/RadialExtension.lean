module

public import DelaunayDirect.DelaunayCompletion.PlanarDisk
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Metric

def unitDirection (p : Pt) (hp : p ≠ 0) : sphere (0 : Pt) 1 :=
  ⟨NormedSpace.normalize p, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hp)⟩

theorem continuous_unitDirection :
    Continuous (fun p : ({0}ᶜ : Set Pt) => unitDirection p.val p.property) := by
  have hv : Continuous (fun p : ({0}ᶜ : Set Pt) => p.val) := continuous_subtypeVal
  exact ((hv.norm.inv₀ fun p => norm_ne_zero_iff.mpr p.property).smul hv).subtype_mk _

section Radial

variable (f : sphere (0 : Pt) 1 ≃ₜ sphere (0 : Pt) 1)

open scoped Classical in
def radialMap (p : Pt) : Pt :=
  if hp : p = 0 then 0 else ‖p‖ • (f (unitDirection p hp)).val

@[simp] theorem radialMap_zero : radialMap f 0 = 0 := by
  simp [radialMap]

theorem radialMap_of_ne_zero {p : Pt} (hp : p ≠ 0) :
    radialMap f p = ‖p‖ • (f (unitDirection p hp)).val := by
  rw [radialMap, dite_eq_right hp]

@[simp] theorem norm_radialMap (p : Pt) : ‖radialMap f p‖ = ‖p‖ := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [radialMap_of_ne_zero f hp, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

theorem radialMap_smul (u : sphere (0 : Pt) 1) {r : ℝ} (hr : 0 ≤ r) :
    radialMap f (r • u.val) = r • (f u).val := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_smul, radialMap_zero, zero_smul]
  have hn := smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere u)
  have hu : unitDirection (r • u.val) hn = u := Subtype.ext
    ((NormedSpace.normalize_smul_of_pos h u.val).trans
      (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)))
  rw [radialMap_of_ne_zero f hn, hu, norm_smul, Real.norm_of_nonneg hr,
    norm_eq_of_mem_sphere, mul_one]

theorem continuousAt_radialMap_zero : ContinuousAt (radialMap f) 0 := by
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun p hp => ?_⟩
  rwa [radialMap_zero, dist_zero_right, norm_radialMap, ← dist_zero_right]

theorem continuous_radialMap : Continuous (radialMap f) := by
  have h : ContinuousOn (radialMap f) ({0}ᶜ : Set Pt) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun p : ({0}ᶜ : Set Pt) => p.val) := continuous_subtypeVal
    have hd := continuous_subtypeVal.comp (f.continuous.comp continuous_unitDirection)
    exact (hv.norm.smul hd).congr fun p => (radialMap_of_ne_zero f p.property).symm
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst p
    exact continuousAt_radialMap_zero f
  · exact h.continuousAt (isOpen_compl_singleton.mem_nhds hp)

theorem radialMap_symm_apply (p : Pt) : radialMap f.symm (radialMap f p) = p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [radialMap_of_ne_zero f hp, radialMap_smul _ _ (norm_nonneg p), f.symm_apply_apply]
  exact NormedSpace.norm_smul_normalize p

def radialExtension : closedBall (0 : Pt) 1 ≃ₜ closedBall (0 : Pt) 1 :=
  let e : Pt ≃ₜ Pt :=
    { toFun := radialMap f
      invFun := radialMap f.symm
      left_inv := radialMap_symm_apply f
      right_inv := radialMap_symm_apply f.symm
      continuous_toFun := continuous_radialMap f
      continuous_invFun := continuous_radialMap f.symm }
  e.sets (Set.ext fun p => by
    change p ∈ closedBall (0 : Pt) 1 ↔ radialMap f p ∈ closedBall (0 : Pt) 1
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_radialMap])

theorem radialExtension_apply (p : closedBall (0 : Pt) 1) :
    (radialExtension f p).val = radialMap f p.val := rfl

theorem radialExtension_symm : (radialExtension f).symm = radialExtension f.symm := rfl

@[simp] theorem radialExtension_zero :
    radialExtension f ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ :=
  Subtype.ext (radialMap_zero f)

@[simp] theorem norm_radialExtension (p : closedBall (0 : Pt) 1) :
    ‖(radialExtension f p).val‖ = ‖p.val‖ := norm_radialMap f p.val

theorem radialExtension_circle (u : sphere (0 : Pt) 1) :
    radialExtension f (Set.inclusion sphere_subset_closedBall u) =
      Set.inclusion sphere_subset_closedBall (f u) := by
  apply Subtype.ext
  change radialMap f u.val = (f u).val
  simpa only [one_smul] using radialMap_smul f u zero_le_one

end Radial

namespace IsDiskWithBoundary

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {s b : Set X} {t c : Set Y} (hs : IsDiskWithBoundary s b) (ht : IsDiskWithBoundary t c)

def diskChart : s ≃ₜ closedBall (0 : Pt) 1 := hs.charts.choose

def circleChart : b ≃ₜ sphere (0 : Pt) 1 := hs.charts.choose_spec.choose

theorem diskChart_boundary (p : b) :
    hs.diskChart (Set.inclusion hs.boundary_subset p) =
      Set.inclusion sphere_subset_closedBall (hs.circleChart p) :=
  hs.charts.choose_spec.choose_spec p

variable (g : b ≃ₜ c)

def extend : s ≃ₜ t :=
  (hs.diskChart.trans (radialExtension ((hs.circleChart.symm.trans g).trans ht.circleChart))).trans
    ht.diskChart.symm

theorem extend_boundary (p : b) :
    hs.extend ht g (Set.inclusion hs.boundary_subset p) =
      Set.inclusion ht.boundary_subset (g p) := by
  rw [extend, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_eq,
    diskChart_boundary, diskChart_boundary, radialExtension_circle]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

theorem extend_symm : (hs.extend ht g).symm = ht.extend hs g.symm := rfl

theorem extend_mem_boundary {p : s} (hp : p.val ∈ b) : (hs.extend ht g p).val ∈ c := by
  change (hs.extend ht g (Set.inclusion hs.boundary_subset ⟨p.val, hp⟩)).val ∈ c
  rw [extend_boundary]
  exact (g ⟨p.val, hp⟩).property

theorem extend_mem_boundary_iff (p : s) : (hs.extend ht g p).val ∈ c ↔ p.val ∈ b := by
  refine ⟨fun hp => ?_, hs.extend_mem_boundary ht g⟩
  simpa only [← extend_symm, Homeomorph.symm_apply_apply] using ht.extend_mem_boundary hs g.symm hp

end IsDiskWithBoundary
end DelaunayDirect.DelaunayCompletion
