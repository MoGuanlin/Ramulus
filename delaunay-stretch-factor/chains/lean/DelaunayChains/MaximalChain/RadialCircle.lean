module

public import DelaunayChains.MaximalChain.GateVariation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineSubspace Filter NormedSpace Topology
open scoped InnerProductSpace

def radialPoint (A B : Pt) (t : ℝ) : Pt := A + t • normalize (B - A)

theorem continuous_radialPoint (A B : Pt) : Continuous (radialPoint A B) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem radialPoint_start (A B : Pt) : radialPoint A B ‖B - A‖ = B := by
  rw [radialPoint, norm_smul_normalize, add_comm, sub_add_cancel]

theorem tendsto_radialPoint (A B : Pt) :
    Tendsto (radialPoint A B) (𝓝 ‖B - A‖) (𝓝 B) := by
  simpa only [radialPoint_start] using (continuous_radialPoint A B).tendsto ‖B - A‖

theorem dist_radialPoint {A B : Pt} (hne : A ≠ B) (t : ℝ) :
    dist A (radialPoint A B t) = |t| := by
  rw [dist_eq_norm', radialPoint, add_sub_cancel_left, norm_smul,
    norm_normalize (sub_ne_zero.mpr hne.symm), mul_one, Real.norm_eq_abs]

structure RadialTriple (O : Disk) (A F B : Pt) : Prop where
  tip_on : A ∈ O.circle
  fixed_on : F ∈ O.circle
  moving_on : B ∈ O.circle
  tip_ne_fixed : A ≠ F
  tip_ne_moving : A ≠ B
  fixed_ne_moving : F ≠ B

private theorem quarterTurn_orthogonal (v : Pt) : ⟪quarterTurn v, v⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y, mul_comm]

private theorem quarterTurn_ne {v : Pt} (hv : v ≠ 0) : quarterTurn v ≠ 0 := by
  intro he
  have hy : -y v = 0 := congrArg x he
  exact hv (PiLp.ext (Fin.forall_fin_two.mpr ⟨congrArg y he, neg_eq_zero.mp hy⟩))

private theorem bisector_iff (A P c : Pt) :
    dist A c = dist P c ↔ ⟪c - A, P - A⟫_ℝ = ‖P - A‖ ^ 2 / 2 := by
  rw [← mem_perpBisector_iff_dist_eq', mem_perpBisector_iff_inner_eq, dist_eq_norm']
  rfl

def radialCenter (O : Disk) (A F B : Pt) (t : ℝ) : Pt :=
  O.center + ((t - ‖B - A‖) / 2 / ⟪quarterTurn (F - A), normalize (B - A)⟫_ℝ) •
    quarterTurn (F - A)

theorem radialCenter_start (O : Disk) (A F B : Pt) :
    radialCenter O A F B ‖B - A‖ = O.center := by
  simp [radialCenter]

namespace RadialTriple

theorem of_chords {O : Disk} {A F B : Pt}
    (hf : IsChord O A F) (hb : IsChord O A B) (hne : F ≠ B) : RadialTriple O A F B :=
  ⟨hf.upper_on, hf.lower_on, hb.lower_on, hf.ne, hb.ne, hne⟩

variable {O : Disk} {A F B : Pt} (h : RadialTriple O A F B)
include h

theorem noncollinear : ¬ Collinear ℝ ({A, F, B} : Set Pt) := by
  have hc : EuclideanGeometry.Cospherical O.circle := ⟨O.center, O.radius, fun _ hp => hp⟩
  exact affineIndependent_iff_not_collinear_set.mp (hc.affineIndependent_of_mem_of_ne
    h.tip_on h.fixed_on h.moving_on h.tip_ne_fixed h.tip_ne_moving h.fixed_ne_moving)

theorem start_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.tip_ne_moving.symm)

theorem fixed_ne_radialPoint (t : ℝ) : F ≠ radialPoint A B t := by
  intro he
  apply h.noncollinear
  rw [Set.insert_comm A F, he, radialPoint, add_comm, NormedSpace.normalize, smul_smul]
  exact collinear_insert_of_mem_affineSpan_pair (smul_vsub_vadd_mem_affineSpan_pair _ A B)

theorem transverse : ⟪quarterTurn (F - A), normalize (B - A)⟫_ℝ ≠ 0 := by
  rw [NormedSpace.normalize, real_inner_smul_right]
  refine mul_ne_zero (inv_ne_zero h.start_pos.ne') ?_
  intro he
  let : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hf := sub_ne_zero.mpr h.tip_ne_fixed.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (quarterTurn_ne hf) hf he (quarterTurn_orthogonal _))
  apply h.noncollinear
  rw [Set.pair_comm F B, Set.insert_comm A B]
  apply collinear_insert_of_mem_affineSpan_pair
  rw [← sub_add_cancel B A, ← hc]
  exact smul_vsub_vadd_mem_affineSpan_pair c A F

theorem fixed_bisector (t : ℝ) :
    dist A (radialCenter O A F B t) = dist F (radialCenter O A F B t) := by
  rw [bisector_iff, radialCenter, add_sub_right_comm, inner_add_left, real_inner_smul_left,
    quarterTurn_orthogonal, mul_zero, add_zero, ← bisector_iff]
  exact ((O.mem_circle A).mp h.tip_on).trans ((O.mem_circle F).mp h.fixed_on).symm

theorem projection (t : ℝ) :
    ⟪radialCenter O A F B t - A, normalize (B - A)⟫_ℝ = t / 2 := by
  have ho := (bisector_iff A B O.center).mp
    (((O.mem_circle A).mp h.tip_on).trans ((O.mem_circle B).mp h.moving_on).symm)
  have he : ⟪O.center - A, normalize (B - A)⟫_ℝ = ‖B - A‖ / 2 := by
    apply mul_left_cancel₀ h.start_pos.ne'
    rw [← real_inner_smul_right, norm_smul_normalize, ho]
    ring
  rw [radialCenter, add_sub_right_comm, inner_add_left, real_inner_smul_left,
    div_mul_cancel₀ _ h.transverse, he]
  ring

theorem moving_bisector (t : ℝ) :
    dist A (radialCenter O A F B t) = dist (radialPoint A B t) (radialCenter O A F B t) := by
  rw [bisector_iff, radialPoint, add_sub_cancel_left, real_inner_smul_right, h.projection,
    norm_smul, norm_normalize (sub_ne_zero.mpr h.tip_ne_moving.symm), mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem center_unique {t : ℝ} (ht : t ≠ 0) {c : Pt} (hf : dist A c = dist F c)
    (hb : dist A c = dist (radialPoint A B t) c) : c = radialCenter O A F B t := by
  let : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hd := sub_ne_zero.mpr h.tip_ne_fixed.symm
  have h₁ : ⟪F - A, c - radialCenter O A F B t⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (h.fixed_bisector t) hf
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hd (quarterTurn_ne hd)
      h₁ (by rw [real_inner_comm, quarterTurn_orthogonal]))
  have h₂ : ⟪c - radialCenter O A F B t, radialPoint A B t - A⟫_ℝ = 0 :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (h.moving_bisector t) hb
  rw [← hs, radialPoint, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right] at h₂
  rw [← sub_eq_zero, ← hs, (mul_eq_zero.mp h₂).resolve_right (mul_ne_zero ht h.transverse),
    zero_smul]

def disk (t : ℝ) : Disk where
  center := radialCenter O A F B t
  radius := dist A (radialCenter O A F B t)
  radius_pos := by
    apply dist_pos.mpr
    intro he
    have hf := (h.fixed_bisector t).symm
    rw [← he, dist_self, dist_eq_zero] at hf
    exact h.tip_ne_fixed hf.symm

theorem disk_start : h.disk ‖B - A‖ = O := by
  cases O
  rw [disk, Disk.mk.injEq]
  refine ⟨radialCenter_start .., ?_⟩
  rw [radialCenter_start]
  exact h.tip_on

theorem continuous_center : Continuous (fun t => (h.disk t).center) :=
  continuous_const.add ((((continuous_id.sub continuous_const).div_const _).div_const _).smul
    continuous_const)

theorem continuous_radius : Continuous (fun t => (h.disk t).radius) :=
  continuous_const.dist h.continuous_center

theorem tendstoDisk : TendstoDisk h.disk (𝓝 ‖B - A‖) O where
  center := by simpa only [h.disk_start] using h.continuous_center.tendsto ‖B - A‖
  radius := by simpa only [h.disk_start] using h.continuous_radius.tendsto ‖B - A‖

theorem redraw {t : ℝ} (ht : t ≠ 0) : RadialTriple (h.disk t) A F (radialPoint A B t) := by
  refine ⟨rfl, (h.fixed_bisector t).symm, (h.moving_bisector t).symm, h.tip_ne_fixed,
    dist_pos.mp ?_, h.fixed_ne_radialPoint t⟩
  rw [dist_radialPoint h.tip_ne_moving]
  exact abs_pos.mpr ht

theorem eventually_redraw :
    ∀ᶠ t in 𝓝 ‖B - A‖, 0 < t ∧ RadialTriple (h.disk t) A F (radialPoint A B t) := by
  filter_upwards [lt_mem_nhds h.start_pos] with t ht
  exact ⟨ht, h.redraw ht.ne'⟩

end RadialTriple
end DelaunayChains.MaximalChain
