module

public import DelaunayDirect.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Metric

structure IsDiskWithBoundary {X : Type*} [TopologicalSpace X] (s b : Set X) : Prop where
  boundary_subset : b ⊆ s
  chart : ∃ e : s ≃ₜ closedBall (0 : Pt) 1, ∀ p : s, (e p).val ∈ sphere (0 : Pt) 1 ↔ p.val ∈ b

def boundaryHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s b : Set X} {t c : Set Y} (f : s ≃ₜ t) (hb : b ⊆ s) (hc : c ⊆ t)
    (hf : ∀ p : s, (f p).val ∈ c ↔ p.val ∈ b) : b ≃ₜ c where
  toFun p := ⟨(f (Set.inclusion hb p)).val, (hf _).mpr p.property⟩
  invFun q := ⟨(f.symm (Set.inclusion hc q)).val, (hf _).mp (by
    rw [f.apply_symm_apply]
    exact q.property)⟩
  left_inv p := Subtype.ext
    (congrArg (fun x : s => x.val) (f.symm_apply_apply (Set.inclusion hb p)))
  right_inv q := Subtype.ext
    (congrArg (fun y : t => y.val) (f.apply_symm_apply (Set.inclusion hc q)))
  continuous_toFun := (continuous_subtypeVal.comp
    (f.continuous.comp (continuous_inclusion hb))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp
    (f.symm.continuous.comp (continuous_inclusion hc))).subtype_mk _

theorem IsDiskWithBoundary.charts {X : Type*} [TopologicalSpace X] {s b : Set X}
    (h : IsDiskWithBoundary s b) :
    ∃ (e : s ≃ₜ closedBall (0 : Pt) 1) (f : b ≃ₜ sphere (0 : Pt) 1),
      ∀ p : b, e (Set.inclusion h.boundary_subset p) =
        Set.inclusion sphere_subset_closedBall (f p) := by
  obtain ⟨e, he⟩ := h.chart
  exact ⟨e, boundaryHomeomorph e h.boundary_subset sphere_subset_closedBall he, fun _ => rfl⟩

theorem IsDiskWithBoundary.pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s b : Set X} {t c : Set Y} (ht : IsDiskWithBoundary t c) (f : s ≃ₜ t)
    (hb : b ⊆ s) (hf : ∀ p : s, (f p).val ∈ c ↔ p.val ∈ b) : IsDiskWithBoundary s b := by
  obtain ⟨e, he⟩ := ht.chart
  exact ⟨hb, f.trans e, fun p => (he (f p)).trans (hf p)⟩

theorem IsDiskWithBoundary.of_convex {s : Set Pt} (hc : Convex ℝ s) (hs : IsClosed s)
    (hne : (interior s).Nonempty) (hb : Bornology.IsBounded s) :
    IsDiskWithBoundary s (frontier s) := by
  obtain ⟨e, _, he, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hs.closure_eq] at he
  refine ⟨hs.frontier_subset, (e.image s).trans (Homeomorph.setCongr he), fun p => ?_⟩
  change e p.val ∈ sphere (0 : Pt) 1 ↔ p.val ∈ frontier s
  rw [← hf]
  exact e.injective.mem_set_image

def unitTriangle : Set Pt := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

theorem convex_unitTriangle : Convex ℝ unitTriangle := by
  let u : Pt →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  let v : Pt →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  exact (convex_halfSpace_ge u.isLinear 0).inter
    ((convex_halfSpace_ge v.isLinear 0).inter (convex_halfSpace_le (u + v).isLinear 1))

theorem isClosed_unitTriangle : IsClosed unitTriangle := by
  have hu : Continuous (fun p : Pt => p 0) := by fun_prop
  have hv : Continuous (fun p : Pt => p 1) := by fun_prop
  exact (isClosed_le continuous_const hu).inter
    ((isClosed_le continuous_const hv).inter (isClosed_le (hu.add hv) continuous_const))

theorem isBounded_unitTriangle : Bornology.IsBounded unitTriangle := by
  refine (isBounded_iff_subset_closedBall (0 : Pt)).mpr ⟨1, ?_⟩
  rintro p ⟨hu, hv, hs⟩
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_coordinates]
  simp only [x, y, PiLp.zero_apply, sub_zero]
  nlinarith [mul_nonneg hu hv, pow_le_pow_left₀ (add_nonneg hu hv) hs 2]

theorem mem_interior_unitTriangle {p : Pt} :
    p ∈ interior unitTriangle ↔ 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 := by
  let u : Pt →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : Pt →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hu : Function.Surjective u := fun t => ⟨!₂[t, 0], rfl⟩
  have hv : Function.Surjective v := fun t => ⟨!₂[0, t], rfl⟩
  have hs : Function.Surjective (u + v) := fun t => ⟨!₂[t, 0], add_zero t⟩
  change p ∈ interior (u ⁻¹' Set.Ici 0 ∩ (v ⁻¹' Set.Ici 0 ∩ (u + v) ⁻¹' Set.Iic 1)) ↔ _
  rw [interior_inter, interior_inter, u.interior_preimage hu, v.interior_preimage hv,
    (u + v).interior_preimage hs, interior_Ici, interior_Iic]
  rfl

theorem mem_frontier_unitTriangle {p : Pt} (hp : p ∈ unitTriangle) :
    p ∈ frontier unitTriangle ↔ p 0 = 0 ∨ p 1 = 0 ∨ p 0 + p 1 = 1 := by
  rw [← closure_sdiff_interior, isClosed_unitTriangle.closure_eq, Set.mem_sdiff,
    and_iff_right hp, mem_interior_unitTriangle]
  obtain ⟨hu, hv, hs⟩ := hp
  grind

theorem unitTriangle_disk : IsDiskWithBoundary unitTriangle (frontier unitTriangle) := by
  refine .of_convex convex_unitTriangle isClosed_unitTriangle ?_ isBounded_unitTriangle
  exact ⟨!₂[1 / 3, 1 / 3], mem_interior_unitTriangle.mpr (by norm_num)⟩

end DelaunayDirect.DelaunayCompletion
