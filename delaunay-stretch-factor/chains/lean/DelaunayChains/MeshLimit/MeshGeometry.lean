module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

def frameBox : Set Pt := {p | x p ∈ Icc (-10) 10 ∧ y p ∈ Icc (-10) 10}

def frameCorners : Set Pt := {p | x p ∈ ({-10, 10} : Set ℝ) ∧ y p ∈ ({-10, 10} : Set ℝ)}

def frame : Set Pt := {p ∈ frameBox | |x p| = 10 ∨ |y p| = 10}

def axialRays : Set Pt := {p ∈ frameBox | x p = 0 ∧ 1 ≤ |y p|}

private def coords : Pt ≃ₗ[ℝ] ℝ × ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)

theorem finite_frameCorners : frameCorners.Finite := by
  have h : ({-10, 10} : Set ℝ).Finite := (finite_singleton _).insert _
  exact (h.prod h).preimage coords.injective.injOn

theorem convexHull_frameCorners : convexHull ℝ frameCorners = frameBox := by
  apply coords.injective.image_injective
  change coords.toLinearMap '' convexHull ℝ (coords ⁻¹' (({-10, 10} : Set ℝ) ×ˢ {-10, 10})) =
    coords '' (coords ⁻¹' (Icc (-10) 10 ×ˢ Icc (-10) 10))
  rw [LinearMap.image_convexHull, LinearEquiv.coe_toLinearMap, image_preimage_eq _ coords.surjective,
    image_preimage_eq _ coords.surjective, convexHull_prod, convexHull_pair,
    segment_eq_Icc (by norm_num : (-10 : ℝ) ≤ 10)]

theorem convex_frameBox : Convex ℝ frameBox :=
  convexHull_frameCorners ▸ convex_convexHull ℝ frameCorners

theorem compact_frameBox : IsCompact frameBox :=
  convexHull_frameCorners ▸ finite_frameCorners.isCompact_convexHull ℝ

theorem frameCorners_subset_frame : frameCorners ⊆ frame := by
  intro p hp
  refine ⟨convexHull_frameCorners ▸ subset_convexHull ℝ frameCorners hp, Or.inl ?_⟩
  rcases hp.1 with h | h
  · rw [show x p = -10 from h]; norm_num
  · rw [show x p = 10 from h]; norm_num

theorem not_collinear_frameCorners : ¬Collinear ℝ frameCorners := by
  intro h
  have ha : (!₂[-10, -10] : Pt) ∈ frameCorners := by simp [frameCorners, x, y]
  have hb : (!₂[10, -10] : Pt) ∈ frameCorners := by simp [frameCorners, x, y]
  have hc : (!₂[-10, 10] : Pt) ∈ frameCorners := by simp [frameCorners, x, y]
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (h.mem_affineSpan_of_mem_of_ne ha hb hc (fun e => by
      have : (-10 : ℝ) = 10 := congrArg x e
      norm_num at this))
  have := congrArg y ht
  norm_num [AffineMap.lineMap_apply, y] at this

structure OrientedSquare where
  placement : Pt ≃ᵃⁱ[ℝ] Pt
  halfWidth : ℝ
  positive : 0 < halfWidth

namespace OrientedSquare

variable (B : OrientedSquare)

def region : Set Pt :=
  {p | |x (B.placement.symm p)| < B.halfWidth ∧ |y (B.placement.symm p)| < B.halfWidth}

theorem isOpen_region : IsOpen B.region := by
  have hc (i : Fin 2) : Continuous (fun p => B.placement.symm p i) :=
    (PiLp.continuous_apply 2 _ i).comp B.placement.symm.continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter (isOpen_lt (hc 1).abs continuous_const)

def latticePoint (h : ℝ) (z : ℤ × ℤ) : Pt :=
  B.placement !₂[(z.1 : ℝ) * h, (z.2 : ℝ) * h]

theorem finite_lattice {P : Set Pt} (hP : P ⊆ B.region) {h : ℝ} (hh : 0 < h) :
    (P ∩ range (B.latticePoint h)).Finite := by
  let I := Icc ⌈-B.halfWidth / h⌉ ⌊B.halfWidth / h⌋
  have hI : I.Finite := finite_Icc _ _
  have bound (k : ℤ) (hk : |(k : ℝ) * h| < B.halfWidth) : k ∈ I :=
    ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (abs_lt.mp hk).1.le),
      Int.le_floor.mpr ((le_div_iff₀ hh).mpr (abs_lt.mp hk).2.le)⟩
  refine ((hI.prod hI).image (B.latticePoint h)).subset ?_
  rintro _ ⟨hp, z, rfl⟩
  have hz := hP hp
  rw [region, mem_ofPred_eq, latticePoint, B.placement.symm_apply_apply] at hz
  exact ⟨z, ⟨bound _ hz.1, bound _ hz.2⟩, rfl⟩

theorem exists_latticePoint_near (p : Pt) {h : ℝ} (hh : 0 < h) :
    ∃ z, dist p (B.latticePoint h z) < 2 * h := by
  have err (a : ℝ) : (a - (⌊a / h⌋ : ℝ) * h) ^ 2 < h ^ 2 := by
    have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (a / h))
    have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a / h))
    exact (sq_lt_sq₀ (sub_nonneg.mpr h₁) hh.le).mpr (by linarith)
  obtain ⟨q, rfl⟩ := B.placement.surjective p
  refine ⟨(⌊x q / h⌋, ⌊y q / h⌋), ?_⟩
  rw [latticePoint, B.placement.dist_map, ← sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * h),
    dist_sq_coordinates]
  change (x q - (⌊x q / h⌋ : ℝ) * h) ^ 2 + (y q - (⌊y q / h⌋ : ℝ) * h) ^ 2 < (2 * h) ^ 2
  nlinarith only [err (x q), err (y q), sq_nonneg h]

end OrientedSquare

end DelaunayChains.MeshLimit
