module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set AffineMap EuclideanGeometry TerminalRefinement
open scoped ComplexConjugate

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def interpolant : ℂ →ᵃ[ℝ] ℝ :=
  (2 : ℝ) • (innerₗ ℂ C.center).toAffineMap +
    AffineMap.const ℝ ℂ (C.radius ^ 2 - ‖C.center‖ ^ 2)

theorem interpolant_apply (z : ℂ) :
    C.interpolant z = 2 * (conj C.center * z).re + C.radius ^ 2 - ‖C.center‖ ^ 2 := by
  change 2 * inner ℝ C.center z + (C.radius ^ 2 - ‖C.center‖ ^ 2) = _
  rw [Complex.inner, mul_comm z, add_sub_assoc]

theorem interpolant_sub (z w : ℂ) :
    C.interpolant z - C.interpolant w = 2 * (conj C.center * (z - w)).re := by
  rw [C.interpolant_apply, C.interpolant_apply, mul_sub, Complex.sub_re]
  ring

theorem interpolant_sub_norm_sq (z : ℂ) :
    C.interpolant z - ‖z‖ ^ 2 = C.radius ^ 2 - dist z C.center ^ 2 := by
  rw [C.interpolant_apply, dist_eq_norm, norm_sub_sq_real, real_inner_comm C.center,
    Complex.inner, mul_comm z]
  ring

@[simp] theorem interpolant_vertex (k : C.Vertex) :
    C.interpolant (C.vertex k) = ‖C.vertex k‖ ^ 2 := by
  rw [← sub_eq_zero, C.interpolant_sub_norm_sq, C.dist_vertex_center, sub_self]

theorem norm_sq_le_interpolant {z : ℂ} (hz : z ∈ C.hull) : ‖z‖ ^ 2 ≤ C.interpolant z := by
  rw [← sub_nonneg, C.interpolant_sub_norm_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg
    (Metric.mem_closedBall.mp (C.hull_subset_closedBall hz)) _)

theorem chord_product (i j : C.Vertex) {z : ℂ}
    (hz : z ∈ segment ℝ (C.vertex i) (C.vertex j)) :
    dist (C.vertex i) z * dist (C.vertex j) z = C.interpolant z - ‖z‖ ^ 2 := by
  have h := (C.dist_vertex_center i).trans (C.dist_vertex_center j).symm
  have hm : z ∈ C.hull := chord_subset_polygonHull _ _ _ i j hz
  rw [mul_dist_eq_abs_sub_sq_dist (mem_segment_iff_wbtw.mp hz).mem_affineSpan h,
    C.dist_vertex_center, ← C.interpolant_sub_norm_sq,
    abs_of_nonneg (sub_nonneg.mpr (C.norm_sq_le_interpolant hm))]

def axisInterpolant : ℝ →ᵃ[ℝ] ℝ :=
  C.interpolant.comp Complex.ofRealLI.toLinearMap.toAffineMap

theorem axisInterpolant_eq (u : ℝ) : C.axisInterpolant u = C.interpolant (u : ℂ) := rfl

theorem axisInterpolant_apply (u : ℝ) :
    C.axisInterpolant u = 2 * C.center.re * u + C.radius ^ 2 - ‖C.center‖ ^ 2 := by
  rw [C.axisInterpolant_eq, C.interpolant_apply, Complex.mul_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem interpolant_eqOn_separator_line (r : Fin n) :
    EqOn (D.cell r.castSucc).interpolant (D.cell r.succ).interpolant
      line[ℝ, (D.separator r).L, (D.separator r).U] := by
  have h {i : Fin (n + 1)} {k : (D.cell i).Vertex} {z : ℂ} (hk : (D.cell i).vertex k = z) :
      (D.cell i).interpolant z = ‖z‖ ^ 2 := hk ▸ (D.cell i).interpolant_vertex k
  apply AffineMap.eqOn_affineSpan
  simp only [Set.EqOn, forall_mem_insert, forall_mem_singleton]
  exact ⟨(h (D.exit_endpoints r).1).trans (h (D.entry_endpoints r).2).symm,
    (h (D.exit_endpoints r).2).trans (h (D.entry_endpoints r).1).symm⟩

private theorem axisInterpolant_eq_of_lt {i j : Fin (n + 1)} {u : ℝ} (hij : i < j)
    (hi : u ∈ Icc (D.mark i.castSucc) (D.mark i.succ))
    (hj : u ∈ Icc (D.mark j.castSucc) (D.mark j.succ)) :
    (D.cell i).axisInterpolant u = (D.cell j).axisInterpolant u := by
  have hle := D.strictMono_mark.monotone (Fin.succ_le_castSucc_iff.mpr hij)
  have he := D.strictMono_mark.injective (hle.antisymm (hj.1.trans hi.2))
  obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans_le j.le_last).ne
  have hr : r.succ = j := Fin.castSucc_injective _ he
  subst j
  rw [hi.2.antisymm (hle.trans hj.1), D.mark_internal]
  exact D.interpolant_eqOn_separator_line r (D.separator r).mem_line

theorem exists_piece {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (n + 1), u ∈ Icc (D.mark i.castSucc) (D.mark i.succ) := by
  rw [← D.iUnion_pieces] at hu
  exact mem_iUnion.mp hu

def q (u : ℝ) : ℝ :=
  if hu : u ∈ Icc (0 : ℝ) 1 then (D.cell (D.exists_piece hu).choose).axisInterpolant u else 0

theorem q_eqOn (i : Fin (n + 1)) :
    EqOn D.q (D.cell i).axisInterpolant (Icc (D.mark i.castSucc) (D.mark i.succ)) := by
  intro u hi
  have hu := Icc_subset_Icc (D.mark_mem i.castSucc).1 (D.mark_mem i.succ).2 hi
  rw [q, dite_eq_left hu]
  have hj := (D.exists_piece hu).choose_spec
  rcases lt_trichotomy (D.exists_piece hu).choose i with h | h | h
  · exact D.axisInterpolant_eq_of_lt h hj hi
  · rw [h]
  · exact (D.axisInterpolant_eq_of_lt h hi hj).symm

@[simp] theorem q_zero : D.q 0 = 0 := by
  have h := (D.cell 0).interpolant_vertex (D.cell 0).entry
  rw [← D.develop_vertexMap, D.vertexMap_source, D.develop_source] at h
  rw [D.q_eqOn 0 ⟨D.mark_zero.le, (D.mark_mem _).1⟩,
    AuxiliaryCell.axisInterpolant_eq, Complex.ofReal_zero, h, norm_zero, zero_pow two_ne_zero]

@[simp] theorem q_one : D.q 1 = 1 := by
  have h := (D.cell (Fin.last n)).interpolant_vertex (D.cell (Fin.last n)).exit
  rw [← D.develop_vertexMap, D.vertexMap_target, D.develop_target] at h
  rw [D.q_eqOn (Fin.last n) ⟨(D.mark_mem _).2, D.mark_last.ge⟩,
    AuxiliaryCell.axisInterpolant_eq, Complex.ofReal_one, h, norm_one, one_pow]

theorem sq_le_q {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u ^ 2 ≤ D.q u := by
  obtain ⟨i, hi⟩ := D.exists_piece hu
  rw [D.q_eqOn i hi, AuxiliaryCell.axisInterpolant_eq]
  simpa only [Complex.sq_norm, Complex.normSq_ofReal, ← sq] using
    (D.cell i).norm_sq_le_interpolant (D.mapsTo_Icc i hi)

theorem q_separator_exit (r : Fin n) :
    D.q (D.separator r).u = (D.cell r.castSucc).interpolant (D.separator r).u := by
  rw [← D.mark_internal, D.q_eqOn r.castSucc (right_mem_Icc.mpr (D.mark_lt _).le)]
  rfl

theorem separator_product (r : Fin n) :
    dist (D.separator r).U (D.separator r).u * dist (D.separator r).L (D.separator r).u =
      D.q (D.separator r).u - (D.separator r).u ^ 2 := by
  have hz := openSegment_subset_segment ℝ _ _ (D.separator r).onSide
  rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hz
  have h := (D.cell r.castSucc).chord_product _ _ hz
  rw [(D.exit_endpoints r).1, (D.exit_endpoints r).2, Complex.sq_norm,
    Complex.normSq_ofReal, ← sq, ← D.q_separator_exit] at h
  exact (mul_comm _ _).trans h

end AuxiliaryDevelopment

theorem IsAuxiliaryThreshold.separatorClearance_sq_le {n M B : ℕ} {r₀ : ℝ}
    {T : AuxiliaryTest n} (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    separatorClearance M B r₀ ^ 2 ≤ T.q (T.separator r).u - (T.separator r).u ^ 2 := by
  obtain ⟨hc, hl, hu⟩ := hr.separator_separation hw hM hT r
  rw [← T.separator_product, sq]
  exact mul_le_mul hu hl hc.le dist_nonneg

end DelaunayDirect.SaturatedPrice
