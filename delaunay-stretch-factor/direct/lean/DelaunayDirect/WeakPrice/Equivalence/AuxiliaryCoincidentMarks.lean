module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryLimitGaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Real EuclideanGeometry

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n}

namespace CellLimits

variable (C : CellLimits D) {i j : Fin n}

theorem vertex_mem_chord_line_iff (k : Fin (n + 1)) (a b x : D.boundary.CellVertex k) :
    C.vertex k x ∈ line[ℝ, C.vertex k a, C.vertex k b] ↔
      C.vertex k x ∈ s(C.vertex k a, C.vertex k b) := by
  rw [Sym2.mem_iff]
  constructor
  · intro hx
    have h := mul_dist_eq_abs_sub_sq_dist hx
      ((C.dist_vertex_center k a).trans (C.dist_vertex_center k b).symm)
    rw [C.dist_vertex_center, C.dist_vertex_center, sub_self, abs_zero,
      mul_eq_zero, dist_eq_zero, dist_eq_zero] at h
    exact h.imp Eq.symm Eq.symm
  · rintro (h | h) <;> rw [h]
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

include C in
theorem separator_eq_of_u_eq (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    D.separator i = D.separator j := by
  have hl := D.line_eq_of_inter hij (D.onSide i) (by rw [hu]; exact D.onSide j)
  have onLine (x : D.boundary.CellVertex i.succ) :=
    C.vertex_mem_chord_line_iff i.succ (C.entry i.succ + 1) (C.entry i.succ) x
  obtain ⟨ha, hb⟩ := C.entry_endpoints i
  simp only [ha, hb, hl] at onLine
  have he := C.exit_endpoints j
  rw [← hij] at he
  have hL := onLine (C.exit i.succ)
  have hU := onLine (C.exit i.succ + 1)
  rw [he.1] at hL
  rw [he.2] at hU
  apply Separator.eq_of_pair
  exact (Sym2.mem_and_mem_iff (D.ne j)).mp
    ⟨hL.mp (left_mem_affineSpan_pair _ _ _), hU.mp (right_mem_affineSpan_pair _ _ _)⟩

include C in
theorem u_eq_iff_endpoints_eq (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔ D.L i = D.L j ∧ D.U i = D.U j := by
  constructor
  · intro hu
    have h := C.separator_eq_of_u_eq hij hu
    exact ⟨congrArg Separator.L h, congrArg Separator.U h⟩
  · intro h
    exact congrArg Separator.u (Separator.eq_of_pair (p := D.separator i) (q := D.separator j)
      (Sym2.eq_iff.mpr (.inl h)))

theorem gap_add_eq_two_pi_of_u_eq (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    C.gap i.succ (C.entry i.succ) + C.gap i.succ (C.exit i.succ) = 2 * π := by
  obtain ⟨hL, hU⟩ := (C.u_eq_iff_endpoints_eq hij).mp hu
  have he := C.exit_endpoints j
  have hg := (C.separator_gaps_mem j).1
  rw [← hij] at he hg
  have ha := (C.separator_gaps_mem i).2
  have hin := C.rotate_gap i.succ (C.entry i.succ)
  have hout := C.rotate_gap i.succ (C.exit i.succ)
  rw [(C.entry_endpoints i).1, (C.entry_endpoints i).2] at hin
  rw [he.1, he.2, ← hL, ← hU] at hout
  have hn : D.L i - C.center i.succ ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [← dist_pos, ← (C.entry_endpoints i).2, C.dist_vertex_center]
    exact C.radius_pos _
  apply eq_of_circleMap_eq (c := 0) one_ne_zero
    (abs_lt.mpr ⟨by linarith only [ha.1, hg.1], by linarith only [ha.2, hg.2]⟩)
  apply mul_right_cancel₀ hn
  rw [← one_mul (1 : ℝ), ← circleMap_zero_mul, mul_assoc, hout, hin,
    ← zero_add (2 * π), periodic_circleMap]
  simp [circleMap_zero]

theorem gap_add_eq_two_pi_iff (k : Fin (n + 1)) {a b : D.boundary.CellVertex k}
    (hab : a ≠ b) :
    C.gap k a + C.gap k b = 2 * π ↔ ∀ x, x ≠ a → x ≠ b → C.gap k x = 0 := by
  rw [← Finset.sum_pair (f := C.gap k) hab, ← C.sum_gap k]
  constructor
  · intro h x hxa hxb
    have hx : x ∉ ({a, b} : Finset _) := by simp [hxa, hxb]
    exact ((C.gap_mem k x).1.eq_or_lt.resolve_right fun hp =>
      h.not_lt (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ x)
        hx hp (fun y _ _ => (C.gap_mem k y).1))).symm
  · intro h
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2

end CellLimits

namespace InternalRuns

theorem eq_across_run {m : ℕ} [NeZero m] {α : Type*} (v : Fin m → α) {a b : Fin m}
    (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → v x = v (x + 1)) :
    v (a + 1) = v b := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    suffices ∀ t, v (a + 1) = v (lower a b t) by
      simpa only [lower_last] using this (Fin.last _)
    intro t
    induction t using Fin.induction with
    | zero => rw [lower_zero]
    | succ t ih =>
      obtain ⟨ha, hb⟩ := (side_partition hab (lowerSide a b t)).mp ⟨.inl t, rfl⟩
      refine ih.trans ?_
      rw [(lower_step a b t).1, (lower_step a b t).2]
      exact h _ ha hb

end InternalRuns

namespace CellLimits

variable (C : CellLimits D) {i j : Fin n}

theorem u_eq_iff_zero_outer_gaps (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔ ∀ x, x ≠ C.entry i.succ → x ≠ C.exit i.succ → C.gap i.succ x = 0 := by
  constructor
  · intro hu
    exact (C.gap_add_eq_two_pi_iff _ (C.entry_ne_exit _)).mp
      (C.gap_add_eq_two_pi_of_u_eq hij hu)
  · intro h
    have step (x) (ha : x ≠ C.entry i.succ) (hb : x ≠ C.exit i.succ) :=
      (C.vertex_eq_succ_iff i.succ x).mpr (h x ha hb)
    have hl := InternalRuns.eq_across_run (C.vertex i.succ) (C.entry_ne_exit i.succ) step
    have hu := InternalRuns.eq_across_run (C.vertex i.succ) (C.entry_ne_exit i.succ).symm
      (fun x hb ha => step x ha hb)
    have he := C.exit_endpoints j
    rw [← hij] at he
    rw [(C.entry_endpoints i).2, he.1] at hl
    rw [he.2, (C.entry_endpoints i).1] at hu
    exact (C.u_eq_iff_endpoints_eq hij).mpr ⟨hl, hu.symm⟩

theorem u_eq_iff_gap_add_eq_two_pi (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔
      C.gap i.succ (C.entry i.succ) + C.gap j.castSucc (C.exit j.castSucc) = 2 * π := by
  rw [← hij, C.gap_add_eq_two_pi_iff _ (C.entry_ne_exit _)]
  exact C.u_eq_iff_zero_outer_gaps hij

theorem u_lt_iff_exists_pos_outer_gap (hij : i.succ = j.castSucc) :
    D.u i < D.u j ↔ ∃ x, x ≠ C.entry i.succ ∧ x ≠ C.exit i.succ ∧ 0 < C.gap i.succ x := by
  have hle := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, C.u_eq_iff_zero_outer_gaps hij]
  simp only [not_forall, exists_prop]
  exact exists_congr fun x => and_congr_right' (and_congr_right'
    (ne_comm.trans (C.gap_mem i.succ x).1.lt_iff_ne.symm))

end CellLimits

end DelaunayDirect.SaturatedPrice
