module

public import DelaunayDirect.DelaunayCompletion.VertexLink
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real Set
open scoped EuclideanGeometry

def planarArg (v : Pt) : ℝ := (⟨x v, y v⟩ : ℂ).arg

theorem vector_planarArg (v : Pt) : v = ‖v‖ • unitDir (planarArg v) := by
  let z : ℂ := ⟨x v, y v⟩
  have eq : v = ‖z‖ • unitDir (planarArg v) := by
    ext i
    fin_cases i
    · exact (Complex.norm_mul_cos_arg z).symm
    · exact (Complex.norm_mul_sin_arg z).symm
  have hn := congrArg norm eq
  rw [norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg (norm_nonneg _)] at hn
  rwa [hn]

theorem exists_argument_Ico (v : Pt) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), v = ‖v‖ • unitDir θ := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (planarArg v) α
  refine ⟨_, hk, ?_⟩
  rw [zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, unitDir_add_int_mul_two_pi]
  exact vector_planarArg v

theorem PositiveTriangle.next_argument {A B C : Pt} {α : ℝ} (pos : 0 < orient A B C)
    (dir : B - A = ‖B - A‖ • unitDir α) :
    C - A = ‖C - A‖ • unitDir (α + ∠ B A C) := by
  have len := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_orient_ne_zero pos.ne').symm)
  rw [orient_eq_det₂, dir, det₂_smul_left] at pos
  have det := pos_of_mul_pos_right pos len.le
  have eq := EdgeFrame.resolve (unitDir α) (C - A)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← abs_of_pos det, ← sin_angle_mul_norms, norm_unitDir, one_mul, one_pow, one_smul] at eq
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, dir,
    InnerProductGeometry.angle_smul_left_of_pos _ _ len, unitDir_add, smul_add,
    ← mul_smul, ← mul_smul, mul_comm ‖C - A‖, mul_comm ‖C - A‖]
  exact eq.symm

namespace IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P : ι → Pt} {x : ι} {n : ℕ} {V : ℕ → ι}

def linkAngle (P : ι → Pt) (x : ι) (V : ℕ → ι) (i : ℕ) : ℝ :=
  ∠ (P (V i)) (P x) (P (V (i + 1)))

def linkArg (P : ι → Pt) (x : ι) (V : ℕ → ι) (i : ℕ) : ℝ :=
  planarArg (P (V 0) - P x) + ∑ j ∈ Finset.range i, linkAngle P x V j

theorem linkArg_succ (P : ι → Pt) (x : ι) (V : ℕ → ι) (i : ℕ) :
    linkArg P x V (i + 1) = linkArg P x V i + linkAngle P x V i := by
  rw [linkArg, Finset.sum_range_succ, ← add_assoc, linkArg]

namespace LinkCycle

variable (c : LinkCycle F x n V) (s : FaceSigns F P)
include c s

theorem angle_mem_Ioo (i : ℕ) : linkAngle P x V i ∈ Ioo 0 π :=
  oppositeAngle_mem_Ioo (s.incident_pos (c.face i).rotate).ne'

theorem strict_args : StrictMono (linkArg P x V) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [linkArg_succ]
  exact lt_add_of_pos_right _ (c.angle_mem_Ioo s i).1

theorem vector (i : ℕ) :
    P (V i) - P x = ‖P (V i) - P x‖ • unitDir (linkArg P x V i) := by
  induction i with
  | zero => simpa [linkArg] using vector_planarArg (P (V 0) - P x)
  | succ i ih =>
    rw [linkArg_succ]
    exact PositiveTriangle.next_argument (s.incident_pos (c.face i)) ih

theorem angle_sum :
    ∃ k : ℤ, 0 < k ∧ ∑ i ∈ Finset.range n, linkAngle P x V i = k * (2 * π) := by
  have len := sub_ne_zero.mpr (ne_of_orient_ne_zero (s.incident_pos (c.face 0)).ne').symm
  have last := c.vector s n
  rw [c.closes] at last
  have eq := (smul_right_inj (norm_ne_zero_iff.mpr len)).mp (last.symm.trans (c.vector s 0))
  have same : cos (linkArg P x V n - linkArg P x V 0) = 1 := by
    rw [← inner_unitDir, eq, inner_unitDir, sub_self, cos_zero]
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp same
  have pos := sub_pos.mpr (c.strict_args s c.count_pos)
  rw [← hk] at pos
  refine ⟨k, Int.cast_pos.mp (pos_of_mul_pos_left pos two_pi_pos.le), ?_⟩
  simpa [linkArg] using hk.symm

theorem full_turn : linkArg P x V 0 + 2 * π ≤ linkArg P x V n := by
  obtain ⟨k, hk, sum⟩ := c.angle_sum s
  have one : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  simpa [linkArg, sum] using mul_le_mul_of_nonneg_right one two_pi_pos.le

theorem sector (v : Pt) :
    ∃ i < n, ∃ θ ∈ Ico (linkArg P x V i) (linkArg P x V (i + 1)),
      v = ‖v‖ • unitDir θ := by
  obtain ⟨θ, ⟨lo, hi⟩, dir⟩ := exists_argument_Ico v (linkArg P x V 0)
  have bound := hi.trans_le (c.full_turn s)
  have ex : ∃ j, θ < linkArg P x V (j + 1) :=
    ⟨n, bound.trans (c.strict_args s (Nat.lt_succ_self _))⟩
  let i := Nat.find ex
  have left : linkArg P x V i ≤ θ := by
    cases he : i with
    | zero => exact lo
    | succ j => exact le_of_not_gt (Nat.find_min ex (show j < i by omega))
  exact ⟨i, (c.strict_args s).lt_iff_lt.mp (left.trans_lt bound), θ,
    ⟨left, Nat.find_spec ex⟩, dir⟩

theorem sector_cover (q : Pt) :
    ∃ i < n, 0 ≤ orient (P x) (P (V i)) q ∧ 0 ≤ orient (P (V (i + 1))) (P x) q := by
  obtain ⟨i, hi, θ, ⟨lo, up⟩, dir⟩ := c.sector s (q - P x)
  have gap := (c.angle_mem_Ioo s i).2
  have step := linkArg_succ P x V i
  refine ⟨i, hi, ?_, ?_⟩
  · rw [orient_eq_det₂, c.vector s i, dir, det₂_smul_left, det₂_unitDir_smul]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr lo) (by linarith)))
  · rw [orient_reverse, orient_eq_det₂, c.vector s (i + 1), dir, det₂_smul_left,
      det₂_unitDir_smul, ← mul_neg, ← mul_neg, ← sin_neg, neg_sub]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr up.le) (by linarith)))

end LinkCycle
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
