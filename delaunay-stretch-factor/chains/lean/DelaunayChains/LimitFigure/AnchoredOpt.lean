import DelaunayChains.LimitFigure.AnchoredAngles
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace DelaunayChains.LimitFigure

open ODEModel Set
open scoped Topology

noncomputable section

def gInterval := Icc (g0_center - 1 / 10 ^ 6) (g0_center + 1 / 10 ^ 6)
def qInterval := Icc (q0_center - 1 / 10 ^ 6) (q0_center + 1 / 10 ^ 6)

theorem mem_boxB_iff {y : ℝ × ℝ} :
    y ∈ boxB ↔ y.1 ∈ gInterval ∧ y.2 ∈ qInterval := by
  have h (x c : ℝ) : |x - c| ≤ 1 / 10 ^ 6 ↔ x ∈ Icc (c - 1 / 10 ^ 6) (c + 1 / 10 ^ 6) := by
    simp only [abs_le, mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith
  exact and_congr (h _ _) (h _ _)

theorem boxB_eq_prod : boxB = gInterval ×ˢ qInterval := Set.ext fun _ => mem_boxB_iff

theorem mem_interior_boxB_iff {y : ℝ × ℝ} :
    y ∈ interior boxB ↔ y.1 ∈ interior gInterval ∧ y.2 ∈ interior qInterval := by
  rw [boxB_eq_prod, interior_prod_eq, mem_prod]

def centerAngles : ℝ × ℝ := (g0_center, q0_center)

theorem centerAngles_mem_interior : centerAngles ∈ interior boxB := by
  rw [mem_interior_boxB_iff, gInterval, qInterval, interior_Icc, interior_Icc]
  simp [centerAngles, mem_Ioo]

theorem centerAngles_mem_boxB : centerAngles ∈ boxB := interior_subset centerAngles_mem_interior

theorem convex_boxB : Convex ℝ boxB := by
  rw [boxB_eq_prod]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

variable (fig : LimitFigureBounds)

def starAngles : ℝ × ℝ := (fig.g_star, fig.q_star)

def D_C (C : ℝ) (y : ℝ × ℝ) : ℝ := deriv (fun c => D fig c y) C

def N (C : ℝ) (y : ℝ × ℝ) : ℝ := C - D fig C y / D_C fig C y

theorem D_star : D fig fig.C_star (starAngles fig) = 0 := fig.hrootA.2.2.2.1

private theorem differentiableOn_chord {C : ℝ} (hC : C ∈ boxI) {p y : ℝ × ℝ}
    (hp : p ∈ boxB) (hy : y ∈ boxB) :
    DifferentiableOn ℝ (fun t : ℝ => D fig C (p + t • (y - p))) (Icc 0 1) :=
  (differentiableOn_D fig hC).comp (f := fun t : ℝ => p + t • (y - p))
    (by fun_prop) (fun _ ht => convex_boxB.add_smul_sub_mem hp hy ht)

theorem strictConvexOn_D {C : ℝ} (hC : C ∈ boxI) : StrictConvexOn ℝ boxB (D fig C) := by
  refine ⟨convex_boxB, ?_⟩
  intro p hp y hy hne a b ha hb hab
  have h := strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (differentiableOn_chord fig hC hp hy).continuousOn fun t ht =>
      (mul_pos (by norm_num : (0 : ℝ) < 3 / 1000) (angle_sq_pos hne)).trans_le
        (fig.hD_gq_strongly_convex C hC p hp y hy t ht)
  have he : p + b • (y - p) = a • p + b • y := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
    abel
  simpa [he] using h.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab

theorem hasDerivAt_star_chord (d : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => D fig fig.C_star (starAngles fig + t • d)) 0 0 := by
  have hi : boxB ∈ 𝓝 (starAngles fig) := by
    have bound (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h : f (starAngles fig) < 1 / 10 ^ 6) :
        ∀ᶠ y in 𝓝 (starAngles fig), f y < 1 / 10 ^ 6 :=
      hf.continuousAt.eventually_lt continuousAt_const h
    filter_upwards [bound (fun p => |p.1 - g0_center|) (by fun_prop) fig.hrootA_interior.2.1,
      bound (fun p => |p.2 - q0_center|) (by fun_prop) fig.hrootA_interior.2.2]
      with y hy₁ hy₂ using ⟨hy₁.le, hy₂.le⟩
  have hf := ((differentiableOn_D fig fig.hrootA.1).differentiableAt hi).hasFDerivAt
  let L := fderiv ℝ (D fig fig.C_star) (starAngles fig)
  have hg : L (1, 0) = 0 := (hf.comp_hasDerivAt_of_eq fig.g_star
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ fig.q_star)) rfl).unique fig.hrootA.2.2.2.2.1
  have hq : L (0, 1) = 0 := (hf.comp_hasDerivAt_of_eq fig.q_star
    ((hasDerivAt_const _ fig.g_star).prodMk (hasDerivAt_id' _)) rfl).unique fig.hrootA.2.2.2.2.2
  have hd : L d = 0 := by
    rw [show d = d.1 • ((1, 0) : ℝ × ℝ) + d.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    simp only [map_add, map_smul, hg, hq, smul_zero, add_zero]
  have hpath := ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (starAngles fig)
  rw [one_smul] at hpath
  have h := hf.comp_hasDerivAt_of_eq 0 hpath (by simp)
  change HasDerivAt _ (L d) _ at h
  rwa [hd] at h

theorem angular_loss {y : ℝ × ℝ} (hy : y ∈ boxB) :
    3 / 2000 * ((y.1 - fig.g_star) ^ 2 + (y.2 - fig.q_star) ^ 2) ≤ D fig fig.C_star y := by
  have hp : starAngles fig ∈ boxB := fig.hrootA.2.1
  by_cases he : starAngles fig = y
  · rw [← he, D_star]
    simp [starAngles]
  have h := quadratic_lower (mul_pos (by norm_num : (0 : ℝ) < 3 / 1000) (angle_sq_pos he))
    (differentiableOn_chord fig fig.hrootA.1 hp hy)
    (hasDerivAt_star_chord fig (y - starAngles fig)).deriv
    (fig.hD_gq_strongly_convex _ fig.hrootA.1 _ hp _ hy)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, D_star, zero_add] at h
  unfold starAngles at h
  linarith

theorem D_pos_of_ne_starAngles {y : ℝ × ℝ} (hy : y ∈ boxB) (hne : starAngles fig ≠ y) :
    0 < D fig fig.C_star y :=
  (mul_pos (by norm_num : (0 : ℝ) < 3 / 2000) (angle_sq_pos hne)).trans_le (angular_loss fig hy)

theorem D_C_pos {C : ℝ} (hC : C ∈ boxI) {y : ℝ × ℝ} (hy : y ∈ boxB) :
    0 < D_C fig C y :=
  lt_trans (by norm_num : (0 : ℝ) < 2) (fig.hD_C_bounds C hC y hy).1

theorem differentiableAt_D_level {C : ℝ} {y : ℝ × ℝ} (hC : C ∈ boxI) (hy : y ∈ boxB) :
    DifferentiableAt ℝ (fun c => D fig c y) C :=
  differentiableAt_of_deriv_ne_zero (D_C_pos fig hC hy).ne'

theorem N_star : N fig fig.C_star (starAngles fig) = fig.C_star := by
  simp [N, D_star]

end

end DelaunayChains.LimitFigure
