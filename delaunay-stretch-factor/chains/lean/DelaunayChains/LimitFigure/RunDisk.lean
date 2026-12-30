import DelaunayChains.Basic
import DelaunayChains.LimitFigure.PlanarRun

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

def toPt : ℂ ≃ₗᵢ[ℝ] Pt := Complex.orthonormalBasisOneI.repr

@[simp] theorem x_toPt (z : ℂ) : DelaunayChains.x (toPt z) = z.re := rfl
@[simp] theorem y_toPt (z : ℂ) : DelaunayChains.y (toPt z) = z.im := rfl

def PlanarRun.centerSpeed (R : PlanarRun) (x d : ℝ) : ℝ :=
  R.radius x * (1 + d) / (R.t x * ell (R.t x))

namespace IsPlanarRun

open PlanarRun

variable {C a g x d : ℝ} {R : PlanarRun} (S : IsPlanarRun C a g R)

def disk (frame : ℂ ≃ₗᵢ[ℝ] Pt) (hx : x ∈ Icc a g) : Disk :=
  ⟨frame (R.center x), R.radius x, S.radius_pos hx⟩

include S

theorem contacts (frame : ℂ ≃ₗᵢ[ℝ] Pt) (hx : x ∈ Icc a g) :
    frame (R.A x) ∈ (S.disk frame hx).circle ∧ frame (R.Y x) ∈ (S.disk frame hx).circle := by
  simp only [Disk.mem_circle, disk, frame.dist_map]
  constructor
  · simp [PlanarRun.center, abs_of_pos (S.radius_pos hx)]
  · rw [S.center_eq hx]
    simp [abs_of_pos (S.radius_pos hx)]

theorem radius_deriv (hx : x ∈ Icc a g) (hd : HasDerivWithinAt R.t d (Icc a g) x) :
    HasDerivWithinAt R.radius (-(R.radius x * (1 + d) / R.t x)) (Icc a g) x := by
  have ht := (S.control_mem hx).1.ne'
  refine ((S.height hx).fun_div hd ht).congr_deriv ?_
  rw [← S.radius_mul_control hx]
  field_simp
  ring

theorem radius_rate_eq (hx : x ∈ Icc a g) (d : ℝ) :
    -(R.radius x * (1 + d) / R.t x) = -R.centerSpeed x d * ell (R.t x) := by
  rw [centerSpeed, ← div_div, neg_mul, div_mul_cancel₀ _ (ell_pos (S.control_mem hx)).ne']

theorem alpha_deriv (hx : x ∈ Icc a g) (hd : HasDerivWithinAt R.t d (Icc a g) x) :
    HasDerivWithinAt R.alpha (1 + d / ell (R.t x)) (Icc a g) x := by
  have ht := S.control_mem hx
  have hp := hasDerivWithinAt_arcsin_comp ⟨neg_one_lt_zero.trans ht.1, ht.2⟩ hd
  exact (hasDerivAt_id' x).hasDerivWithinAt.add hp

theorem center_deriv (hx : x ∈ Icc a g) (hd : HasDerivWithinAt R.t d (Icc a g) x) :
    HasDerivWithinAt R.center (R.centerSpeed x d * unitDir x) (Icc a g) x := by
  have ht := S.control_mem hx
  have ha := (hasDerivAt_unitDir (R.alpha x)).scomp_hasDerivWithinAt x (S.alpha_deriv hx hd)
  have hr := (S.radius_deriv hx hd).ofReal_comp
  refine ((S.short x hx).sub (hr.mul ha)).congr_deriv ?_
  calc
    _ = R.centerSpeed x d * unitDir (-arcsin (R.t x)) * unitDir (R.alpha x) := by
      rw [unitDir_neg_arcsin ht, velA, centerSpeed, Complex.real_smul, Function.comp_apply, v_eq]
      push_cast
      field_simp [ht.1.ne', (ell_pos ht).ne']
      ring
    _ = _ := by rw [mul_assoc, ← unitDir_add, alpha, add_comm x, neg_add_cancel_left]

theorem conj_center_deriv (hx : x ∈ Icc a g) (hd : HasDerivWithinAt R.t d (Icc a g) x) :
    HasDerivWithinAt (fun u => conj (R.center u))
      (R.centerSpeed x d * unitDir (-x)) (Icc a g) x := by
  simpa using hasDerivWithinAt_conj (S.center_deriv hx hd)

theorem matched_motion (fig : LimitFigureBounds) (hC : C ∈ boxI)
    (hI : Icc a g ⊆ J_anchor fig.H) (ht : EqOn R.t (fig.tFam C) (Icc a g))
    (hx : x ∈ Icc a g) :
    let d := odeRHS C x (R.t x)
    let l := R.centerSpeed x d
    0 < l ∧ HasDerivWithinAt R.radius (-l * ell (R.t x)) (Icc a g) x ∧
      HasDerivWithinAt R.center (l * unitDir x) (Icc a g) x ∧
      HasDerivWithinAt (fun u => conj (R.center u)) (l * unitDir (-x)) (Icc a g) x := by
  intro d l
  have hd : HasDerivWithinAt R.t d (Icc a g) x := by
    unfold d
    rw [ht hx]
    exact (((fig.htFam_anchor C hC).1 x (hI hx)).2.2.2.mono hI).congr_of_mem (fun _ hu => ht hu) hx
  have hd₁ : 0 < 1 + d := by
    unfold d
    rw [ht hx]
    linarith [(fig.hstrip_t C hC x (hI hx)).2.2.1]
  refine ⟨div_pos (mul_pos (S.radius_pos hx) hd₁)
    (mul_pos (S.control_mem hx).1 (ell_pos (S.control_mem hx))), ?_,
    S.center_deriv hx hd, S.conj_center_deriv hx hd⟩
  exact (S.radius_deriv hx hd).congr_deriv (S.radius_rate_eq hx d)

end IsPlanarRun

end

end DelaunayChains.LimitFigure
