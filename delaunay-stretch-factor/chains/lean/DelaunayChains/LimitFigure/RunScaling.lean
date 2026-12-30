import DelaunayChains.LimitFigure.Placements

namespace DelaunayChains.LimitFigure

open Set

noncomputable section

variable {C a b g j x l : ℝ} {R S : PlanarRun}

theorem IsPlanarRun.restrict (hR : IsPlanarRun C a g R) (hi : Icc j b ⊆ Icc a g) :
    IsPlanarRun C j b R := by
  refine ⟨⟨hR.scalar.continuous.mono hi, fun y hy => hR.scalar.control y (hi hy), ?_⟩,
    fun y hy => hR.positive y (hi hy), fun y hy => (hR.short y (hi hy)).mono hi⟩
  intro y hy
  have hd := hR.scalar.flow y (hi hy)
  exact ⟨hd.height.mono hi, hd.horizontal.mono hi, hd.label.mono hi⟩

private theorem scaled_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f p v : ℝ → E} (hf : ∀ y ∈ Icc a g, HasDerivWithinAt f (v y) (Icc a g) y)
    (hp : ∀ y ∈ Icc a g, HasDerivWithinAt p (l • v y) (Icc a g) y)
    (hx : x ∈ Icc a g) : p x = p a + l • (f x - f a) := by
  let q := fun z => p a + l • (f z - f a)
  have hq (y) (hy : y ∈ Icc a g) : HasDerivWithinAt q (l • v y) (Icc a g) y :=
    (((hf y hy).sub_const (f a)).const_smul l).const_add (p a)
  exact eq_of_has_deriv_right_eq (f' := fun y => l • v y)
    (fun y hy => (hp y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy))
    (fun y hy => (hq y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy))
    (fun y hy => (hp y hy).continuousWithinAt) (fun y hy => (hq y hy).continuousWithinAt)
    (by simp [q]) x hx

theorem IsPlanarRun.rescale (hR : IsPlanarRun C a g R) (hS : IsPlanarRun C a g S)
    (ht : EqOn S.t R.t (Icc a g)) (h₀ : S.h a = l * R.h a) (hx : x ∈ Icc a g) :
    S.h x = l * R.h x ∧
    S.A x = S.A a + l * (R.A x - R.A a) ∧
    S.FA x = S.FA a + l * (R.FA x - R.FA a) := by
  have hh (y) (hy : y ∈ Icc a g) : S.h y = l * R.h y := by
    have hi : (∫ z in a..y, 1 / S.t z) = ∫ z in a..y, 1 / R.t z := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hy.1]
      exact fun z hz => congrArg (fun t : ℝ => 1 / t) (ht (Icc_subset_Icc le_rfl hy.2 hz))
    rw [hS.scalar.height_eq hy, hR.scalar.height_eq hy, runHeight, runHeight, h₀, hi, mul_assoc]
  have hv (y) (hy : y ∈ Icc a g) : S.v y = l * R.v y := by
    rw [PlanarRun.v, PlanarRun.v, runSpeed, runSpeed, hh y hy, ht hy]
    ring
  refine ⟨hh x hx, ?_, ?_⟩
  · rw [← Complex.real_smul]
    refine scaled_displacement hR.short (fun y hy => (hS.short y hy).congr_deriv ?_) hx
    rw [PlanarRun.velA, PlanarRun.velA, hv y hy, PlanarRun.alpha, PlanarRun.alpha,
      ht hy, Complex.real_smul, Complex.ofReal_mul]
    ring
  · exact scaled_displacement (v := R.v) (l := l) (fun _ hy => hR.short_label hy)
      (fun y hy => (hS.short_label hy).congr_deriv (hv y hy)) hx

namespace RunTemplates

open Real
open scoped ComplexConjugate

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_from_M {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.h x = p.lambda0 * p.M.h x ∧
    p.AU x = p.Df + p.lambda0 * conj (p.M.A x - p.M.A p.j) ∧
    p.U.FA x = 2 * sin p.w + p.lambda0 * (p.M.FA x - p.M.FA p.j) := by
  have h₀ : p.U.h p.j = p.lambda0 * p.M.h p.j := by
    rw [p.U_initial.1, lambda0, div_mul_cancel₀ _ p.hM_j_pos.ne']
  obtain ⟨hh, hA, hF⟩ := (p.isRun_M.restrict p.U_subset_M).rescale p.isRun_U
    (fun _ _ => rfl) h₀ hx
  refine ⟨hh, ?_, ?_⟩
  · rw [AU, hA, map_add, map_mul, Complex.conj_ofReal, ← AU, p.U_initial.2.1]
  · rw [hF, p.U_initial.2.2]

theorem U_height_eq_ratio {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.h x = sin p.w * (p.M.h x / p.M.h p.j) := by
  rw [(p.U_from_M hx).1, lambda0, div_mul_eq_mul_div, mul_div_assoc]

theorem M_height_ratio_eq_exp {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.M.h x / p.M.h p.j = exp (-(∫ u in p.j..x, 1 / p.M.t u)) := by
  apply mul_left_cancel₀ p.sin_w_pos.ne'
  rw [← p.U_height_eq_ratio hx, p.isRun_U.scalar.height_eq hx, runHeight, p.U_initial.1]
  rfl

theorem κ_eq_lambda0_mul_R : p.κ = p.lambda0 * p.R := by
  rw [κ, (p.U_from_M (right_mem_Icc.mpr p.order.2.le)).1, R, mul_div_assoc]

theorem κ_eq_rho_mul_height_ratio :
    p.κ = ODEModel.rho_ratio fig.wfun p.q * (p.M.h p.g / p.M.h p.j) := by
  rw [κ, p.U_height_eq_ratio (right_mem_Icc.mpr p.order.2.le), mul_div_right_comm]
  rfl

end RunTemplates

end

end DelaunayChains.LimitFigure
