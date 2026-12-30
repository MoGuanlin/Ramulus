module

public import DelaunayStretch.Criticality.OppositeVariation
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set Side
open scoped InnerProductSpace Topology

theorem min_deriv_le_of_min_sub_le {f g l : ℝ → ℝ} {a b c : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hl : HasDerivAt l c 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), min (f t - f 0) (g t - g 0) ≤ l t - l 0) :
    min a b ≤ c := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope_zero_right.min hg.tendsto_slope_zero_right)
    hl.tendsto_slope_zero_right
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (hp : 0 < t)
  simp only [zero_add, smul_eq_mul, ← mul_min_of_nonneg _ _ (inv_pos.mpr hp).le]
  exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr hp).le

theorem mem_segment_of_min_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : V} (h : ∀ v, min ⟪a, v⟫_ℝ ⟪b, v⟫_ℝ ≤ ⟪c, v⟫_ℝ) :
    c ∈ segment ℝ a b := by
  have hk : IsCompact (segment ℝ a b) := by
    rw [← convexHull_pair]
    exact ((finite_singleton _).insert _).isCompact_convexHull ℝ
  have hc : Convex ℝ (segment ℝ a b) := convex_segment a b
  obtain ⟨z, hz, he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨a, left_mem_segment ℝ a b⟩ hk.isComplete hc c
  by_contra hn
  have hp : 0 < ⟪z - c, z - c⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hz)))
  rw [inner_sub_left, sub_pos] at hp
  have sep (w : V) (hw : w ∈ segment ℝ a b) : ⟪c, z - c⟫_ℝ < ⟪w, z - c⟫_ℝ := by
    have hw' := (norm_eq_iInf_iff_real_inner_le_zero hc hz).mp he w hw
    rw [← neg_sub z c, inner_neg_left, neg_nonpos, real_inner_comm, inner_sub_left,
      sub_nonneg] at hw'
    exact hp.trans_le hw'
  exact (lt_min (sep a (left_mem_segment ℝ a b)) (sep b (right_mem_segment ℝ a b))).not_ge
    (h (z - c))

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def oppositeSpan (q : OppositeParams) : ℝ := ‖C.oppositeVector j q‖

def oppositeCost₁ (q : OppositeParams) : ℝ :=
  C.oppositeCost j (q 0) (q 2) / C.g j.castSucc.succ

def oppositeCost₂ (q : OppositeParams) : ℝ :=
  (C.symmetry .reverse).oppositeCost j.rev (q 1) (q 2) / C.g j.castSucc.succ

def oppositePartials : Pt :=
  !₂[Wedge.E (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc),
     Wedge.D (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc)]

def oppositeSpanGradient : OppositeParams :=
  !₂[y (C.tipVector j), y ((C.symmetry .reverse).tipVector j.rev), sin (C.normalAngle j)]

def oppositeCostGradient₁ : OppositeParams :=
  !₂[x (C.oppositePartials j), 0, y (C.oppositePartials j)]

def oppositeCostGradient₂ : OppositeParams :=
  let V := (C.symmetry .reverse).oppositePartials j.rev
  !₂[0, x V, y V]

theorem oppositeVector_zero :
    C.oppositeVector j 0 = !₂[C.L / C.g j.castSucc.succ, 0] := by
  simpa [oppositeVector] using C.tipVector_displacement j

theorem oppositeSpan_zero : C.oppositeSpan j 0 = C.L / C.g j.castSucc.succ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (div_pos C.L_pos (C.g_pos j)).le).mp
  rw [← real_inner_self_eq_norm_sq, inner_coordinates, C.oppositeVector_zero]
  simp [x, y, sq]

private theorem inner_three (a b c : ℝ) (v : OppositeParams) :
    ⟪(!₂[a, b, c] : OppositeParams), v⟫_ℝ = a * v 0 + b * v 1 + c * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private theorem hasDerivAt_line (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v

private theorem hasDerivAt_gradient_line {f : OppositeParams → ℝ} {g : OppositeParams}
    (hf : HasGradientAt f g 0) (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => f (t • v)) ⟪g, v⟫_ℝ 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line v) (zero_smul ℝ v).symm

private theorem hasFDerivAt_coord (i : Fin 3) :
    HasFDerivAt (fun q : OppositeParams => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem hasDerivAt_oppositeVector (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => C.oppositeVector j (t • v))
      (-(v 0) • quarterTurn (C.tipVector j) + v 2 • upper.chordDir (C.normalAngle j) +
        -(v 1) • quarterTurn ((C.symmetry .reverse).tipVector j.rev)) 0 := by
  have hr (i : Fin 3) (d : Pt) :
      HasDerivAt (fun t : ℝ => rotateVector (-((t • v) i)) d) (-(v i) • quarterTurn d) 0 := by
    simpa [neg_mul, mul_comm] using hasDerivAt_rotateVector_mul (-(v i)) d 0
  have hb := ((hasDerivAt_mul_const (x := 0) (v 2)).const_add 1).smul_const
    (upper.chordDir (C.normalAngle j))
  exact ((hr 0 _).fun_add hb).fun_add (hr 1 _)

theorem hasDerivAt_oppositeSpan (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => C.oppositeSpan j (t • v)) ⟪C.oppositeSpanGradient j, v⟫_ℝ 0 := by
  have hL := div_pos C.L_pos (C.g_pos j)
  have h₀ : ‖C.oppositeVector j ((0 : ℝ) • v)‖ = C.L / C.g j.castSucc.succ := by
    rw [zero_smul]
    exact C.oppositeSpan_zero j
  have hd := (C.hasDerivAt_oppositeVector j v).norm_sq.sqrt (pow_ne_zero 2 (h₀.trans_ne hL.ne'))
  simp only [sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hd
  refine hd.congr_deriv ?_
  rw [h₀, inner_coordinates, zero_smul, C.oppositeVector_zero, oppositeSpanGradient, inner_three]
  change (C.L / C.g j.castSucc.succ * _ + 0 * _) / _ = _
  rw [zero_mul, add_zero, mul_div_cancel_left₀ _ hL.ne']
  simp [x, quarterTurn, chordDir, y]
  ring

theorem hasGradientAt_oppositeSpan :
    HasGradientAt (C.oppositeSpan j) (C.oppositeSpanGradient j) 0 := by
  have hr (k : Fin 3) (d : Pt) :
      DifferentiableAt ℝ (fun q : OppositeParams => rotateVector (-(q k)) d) 0 :=
    ((contDiff_rotateVector d).differentiable (by simp) _).comp 0
      (hasFDerivAt_coord k).differentiableAt.neg
  have hb := ((hasFDerivAt_coord 2).const_add 1).smul_const (upper.chordDir (C.normalAngle j))
  have hv : DifferentiableAt ℝ (C.oppositeVector j) 0 :=
    ((hr 0 _).add hb.differentiableAt).add (hr 1 _)
  have hn : C.oppositeVector j 0 ≠ 0 :=
    norm_ne_zero_iff.mp ((C.oppositeSpan_zero j).trans_ne (div_pos C.L_pos (C.g_pos j)).ne')
  have hd := (hv.norm ℝ hn).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.mpr (hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_))
  exact (hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_line v) (zero_smul ℝ v).symm).unique
    (C.hasDerivAt_oppositeSpan j v)

private theorem hasGradientAt_cost (hw : C.IsWedge j.castSucc) (i : Fin 3)
    (G : OppositeParams) (hG : ∀ v : OppositeParams,
      ⟪G, v⟫_ℝ = x (C.oppositePartials j) * v i + y (C.oppositePartials j) * v 2) :
    HasGradientAt (fun q : OppositeParams => C.oppositeCost j (q i) (q 2) / C.g j.castSucc.succ)
      G 0 := by
  let b := C.g j.castSucc.succ
  let w := C.meanRailAngle j.castSucc
  let F := fun q : OppositeParams => (w + q i, (1 + q 2) * b)
  have h₀ : F 0 = (w, b) := by simp [F]
  have hf := hw.hasFDerivAt_f
  dsimp only at hf
  rw [← h₀] at hf
  have hd := ((hasFDerivAt_coord i).const_add w).prodMk
    (((hasFDerivAt_coord 2).const_add 1).mul_const b)
  simp only [div_eq_inv_mul, hasGradientAt_iff_hasFDerivAt]
  refine ((hf.comp 0 hd).const_mul b⁻¹).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change b⁻¹ * (b * x (C.oppositePartials j) * v i + y (C.oppositePartials j) * (b * v 2)) =
    ⟪G, v⟫_ℝ
  rw [hG, ← inv_mul_cancel_left₀ (C.g_pos j).ne' (x (C.oppositePartials j) * v i +
    y (C.oppositePartials j) * v 2)]
  congr 1
  ring

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem hasGradientAt_oppositeCost₁ :
    HasGradientAt (C.oppositeCost₁ j) (C.oppositeCostGradient₁ j) 0 := by
  apply C.hasGradientAt_cost j ⟨upper, h.left⟩ 0
  intro v
  rw [oppositeCostGradient₁, inner_three, zero_mul, add_zero]

theorem hasGradientAt_oppositeCost₂ :
    HasGradientAt (C.oppositeCost₂ j) (C.oppositeCostGradient₂ j) 0 := by
  unfold oppositeCost₂
  rw [← C.reverse_gate_length j]
  apply (C.symmetry .reverse).hasGradientAt_cost j.rev ⟨upper, h.reverse.left⟩ 1
  intro v
  rw [oppositeCostGradient₂, inner_three, zero_mul, zero_add]

theorem hasDerivAt_oppositeCost₁ (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => C.oppositeCost₁ j (t • v)) ⟪C.oppositeCostGradient₁ j, v⟫_ℝ 0 :=
  hasDerivAt_gradient_line h.hasGradientAt_oppositeCost₁ v

theorem hasDerivAt_oppositeCost₂ (v : OppositeParams) :
    HasDerivAt (fun t : ℝ => C.oppositeCost₂ j (t • v)) ⟪C.oppositeCostGradient₂ j, v⟫_ℝ 0 :=
  hasDerivAt_gradient_line h.hasGradientAt_oppositeCost₂ v

variable (hr : C.P / C.L = R_n (n + 1)) (hn : ¬ Critical C.weight (.rung j))
include hr hn

section Price
omit hr hn
variable {ρ : ℝ}

theorem min_inner_le_of_min_cost_sub_le
    (hb : ∀ᶠ q in 𝓝 0, min (C.oppositeCost₁ j q - C.oppositeCost₁ j 0)
        (C.oppositeCost₂ j q - C.oppositeCost₂ j 0) ≤
      ρ * (C.oppositeSpan j q - C.oppositeSpan j 0)) (v : OppositeParams) :
    min ⟪C.oppositeCostGradient₁ j, v⟫_ℝ ⟪C.oppositeCostGradient₂ j, v⟫_ℝ ≤
      ⟪ρ • C.oppositeSpanGradient j, v⟫_ℝ := by
  rw [real_inner_smul_left]
  apply min_deriv_le_of_min_sub_le (h.hasDerivAt_oppositeCost₁ v) (h.hasDerivAt_oppositeCost₂ v)
    ((C.hasDerivAt_oppositeSpan j v).const_mul ρ)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (hasDerivAt_line v).continuousAt.tendsto
  simpa only [zero_smul, mul_sub] using ht.eventually hb

theorem gradient_mem_segment_of_min_inner_le
    (hd : ∀ v : OppositeParams,
      min ⟪C.oppositeCostGradient₁ j, v⟫_ℝ ⟪C.oppositeCostGradient₂ j, v⟫_ℝ ≤
        ⟪ρ • C.oppositeSpanGradient j, v⟫_ℝ) :
    ρ • gradient (C.oppositeSpan j) 0 ∈
      segment ℝ (gradient (C.oppositeCost₁ j) 0) (gradient (C.oppositeCost₂ j) 0) := by
  rw [(C.hasGradientAt_oppositeSpan j).gradient, h.hasGradientAt_oppositeCost₁.gradient,
    h.hasGradientAt_oppositeCost₂.gradient]
  exact mem_segment_of_min_inner_le hd

theorem stationarity_of_gradient_mem_segment (hρ : 0 < ρ)
    (hg : ρ • gradient (C.oppositeSpan j) 0 ∈
      segment ℝ (gradient (C.oppositeCost₁ j) 0) (gradient (C.oppositeCost₂ j) 0)) :
    let R := C.symmetry .reverse
    let V₁ := C.oppositePartials j
    let V₂ := R.oppositePartials j.rev
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧
      ρ * y (C.tipVector j) = p₁ * x V₁ ∧
      ρ * y (R.tipVector j.rev) = p₂ * x V₂ ∧
      ρ • (!₂[cos (C.normalAngle j), sin (C.normalAngle j)] : Pt) = p₁ • V₁ + p₂ • V₂ := by
  intro R V₁ V₂
  obtain ⟨p₁, p₂, _, _, hs, he⟩ := hg
  rw [(C.hasGradientAt_oppositeSpan j).gradient, h.hasGradientAt_oppositeCost₁.gradient,
    h.hasGradientAt_oppositeCost₂.gradient] at he
  have h₁ : ρ * y (C.tipVector j) = p₁ * x V₁ := by
    have e := congrArg (fun v : OppositeParams => v 0) he.symm
    change ρ * y (C.tipVector j) = p₁ * x V₁ + p₂ * 0 at e
    rwa [mul_zero, add_zero] at e
  have h₂ : ρ * y (R.tipVector j.rev) = p₂ * x V₂ := by
    have e := congrArg (fun v : OppositeParams => v 1) he.symm
    change ρ * y (R.tipVector j.rev) = p₁ * 0 + p₂ * x V₂ at e
    rwa [mul_zero, zero_add] at e
  have hw₁ : C.IsWedge j.castSucc := ⟨upper, h.left⟩
  have hw₂ : R.IsWedge j.rev.castSucc := ⟨upper, h.reverse.left⟩
  obtain ⟨hH₁, hH₂, hsum⟩ := C.tipVector_heights j
  refine ⟨p₁, p₂, (mul_pos_iff_of_pos_right hw₁.E_pos).mp ((mul_pos hρ hH₁).trans_eq h₁),
    (mul_pos_iff_of_pos_right hw₂.E_pos).mp ((mul_pos hρ hH₂).trans_eq h₂), hs, h₁, h₂, ?_⟩
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change ρ * cos (C.normalAngle j) = p₁ * x V₁ + p₂ * x V₂
    rw [← hsum, mul_add, h₁, h₂]
  · exact congrArg (fun v : OppositeParams => v 2) he.symm

end Price

end OppositeTies
end DiskChain
end DelaunayStretch
