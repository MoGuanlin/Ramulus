module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.InverseMap
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function
open scoped Topology

variable {b : ℕ} {p : Center} {q : ℝ × ℝ} {x : State}

private def inverseBase (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + log (Aminus (stepSize q.1) q.2), tMinus (stepSize q.1) q.2)

private def logAngle (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - log (ℓ q.2), φ q.2)

private def angleShift (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 - arcsin (stepSize q.1))

private theorem stepSize_logAngle (ht : q.2 ∈ Ioo 0 1) :
    stepSize (logAngle q).1 = stepSize q.1 * ℓ q.2 := by
  simp only [logAngle, stepSize]
  rw [neg_sub, sub_eq_neg_add, exp_add, exp_log (ℓ_pos ht)]

private theorem logAngle_inverseBase (hh : stepSize q.1 < 1 / 10)
    (ht : q.2 ∈ Ioo 0 1) (hlt : stepSize q.1 < q.2) :
    logAngle ∘ inverseBase =ᶠ[𝓝 q] angleShift ∘ logAngle := by
  have hs : ContinuousAt (fun v : ℝ × ℝ => stepSize v.1) q := by
    unfold stepSize
    fun_prop
  filter_upwards [hs.eventually_mem (Iio_mem_nhds hh),
    continuousAt_snd.eventually_mem (Ioo_mem_nhds ht.1 ht.2),
    hs.eventually_lt continuousAt_snd hlt] with v hv htv hlv
  have hp := (stepSize_pos v.1).le
  refine Prod.ext (inverse_log_invariant v.1 ⟨hp, le_of_lt hv⟩ htv hlv) ?_
  rw [comp_apply, comp_apply, angleShift, stepSize_logAngle htv]
  exact (tMinus_bounds hp htv hlv).2.1

private theorem det_pair (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem logAngle_jacobian (ht : q.2 ∈ Ioo 0 1) :
    DifferentiableAt ℝ logAngle q ∧ (fderiv ℝ logAngle q).det = 2 / lam q.2 := by
  have hφ := hasDerivAt_φ ht.2
  have hl := hφ.sin.log (by rw [sin_φ]; exact (ℓ_pos ht).ne')
  simp only [sin_φ] at hl
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hd := (h₁.fun_sub (hl.comp_hasFDerivAt q h₂)).prodMk (hφ.comp_hasFDerivAt q h₂)
  change HasFDerivAt logAngle _ q at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, det_pair]
  simp

private theorem angleShift_jacobian (hh : stepSize q.1 < 1) :
    DifferentiableAt ℝ angleShift q ∧ (fderiv ℝ angleShift q).det = 1 := by
  have ha : DifferentiableAt ℝ arcsin (stepSize q.1) :=
    differentiableAt_arcsin.mpr ⟨(neg_one_lt_zero.trans (stepSize_pos q.1)).ne', hh.ne⟩
  have hs : DifferentiableAt ℝ stepSize q.1 := differentiableAt_id.neg.exp
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hd := h₁.prodMk (h₂.fun_sub ((ha.comp q.1 hs).hasDerivAt.comp_hasFDerivAt q h₁))
  change HasFDerivAt angleShift _ q at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, det_pair]
  simp

private theorem inverseBase_differentiable (hh : stepSize q.1 ∈ Icc 0 (1 / 10))
    (ht : q.2 ∈ Ioo 0 1) :
    DifferentiableAt ℝ inverseBase q ∧
    DifferentiableAt ℝ (fun v : ℝ × ℝ => Aminus (stepSize v.1) v.2) q := by
  have dσ := differentiableAt_fst (𝕜 := ℝ) (p := q)
  have dt := differentiableAt_snd (𝕜 := ℝ) (p := q)
  have dh : DifferentiableAt ℝ (fun v : ℝ × ℝ => stepSize v.1) q := dσ.neg.exp
  have dφ := (hasDerivAt_φ ht.2).differentiableAt.comp q dt
  have dl := dφ.sin
  have dc := dφ.cos
  simp only [comp_apply, sin_φ, cos_φ] at dl dc
  have hD : 0 < Dₕ (stepSize q.1) q.2 :=
    lt_of_lt_of_le (by norm_num) (Dₕ_bounds hh q.2).1
  have dD : DifferentiableAt ℝ (fun v : ℝ × ℝ => Dₕ (stepSize v.1) v.2) q :=
    (((dh.pow 2).mul (dl.pow 2)).const_sub 1).sqrt (sqrt_pos.mp hD).ne'
  have dA : DifferentiableAt ℝ (fun v : ℝ × ℝ => Aminus (stepSize v.1) v.2) q :=
    dD.sub (dc.mul dh)
  have du : DifferentiableAt ℝ (fun v : ℝ × ℝ => uₕ (stepSize v.1) v.2) q := by
    simp only [uₕ, div_eq_mul_inv]
    exact (dh.mul dl).mul ((dD.const_add 1).inv (add_pos zero_lt_one hD).ne')
  have hden : 0 < 1 + (2 * q.2 - 1) * uₕ (stepSize q.1) q.2 :=
    lt_of_lt_of_le (by norm_num) (tMinus_den_bound hh ht)
  have dtm : DifferentiableAt ℝ (fun v : ℝ × ℝ => tMinus (stepSize v.1) v.2) q := by
    have dnum := dt.sub ((dt.const_sub 1).mul du)
    have dden := (((dt.const_mul 2).sub_const 1).mul du).const_add 1
    simp only [tMinus, div_eq_mul_inv]
    exact dnum.mul (dden.inv hden.ne')
  exact ⟨(dσ.add (dA.log (Aminus_pos hh q.2).ne')).prodMk dtm, dA⟩

private theorem det_comp_pair (L K : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    (L.comp K).det = L.det * K.det :=
  LinearMap.det_comp L.toLinearMap K.toLinearMap

private theorem det_inverseBase (hh : stepSize q.1 < 1 / 10) (ht : q.2 ∈ Ioo 0 1)
    (hlt : stepSize q.1 < q.2) :
    (fderiv ℝ inverseBase q).det = lam (inverseBase q).2 / lam q.2 := by
  have hs := (stepSize_pos q.1).le
  have hd := (inverseBase_differentiable ⟨hs, hh.le⟩ ht).1
  have hm : (inverseBase q).2 ∈ Ioo 0 1 := (tMinus_bounds hs ht hlt).1
  obtain ⟨hc, hc'⟩ := logAngle_jacobian ht
  obtain ⟨hc₁, hc₁'⟩ := logAngle_jacobian hm
  have hshift : stepSize (logAngle q).1 < 1 := by
    rw [stepSize_logAngle ht]
    exact (mul_le_of_le_one_right hs (ℓ_le_one q.2)).trans_lt (hlt.trans ht.2)
  obtain ⟨ha, ha'⟩ := angleShift_jacobian hshift
  have he := congrArg ContinuousLinearMap.det
    ((logAngle_inverseBase hh ht hlt).fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp q hc₁ hd, fderiv_comp q ha hc, det_comp_pair, det_comp_pair,
    hc₁', hc', ha', one_mul] at he
  have h₁ := lam_pos (inverseBase q).2
  have h₂ := lam_pos q.2
  field_simp at he ⊢
  linarith only [he]

theorem differentiableAt_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ)
    (hx : x ∈ enlargedBox b p) : DifferentiableAt ℝ (inverseStep y) x := by
  obtain ⟨hh, ht, _⟩ := inverse_margins hb hp hx (right_mem_Icc.mpr (stepSize_pos x.1).le)
  obtain ⟨hf, hA⟩ := inverseBase_differentiable (q := (x.1, x.2.1)) hh ht
  have dσ := differentiableAt_fst (𝕜 := ℝ) (p := x)
  have ds := differentiableAt_snd (𝕜 := ℝ) (p := x)
  have dq := dσ.prodMk ds.fst
  have dg := hf.comp x dq
  have dh : DifferentiableAt ℝ (fun v : State => stepSize v.1) x := dσ.neg.exp
  have da := hA.comp x dq
  have di := da.inv (Aminus_pos hh x.2.1).ne'
  have dk := (ds.snd.fst.sub dh).mul di
  have dz := (ds.snd.snd.sub (dh.const_mul y)).mul di
  unfold inverseStep ℐ
  simp only [div_eq_mul_inv]
  exact dg.fst.prodMk (dg.snd.prodMk (dk.prodMk dz))

private theorem det_state (L : State →L[ℝ] State) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a : ℝ)
    (hbase : ∀ v, ((L v).1, (L v).2.1) = B (v.1, v.2.1))
    (hfiber : ∀ w : ℝ × ℝ, (L (0, 0, w)).2.2 = a • w) :
    L.det = B.det * a ^ 2 := by
  let e := (LinearEquiv.prodAssoc ℝ ℝ ℝ (ℝ × ℝ)).symm
  let F := e.toLinearMap ∘ₗ L.toLinearMap ∘ₗ e.symm.toLinearMap
  have hdet : LinearMap.det F = L.det := LinearMap.det_conj L.toLinearMap e
  have h₁₁ : LinearMap.fst ℝ _ _ ∘ₗ F ∘ₗ LinearMap.inl ℝ _ _ = B.toLinearMap :=
    LinearMap.ext fun u => hbase (u.1, u.2, 0, 0)
  have h₁₂ : LinearMap.fst ℝ _ _ ∘ₗ F ∘ₗ LinearMap.inr ℝ _ _ = 0 :=
    LinearMap.ext fun w => (hbase (0, 0, w)).trans (map_zero B)
  have h₂₂ : LinearMap.snd ℝ _ _ ∘ₗ F ∘ₗ LinearMap.inr ℝ _ _ = a • LinearMap.id :=
    LinearMap.ext hfiber
  let v := Module.Basis.finTwoProd ℝ
  rw [← hdet, ← LinearMap.det_toMatrix (v.prod v), LinearMap.toMatrix_prod_eq_fromBlocks,
    h₁₁, h₁₂, h₂₂, map_zero, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod]
  simp

private theorem det_inverseStep_factor (y : ℝ) (hd : DifferentiableAt ℝ (inverseStep y) x)
    (hf : DifferentiableAt ℝ inverseBase (x.1, x.2.1)) :
    (fderiv ℝ (inverseStep y) x).det = (fderiv ℝ inverseBase (x.1, x.2.1)).det *
      (Aminus (stepSize x.1) x.2.1)⁻¹ ^ 2 := by
  have h := hd.hasFDerivAt
  apply det_state
  · have dq := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst
    have dbase := hf.hasFDerivAt.comp x dq
    exact fun v => DFunLike.congr_fun ((h.fst.prodMk h.snd.fst).unique dbase) v
  · have di := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2.2).prodMk
      (hasFDerivAt_prodMk_right x.2.1 x.2.2)
    have dvert := h.snd.snd.comp x.2.2 di
    have daff : HasFDerivAt (fun w : ℝ × ℝ => (inverseStep y (x.1, x.2.1, w)).2.2)
        ((Aminus (stepSize x.1) x.2.1)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x.2.2 := by
      simp only [inverseStep, ℐ, div_eq_inv_mul]
      exact (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x.2.2)
        (stepSize x.1, y * stepSize x.1)).const_smul (Aminus (stepSize x.1) x.2.1)⁻¹
    exact fun w => DFunLike.congr_fun (dvert.unique daff) w

theorem det_fderiv_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ)
    (hx : x ∈ enlargedBox b p) :
    (fderiv ℝ (inverseStep y) x).det = J (stepSize x.1) x.2.1 := by
  obtain ⟨hh, ht, hlt⟩ := inverse_margins hb hp hx (right_mem_Icc.mpr (stepSize_pos x.1).le)
  have hs : stepSize x.1 < 1 / 10 :=
    (le_mul_of_one_le_right hh.1 (one_le_Y b)).trans_lt (step_margins hb hx.1).2.1
  have hf := (inverseBase_differentiable (q := (x.1, x.2.1)) hh ht).1
  rw [det_inverseStep_factor y (differentiableAt_inverseStep hb hp y hx) hf,
    det_inverseBase (q := (x.1, x.2.1)) hs ht hlt]
  simp only [inverseBase, J, div_eq_mul_inv, mul_inv, inv_pow, mul_assoc]

theorem abs_det_fderiv_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ)
    (hx : x ∈ enlargedBox b p) :
    |(fderiv ℝ (inverseStep y) x).det| = J (stepSize x.1) x.2.1 := by
  rw [det_fderiv_inverseStep hb hp y hx]
  exact abs_of_pos (J_pos ⟨(stepSize_pos x.1).le, (step_margins hb hx.1).1⟩ _)

theorem hasFDerivWithinAt_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ) :
    ∀ x ∈ enlargedBox b p, HasFDerivWithinAt (inverseStep y)
      (fderiv ℝ (inverseStep y) x) (enlargedBox b p) x :=
  fun _ hx => (differentiableAt_inverseStep hb hp y hx).hasFDerivAt.hasFDerivWithinAt

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
