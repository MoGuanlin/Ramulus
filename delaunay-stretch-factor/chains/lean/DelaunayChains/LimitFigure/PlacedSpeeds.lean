import DelaunayChains.LimitFigure.Placements
import DelaunayChains.LimitFigure.FanSpokes

namespace DelaunayChains.LimitFigure

open Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

theorem hasDerivWithinAt_J (l : ℕ) {z : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {x : ℝ}
    (hz : HasDerivWithinAt z v s x) :
    HasDerivWithinAt (fun u => J l (z u)) (J l v) s x := by
  induction l with
  | zero => exact hz
  | succ l ih => simpa only [J_succ] using hasDerivWithinAt_conj ih

theorem continuous_J (l : ℕ) : Continuous (J l) := Complex.continuous_conj.iterate l

theorem hasDerivWithinAt_toPt {z : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {x : ℝ}
    (hz : HasDerivWithinAt z v s x) :
    HasDerivWithinAt (fun u => toPt (z u)) (toPt v) s x :=
  toPt.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x hz

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) (l : ℕ) {s : Set ℝ} {x : ℝ}

theorem hasDerivWithinAt_place {z : ℝ → ℂ} {v : ℂ} (hz : HasDerivWithinAt z v s x) :
    HasDerivWithinAt (fun u => p.place l (z u)) (↑(p.scale l) * J l v) s x := by
  simp only [p.place_eq]
  exact ((hasDerivWithinAt_J l (hz.sub_const p.τ)).const_mul ↑(p.scale l)).const_add p.T

theorem hasDerivWithinAt_placeLabel {F : ℝ → ℝ} {d : ℝ} (hF : HasDerivWithinAt F d s x) :
    HasDerivWithinAt (fun u => p.placeLabel l (F u)) (p.scale l * d) s x := by
  simp only [p.placeLabel_eq]
  exact ((hF.sub_const p.Linf).const_mul (p.scale l)).const_add p.L

theorem norm_placed_velocity (v : ℂ) :
    ‖↑(p.scale l) * J l v‖ = p.scale l * ‖v‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (p.scale_pos l).le, norm_J]

end RunTemplates

structure IsArclengthLabel (a b : ℝ) (z : ℝ → ℂ) (F : ℝ → ℝ)
    (v : ℝ → ℂ) (d : ℝ → ℝ) : Prop where
  velocity : ∀ x ∈ Icc a b, HasDerivWithinAt z (v x) (Icc a b) x
  label_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt F (d x) (Icc a b) x
  norm_eq : ∀ x ∈ Icc a b, ‖v x‖ = d x
  pos : ∀ x ∈ Icc a b, 0 < d x
  continuous_velocity : ContinuousOn v (Icc a b)

namespace IsArclengthLabel

variable {a b x y : ℝ} {z v : ℝ → ℂ} {F d : ℝ → ℝ} (h : IsArclengthLabel a b z F v d)

include h

theorem speed_pos (hx : x ∈ Icc a b) : 0 < ‖v x‖ :=
  (h.pos x hx).trans_eq (h.norm_eq x hx).symm

theorem label_speed (hx : x ∈ Icc a b) : HasDerivWithinAt F ‖v x‖ (Icc a b) x :=
  (h.label_deriv x hx).congr_deriv (h.norm_eq x hx).symm

theorem continuous_site : ContinuousOn (fun t => (z t, F t)) (Icc a b) :=
  (HasDerivWithinAt.continuousOn h.velocity).prodMk (HasDerivWithinAt.continuousOn h.label_deriv)

theorem strictMonoOn : StrictMonoOn F (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := d) (convex_Icc a b)
    (HasDerivWithinAt.continuousOn h.label_deriv)
    (fun t ht => (h.label_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht => h.pos t (interior_subset ht))

theorem conjugate :
    IsArclengthLabel a b (fun t => conj (z t)) F (fun t => conj (v t)) d :=
  ⟨fun t ht => hasDerivWithinAt_conj (h.velocity t ht), h.label_deriv,
    fun t ht => (Complex.norm_conj _).trans (h.norm_eq t ht), h.pos,
    Complex.continuous_conj.comp_continuousOn h.continuous_velocity⟩

theorem place {fig : LimitFigureBounds} (p : RunTemplates fig) (l : ℕ) :
    IsArclengthLabel a b (fun t => p.place l (z t)) (fun t => p.placeLabel l (F t))
      (fun t => ↑(p.scale l) * J l (v t)) (fun t => p.scale l * d t) := by
  refine ⟨fun t ht => p.hasDerivWithinAt_place l (h.velocity t ht),
    fun t ht => p.hasDerivWithinAt_placeLabel l (h.label_deriv t ht), ?_,
    fun t ht => mul_pos (p.scale_pos l) (h.pos t ht),
    continuousOn_const.mul ((continuous_J l).comp_continuousOn h.continuous_velocity)⟩
  intro t ht
  rw [p.norm_placed_velocity, h.norm_eq t ht]

theorem reflected (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t => pointStar (z t)) (pointStar (v x)) (Icc a b) x ∧
    HasDerivWithinAt (fun t => -F t) (-(d x)) (Icc a b) x ∧
    ‖pointStar (v x)‖ = |-(d x)| ∧ 0 < ‖pointStar (v x)‖ := by
  obtain ⟨hz, hF, he⟩ := reflected_speed (h.velocity x hx) (h.label_deriv x hx) (h.norm_eq x hx)
  refine ⟨hz, hF, he, ?_⟩
  rw [pointStar, norm_neg, Complex.norm_conj]
  exact h.speed_pos hx

omit h in
private theorem integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f w : ℝ → E} (hc : ContinuousOn w (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (w t) (Icc a b) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    f y - f x = ∫ t in x..y, w t := by
  have hi : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    ((HasDerivWithinAt.continuousOn hd).mono hi) ?_
    ((hc.mono hi).intervalIntegrable_of_Icc hxy)).symm
  intro t ht
  exact ((hd t (hi (mem_Icc_of_Ioo ht))).mono hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem label_sub_eq_integral (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    F y - F x = ∫ t in x..y, ‖v t‖ :=
  integrate h.continuous_velocity.norm (fun _ ht => h.label_speed ht) hx hy hxy

theorem reflected_arclength (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    |-F y - -F x| = ∫ t in x..y, ‖pointStar (v t)‖ := by
  have hF := h.strictMonoOn.monotoneOn hx hy hxy
  rw [neg_sub_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hF),
    h.label_sub_eq_integral hx hy hxy]
  simp only [pointStar, norm_neg, Complex.norm_conj]

theorem dist_le_label_sub (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    dist (z y) (z x) ≤ F y - F x := by
  rw [dist_eq_norm, integrate h.continuous_velocity h.velocity hx hy hxy,
    h.label_sub_eq_integral hx hy hxy]
  exact intervalIntegral.norm_integral_le_integral_norm hxy

end IsArclengthLabel

theorem continuous_unitDir : Continuous unitDir :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_unitDir x).continuousAt

theorem UnitFan.arc_speed (A : UnitFan) (hc : ContinuousOn A.tangent (Icc A.lo A.hi)) :
    IsArclengthLabel A.lo A.hi A.arc A.label A.tangent (fun _ => 1) :=
  ⟨fun t _ => (A.velocity t).hasDerivWithinAt, fun t _ => (A.label_deriv t).hasDerivWithinAt,
    fun t _ => A.speed t, fun _ _ => one_pos, hc⟩

theorem central_speed (fig : LimitFigureBounds) :
    IsArclengthLabel (-(2 * fig.H)) (2 * fig.H) Zf id (fun t => unitDir (-t)) (fun _ => 1) :=
  (centralFan fig).arc_speed (continuous_unitDir.comp continuous_neg).continuousOn

namespace IsPlanarRun

variable {C a g : ℝ} {R : PlanarRun} (S : IsPlanarRun C a g R)

include S

theorem short_speed : IsArclengthLabel a g R.A R.FA R.velA R.v := by
  refine ⟨S.short, fun _ hx => S.short_label hx, fun _ hx => (S.speeds hx).2.1,
    fun _ hx => (S.speeds hx).1, ?_⟩
  have ha : ContinuousOn R.alpha (Icc a g) := continuousOn_id.add S.scalar.continuous.arcsin
  have hv : ContinuousOn R.v (Icc a g) := S.scalar.continuous_speed
  exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv)).mul
    (continuous_unitDir.comp_continuousOn ha)

theorem long_speed : IsArclengthLabel a g R.Y R.FY R.velY R.vPlus := by
  refine ⟨fun _ hx => S.long hx, fun _ hx => S.long_label hx, fun _ hx => (S.speeds hx).2.2.2,
    fun _ hx => (S.speeds hx).2.2.1, ?_⟩
  have hb : ContinuousOn R.beta (Icc a g) := continuousOn_id.sub S.scalar.continuous.arcsin
  have ch : ContinuousOn R.h (Icc a g) := fun _ hx => (S.height hx).continuousWithinAt
  have cr : ContinuousOn R.radius (Icc a g) :=
    ch.div S.scalar.continuous fun _ hx => (S.control_mem hx).1.ne'
  have hv : ContinuousOn R.vPlus (Icc a g) :=
    (S.scalar.continuous_speed.add (continuousOn_const.mul cr)).congr fun t _ => R.vPlus_eq t
  exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv)).mul
    (continuous_unitDir.comp_continuousOn hb)

end IsPlanarRun

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem switch_speed :
    IsArclengthLabel (p.g - p.q) (p.u - p.w) unitDir p.switchLabel
      (fun θ => I * unitDir θ) (fun _ => 1) :=
  p.switchFan.arc_speed (continuous_const.mul continuous_unitDir).continuousOn

theorem placedSwitch_speed (l : ℕ) :
    IsArclengthLabel (p.g - p.q) (p.u - p.w) (fun θ => p.place l (unitDir θ))
      (fun θ => p.placeLabel l (p.switchLabel θ))
      (fun θ => ↑(p.scale l) * J l (I * unitDir θ)) (fun _ => p.scale l) := by
  simpa only [mul_one] using p.switch_speed.place p l

theorem placedAU_speed (l : ℕ) :
    IsArclengthLabel p.j p.g (fun x => p.place l (p.AU x)) (fun x => p.placeLabel l (p.U.FA x))
      (fun x => ↑(p.scale l) * J l (conj (p.U.velA x))) (fun x => p.scale l * p.U.v x) :=
  p.isRun_U.short_speed.conjugate.place p l

theorem placedYU_speed (l : ℕ) :
    IsArclengthLabel p.j p.g (fun x => p.place l (p.YU x)) (fun x => p.placeLabel l (p.U.FY x))
      (fun x => ↑(p.scale l) * J l (conj (p.U.velY x))) (fun x => p.scale l * p.U.vPlus x) :=
  p.isRun_U.long_speed.conjugate.place p l

end RunTemplates

end

end DelaunayChains.LimitFigure
