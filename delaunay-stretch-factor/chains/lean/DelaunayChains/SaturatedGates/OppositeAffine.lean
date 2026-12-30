import DelaunayChains.SaturatedGates.ArcCurvature
import DelaunayChains.SaturatedGates.OppositeCosts
import DelaunayChains.SaturatedGates.OppositeFrames

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side

abbrev OppositeVelocity := (ℝ × ℝ) × (ℝ × ℝ)

def affineMultipliers (v : OppositeVelocity) (t : ℝ) : ℂ × ℂ :=
  (affineMultiplier v.1.1 v.1.2 t, affineMultiplier v.2.1 v.2.2 t)

@[simp] theorem affineMultipliers_zero (v : OppositeVelocity) :
    affineMultipliers v 0 = (1, 1) := by
  simp [affineMultipliers]

theorem tendsto_affineMultipliers (v : OppositeVelocity) :
    Tendsto (affineMultipliers v) (𝓝 0) (𝓝 (1, 1)) :=
  (tendsto_affineMultiplier _ _).prodMk_nhds (tendsto_affineMultiplier _ _)

section Displacement

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

@[simps] def oppositeDisplacementVelocity : OppositeVelocity →ₗ[ℝ] ℂ where
  toFun v := (v.1.1 - Complex.I * v.1.2) * oppositeLeftVector C j +
    (v.2.1 - Complex.I * v.2.2) * oppositeRightVector C j
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
    ring
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul]
    ring

variable (v : OppositeVelocity)

theorem oppositeDisplacement_affine (t : ℝ) :
    oppositeDisplacement C j (affineMultipliers v t) =
      C.L + (t : ℂ) * oppositeDisplacementVelocity C j v := by
  rw [← oppositeDisplacement_initial C j]
  simp only [oppositeDisplacement, affineMultipliers, affineMultiplier,
    oppositeDisplacementVelocity_apply]
  ring

theorem hasDerivAt_oppositeDisplacement_affine (t : ℝ) :
    HasDerivAt (oppositeDisplacement C j ∘ affineMultipliers v)
      (oppositeDisplacementVelocity C j v) t := by
  simp only [Function.comp_def, oppositeDisplacement_affine]
  simpa only [Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const (oppositeDisplacementVelocity C j v)).const_add
      (C.L : ℂ)

theorem hasDerivAt_oppositeDisplacement_im (t : ℝ) :
    HasDerivAt (fun s => (oppositeDisplacement C j (affineMultipliers v s)).im)
      (oppositeDisplacementVelocity C j v).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_oppositeDisplacement_affine C j v t)

theorem oppositeDisplacementVelocity_im :
    (oppositeDisplacementVelocity C j v).im =
      v.1.1 * (oppositeLeftVector C j).im - v.1.2 * (oppositeLeftVector C j).re +
      (v.2.1 * (oppositeRightVector C j).im - v.2.2 * (oppositeRightVector C j).re) := by
  simp [Complex.mul_im]
  ring

end Displacement

private theorem eventually_differentiableAt_affineScale (a k : ℝ) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun u => ‖affineMultiplier a k u‖) t := by
  have hn : affineMultiplier a k 0 ≠ 0 := by simp
  filter_upwards [(hasDerivAt_affineMultiplier a k 0).continuousAt.eventually_ne hn] with t ht
  exact (hasDerivAt_affineMultiplier a k t).differentiableAt.norm ℝ ht

private theorem affineCost_derivatives (v : OppositeVelocity) (p q : ℝ)
    (A : ArcTriangle) (a k : ℝ) {L : ℝ → ℝ}
    (he : L =ᶠ[𝓝 0] A.affineArc a k) :
    let s₁ := fun t => ‖affineMultiplier v.1.1 v.1.2 t‖
    let s₂ := fun t => ‖affineMultiplier v.2.1 v.2.2 t‖
    let F := fun t => s₁ t * p + L t + s₂ t * q
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ F t) ∧
      HasDerivAt F (v.1.1 * p + A.affineArcVelocity a k + v.2.1 * q) 0 ∧
      HasDerivAt (deriv F)
        (v.1.2 ^ 2 * p + deriv (deriv (A.affineArc a k)) 0 + v.2.2 ^ 2 * q) 0 := by
  intro s₁ s₂ F
  obtain ⟨hL, hL₁, hL₂⟩ := A.affineArc_derivatives_of_eventuallyEq a k he
  obtain ⟨hp, hp₂⟩ := affineMultiplier_norm_derivatives v.1.1 v.1.2
  obtain ⟨hq, hq₂⟩ := affineMultiplier_norm_derivatives v.2.1 v.2.2
  have hF : ∀ᶠ t in 𝓝 0, HasDerivAt F
      (deriv s₁ t * p + deriv L t + deriv s₂ t * q) t := by
    filter_upwards [eventually_differentiableAt_affineScale v.1.1 v.1.2, hL,
      eventually_differentiableAt_affineScale v.2.1 v.2.2] with t h₁ h h₂
    exact ((h₁.hasDerivAt.mul_const p).fun_add h.hasDerivAt).fun_add (h₂.hasDerivAt.mul_const q)
  refine ⟨hF.mono fun _ ht => ht.differentiableAt,
    ((hp.mul_const p).fun_add hL₁).fun_add (hq.mul_const q), ?_⟩
  exact (((hp₂.mul_const p).fun_add hL₂).fun_add (hq₂.mul_const q)).congr_of_eventuallyEq
    (hF.mono fun _ ht => ht.deriv)

variable {n : ℕ} {C : DiskChain n} {j : Fin n}
  (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)

@[simps] def oppositeCostVelocity (s : Side) : OppositeVelocity →ₗ[ℝ] ℝ where
  toFun v := v.1.1 * outerPrefix C j s +
    (match s with
     | upper => hr.rightTriangle.affineArcVelocity v.2.1 v.2.2
     | lower => hl.leftTriangle.affineArcVelocity v.1.1 v.1.2) +
    v.2.1 * outerSuffix C j s
  map_add' v w := by
    cases s <;> simp only [Prod.fst_add, Prod.snd_add, ArcTriangle.affineArcVelocity] <;> ring
  map_smul' c v := by
    cases s <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
      ArcTriangle.affineArcVelocity] <;> ring

theorem oppositeCost_derivatives (s : Side) (v : OppositeVelocity) :
    let F := oppositeCost C j s ∘ affineMultipliers v
    let L := match s with
      | upper => hr.rightTriangle.affineArc v.2.1 v.2.2
      | lower => hl.leftTriangle.affineArc v.1.1 v.1.2
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ F t) ∧
      HasDerivAt F (oppositeCostVelocity hl hr s v) 0 ∧
      HasDerivAt (deriv F) (v.1.2 ^ 2 * outerPrefix C j s + deriv (deriv L) 0 +
        v.2.2 ^ 2 * outerSuffix C j s) 0 := by
  have hm := tendsto_affineMultipliers v
  cases s with
  | upper =>
    exact affineCost_derivatives v (outerPrefix C j upper) (outerSuffix C j upper)
      hr.rightTriangle v.2.1 v.2.2 (hr.eventually_oppositeRightArc.comp_tendsto hm)
  | lower =>
    exact affineCost_derivatives v (outerPrefix C j lower) (outerSuffix C j lower)
      hl.leftTriangle v.1.1 v.1.2 (hl.eventually_oppositeLeftArc.comp_tendsto hm)

theorem oppositeCost_deriv_sub (v : OppositeVelocity) :
    deriv (oppositeCost C j upper ∘ affineMultipliers v) 0 -
      deriv (oppositeCost C j lower ∘ affineMultipliers v) 0 =
    v.1.1 * (outerPrefix C j upper - outerPrefix C j lower) +
      (hr.rightTriangle.affineArcVelocity v.2.1 v.2.2 -
        hl.leftTriangle.affineArcVelocity v.1.1 v.1.2) +
      v.2.1 * (outerSuffix C j upper - outerSuffix C j lower) := by
  rw [(oppositeCost_derivatives hl hr upper v).2.1.deriv,
    (oppositeCost_derivatives hl hr lower v).2.1.deriv]
  simp only [oppositeCostVelocity_apply]
  ring

def oppositeAffineConstraints : OppositeVelocity →ₗ[ℝ] ℝ × ℝ :=
  (oppositeCostVelocity hl hr upper - oppositeCostVelocity hl hr lower).prod
    (Complex.imLm.comp (oppositeDisplacementVelocity C j))

theorem oppositeAffineConstraints_apply (v : OppositeVelocity) :
    oppositeAffineConstraints hl hr v =
      (deriv (oppositeCost C j upper ∘ affineMultipliers v) 0 -
        deriv (oppositeCost C j lower ∘ affineMultipliers v) 0,
       deriv (fun t => (oppositeDisplacement C j (affineMultipliers v t)).im) 0) := by
  rw [(oppositeCost_derivatives hl hr upper v).2.1.deriv,
    (oppositeCost_derivatives hl hr lower v).2.1.deriv,
    (hasDerivAt_oppositeDisplacement_im C j v 0).deriv]
  rfl

theorem mem_ker_oppositeAffineConstraints (v : OppositeVelocity) :
    v ∈ (oppositeAffineConstraints hl hr).ker ↔
      deriv (oppositeCost C j upper ∘ affineMultipliers v) 0 =
        deriv (oppositeCost C j lower ∘ affineMultipliers v) 0 ∧
      (oppositeDisplacementVelocity C j v).im = 0 := by
  rw [LinearMap.mem_ker, oppositeAffineConstraints_apply, Prod.mk_eq_zero,
    sub_eq_zero, (hasDerivAt_oppositeDisplacement_im C j v 0).deriv]

end DelaunayChains.SaturatedGates
