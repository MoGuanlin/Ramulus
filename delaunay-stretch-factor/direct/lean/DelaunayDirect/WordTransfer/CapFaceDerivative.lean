import DelaunayDirect.WordTransfer.CapTrialDerivative

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set

namespace Cap

variable {H : ℝ → ℝ → ℝ → ℝ → ℝ} {ι : Type*} {γ φ₁ θ₁ φ₂ θ₂ : ℝ}

def Pieces.H2 (P : Pieces H ι) : Prop :=
  ∀ j, ∀ s ∈ domain, s ∈ P.Z j →
    let D := fderiv ℝ (eval (P.formula j)) s
    |D (0, 1, 0, 0)| ≤ D (0, 0, 1, 0)

theorem Omega.segment (hl : Omega γ φ₁ θ₁) (hr : Omega γ φ₂ θ₂)
    (hg : |φ₂ - φ₁| ≤ θ₂ - θ₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Omega γ (φ₁ + t * (φ₂ - φ₁)) (θ₁ + t * (θ₂ - θ₁)) := by
  have scale (u : ℝ) (hu : 0 ≤ u) : |u * (φ₂ - φ₁)| ≤ u * (θ₂ - θ₁) := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hg hu
  constructor
  · rw [← sub_sub]
    exact (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le hl.1 (scale t ht.1))
  · rw [lt_sub_comm, show γ + (φ₁ + t * (φ₂ - φ₁)) =
        γ + φ₂ - (1 - t) * (φ₂ - φ₁) by ring]
    apply (abs_sub _ _).trans_lt
    have h := add_lt_add_of_lt_of_le (lt_sub_comm.mp hr.2) (scale _ (sub_nonneg.mpr ht.2))
    linarith only [h]

private theorem face_direction {d e : ℝ} (hg : |d| ≤ e) (D : Args →L[ℝ] ℝ)
    (hd : |D (0, 1, 0, 0)| ≤ D (0, 0, 1, 0)) : 0 ≤ D (0, d, e, 0) := by
  have h : ((0, d, e, 0) : Args) =
      d • ((0, 1, 0, 0) : Args) + e • ((0, 0, 1, 0) : Args) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← neg_le_iff_add_nonneg']
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_mul hg hd (abs_nonneg _) ((abs_nonneg _).trans hg)

theorem Pieces.face_mono_of_H2 [Finite ι] (P : Pieces H ι) (h2 : P.H2)
    (hl : Omega γ φ₁ θ₁) (hr : Omega γ φ₂ θ₂) (hg : |φ₂ - φ₁| ≤ θ₂ - θ₁) (ψ : ℝ) :
    H γ φ₁ θ₁ ψ ≤ H γ φ₂ θ₂ ψ := by
  let s (t : ℝ) : Args := (γ, φ₁ + t * (φ₂ - φ₁), θ₁ + t * (θ₂ - θ₁), ψ)
  have hs : MapsTo s (Icc 0 1) domain := fun _ ht => hl.segment hr hg ht
  have hc : Continuous s := by unfold s; fun_prop
  have hd (t : ℝ) : HasDerivAt s (0, φ₂ - φ₁, θ₂ - θ₁, 0) t := by
    have line (a b : ℝ) : HasDerivAt (fun u => a + u * b) b t := by
      simpa using ((hasDerivAt_id' t).mul_const b).const_add a
    exact (hasDerivAt_const t γ).prodMk ((line _ _).prodMk
      ((line _ _).prodMk (hasDerivAt_const t ψ)))
  have hm : MonotoneOn (eval H ∘ s) (Icc 0 1) := by
    refine monotoneOn_of_closed_cover (P.continuous.comp hc.continuousOn hs)
      (fun j => s ⁻¹' P.Z j) (fun j => eval (P.formula j) ∘ s)
      (fun j => (P.closed j).preimage hc) (fun _ ht => P.cover _ (hs ht)) ?_
    intro j t ht hj
    have hD := ((P.smooth j _ (hs ht) hj).differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨P.agree j _ (hs ht) hj, _, hD.comp_hasDerivAt t (hd t),
      face_direction hg _ (h2 j _ (hs ht) hj)⟩
  simpa [s, eval] using hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one

end Cap

theorem cap_U0_of_source {H : ℝ → ℝ → ℝ → ℝ → ℝ} {ι : Type*} [Finite ι]
    (P : Cap.Pieces H ι)
    (h1 : ∀ γ φ θ ψ₁ ψ₂, Cap.Omega γ φ θ →
      |H γ φ θ ψ₂ - H γ φ θ ψ₁| ≤ |ψ₂ - ψ₁|)
    (h2 : P.H2)
    (h3 : ∀ γ φ θ, Cap.Omega γ φ θ → P_pi2 - U0_cap * cos γ ≤ H γ φ θ γ ∧
      H γ φ θ (-γ) ≤ U0_cap * cos γ - P_pi2)
    (h4 : P.H4) (W : PhysWord) : W.PassesAt U0_cap := by
  apply cap_U0_of_H4 _ P h4 W
  exact ⟨fun _ _ _ _ _ hl hr => h1 _ _ _ _ _ ⟨hl, hr⟩,
    fun _ _ _ _ _ ψ hl hl' hr hr' hg => P.face_mono_of_H2 h2 ⟨hl, hl'⟩ ⟨hr, hr'⟩ hg ψ,
    fun _ _ _ hl hr => (h3 _ _ _ ⟨hl, hr⟩).1, fun _ _ _ hl hr => (h3 _ _ _ ⟨hl, hr⟩).2⟩

end DelaunayDirect.WordTransfer
