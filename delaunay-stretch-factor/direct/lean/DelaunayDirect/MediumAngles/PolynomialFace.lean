import DelaunayDirect.MediumAngles.Parametrization

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {p : PhysState} {α h t : ℝ}

def facePoint (α h t : ℝ) : PhysState := ⟨α - sin t, t, sin t, h⟩

@[simp] theorem alpha_facePoint (α h t : ℝ) : (facePoint α h t).alpha = α :=
  sub_add_cancel _ _

@[simp] theorem supplement_facePoint (α h t : ℝ) :
    supplement (facePoint α h t) = facePoint α (-h) (π - t) := by
  simp [supplement, facePoint, sin_pi_sub]

def faceTimes (α h : ℝ) : Set ℝ := {t | ClosedAngles (α - sin t) t h}

theorem faceTimes_ordConnected (α h : ℝ) : OrdConnected (faceTimes α h) := by
  apply ordConnected_of_Ioo
  intro x hx y hy _ t ht
  obtain ⟨hφ, ht', hl, hu⟩ := positivePath_strict (α := α) hx hy ht
  exact ⟨Ioo_subset_Icc_self hφ, Ioo_subset_Icc_self ht', hl.le, hu.le⟩

theorem height_trialU (hs : sin p.t ≠ 0) :
    cos p.t * cos p.φ + sin p.t * trialU p = p.h := by
  rw [trialU, mul_div_cancel₀ _ hs, mul_comm (cos p.t), add_sub_cancel]

theorem abs_trialU_le (hp : ClosedAngles p.φ p.t p.h) (hs : 0 < sin p.t) :
    |trialU p| ≤ sin p.φ := by
  obtain ⟨_, _, hl, hu⟩ := hp
  rw [cos_add] at hl
  rw [cos_sub] at hu
  rw [trialU, abs_le, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> linarith

theorem trialU_face_hasDerivAt (α h : ℝ) (hs : sin t ≠ 0) :
    HasDerivAt (fun w => trialU (facePoint α h w))
      (faceJ t (α - sin t) (trialU (facePoint α h t)) / sin t) t := by
  have hφ := (hasDerivAt_sin t).const_sub α
  have hn := (hφ.cos.fun_mul (hasDerivAt_cos t)).const_sub h
  refine (hn.fun_div (hasDerivAt_sin t) hs).congr_deriv ?_
  dsimp [trialU, facePoint, faceJ]
  field_simp
  ring

theorem sin_mul_trialU_deriv (α h : ℝ) (hs : sin t ≠ 0) :
    sin t * deriv (fun w => trialU (facePoint α h w)) t =
      faceJ t (α - sin t) (trialU (facePoint α h t)) := by
  rw [(trialU_face_hasDerivAt α h hs).deriv, mul_div_cancel₀ _ hs]

theorem D_hasDerivAt {f g : ℝ → ℝ} {df dg : ℝ} (hf : HasDerivAt f df t)
    (hg : HasDerivAt g dg t) :
    HasDerivAt (fun w => D (f w) (g w)) (Dφ (f t) (g t) * df + Du (f t) (g t) * dg) t := by
  have hq := (hf.div_const P_pi2).sub_const 1
  have hr := ((hq.fun_pow 2).const_mul 2).sub_const 1
  have ha := ((hq.const_mul 1.57622784).const_sub (-0.34577168)).fun_add (hr.const_mul 0.56819470)
  have hb := ((hq.const_mul 0.15554036).const_add 0.24447666).fun_add (hr.const_mul 0.17220560)
  have hz := ((hg.fun_pow 3).const_mul 4).fun_sub (hg.const_mul 3)
  refine ((ha.fun_mul hg).fun_add (hb.fun_mul hz)).congr_deriv ?_
  unfold Dφ Du
  ring

theorem D_hasDerivAt_φ (φ u : ℝ) : HasDerivAt (fun w => D w u) (Dφ φ u) φ := by
  simpa using D_hasDerivAt (hasDerivAt_id' φ) (hasDerivAt_const φ u)

theorem D_hasDerivAt_u (φ u : ℝ) : HasDerivAt (D φ) (Du φ u) u := by
  simpa using D_hasDerivAt (hasDerivAt_const u φ) (hasDerivAt_id' u)

theorem priceK_face_hasDerivAt_of_path (C α h : ℝ) (hs : sin t ≠ 0)
    {V : ℝ → ℝ → ℝ} {vφ vu : ℝ}
    (hv : HasDerivAt (fun w => V (α - sin w) (trialU (facePoint α h w)))
      (vφ * -cos t + vu * (faceJ t (α - sin t) (trialU (facePoint α h t)) / sin t)) t) :
    let φ := α - sin t
    let u := trialU (facePoint α h t)
    HasDerivAt (fun w => priceK C (fun q => V q.φ (trialU q)) (facePoint α h w))
      (faceE C t φ u (V φ u) vφ vu) t := by
  have hφ := (hasDerivAt_sin t).const_sub α
  have h₁ := ((hasDerivAt_id' t).const_sub P_pi2).fun_sub
    (((hasDerivAt_cos t).const_mul C).fun_mul hφ.sin)
  refine (h₁.fun_add ((hasDerivAt_sin t).fun_mul hv)).congr_deriv ?_
  unfold faceE
  field_simp
  ring

theorem priceK_face_hasDerivAt (C α h : ℝ) (hs : sin t ≠ 0) {V Vφ Vu : ℝ → ℝ → ℝ}
    (hd : ∀ {f g : ℝ → ℝ} {df dg : ℝ}, HasDerivAt f df t → HasDerivAt g dg t →
      HasDerivAt (fun w => V (f w) (g w)) (Vφ (f t) (g t) * df + Vu (f t) (g t) * dg) t) :
    let φ := α - sin t
    let u := trialU (facePoint α h t)
    HasDerivAt (fun w => priceK C (fun q => V q.φ (trialU q)) (facePoint α h w))
      (faceE C t φ u (V φ u) (Vφ φ u) (Vu φ u)) t :=
  priceK_face_hasDerivAt_of_path C α h hs (V := V)
    (hd ((hasDerivAt_sin t).const_sub α) (trialU_face_hasDerivAt α h hs))

def polynomialK (C : ℝ) : PhysState → ℝ := priceK C (fun p => D p.φ (trialU p))

theorem polynomialK_supplement (C : ℝ) : SupplementOdd (polynomialK C) := by
  apply priceK_supplement
  intro q
  simp [trialU_supplement, D_neg, show (supplement q).φ = q.φ from rfl]

def polynomialE (C t φ u : ℝ) : ℝ := faceE C t φ u (D φ u) (Dφ φ u) (Du φ u)

theorem polynomialK_face_hasDerivAt (C α h : ℝ) (hs : sin t ≠ 0) :
    HasDerivAt (fun w => polynomialK C (facePoint α h w))
      (polynomialE C t (α - sin t) (trialU (facePoint α h t))) t :=
  priceK_face_hasDerivAt C α h hs (V := D) (Vφ := Dφ) (Vu := Du) D_hasDerivAt

theorem polynomialE_supplement (C t φ u : ℝ) :
    polynomialE C (π - t) φ (-u) = polynomialE C t φ u := by
  have hφ : Dφ φ (-u) = -Dφ φ u := by simp [Dφ]
  have hu : Du φ (-u) = Du φ u := by simp [Du]
  simp only [polynomialE, faceE, faceJ, D_neg, hφ, hu, sin_pi_sub, cos_pi_sub]
  ring

variable {M : MatchingRootBounds} {P : ProfileBounds M}

theorem CentralSigns.polynomialE_pos (S : CentralSigns P) (ht : t ∈ Icc (b M) (π - b M))
    {φ u : ℝ} (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) : 0 < polynomialE M.C_circ t φ u := by
  rcases le_total t P_pi2 with h | h
  · exact S.polynomial t ⟨ht.1, h⟩ φ hφ u hu
  rw [← polynomialE_supplement]
  exact S.polynomial _ ⟨le_sub_comm.mp ht.2, by unfold P_pi2 at h ⊢; linarith⟩
    φ hφ (-u) (by rwa [abs_neg])

theorem CentralSigns.polynomialK_strictMono (S : CentralSigns P) (α h : ℝ) :
    StrictMonoOn (fun t => polynomialK M.C_circ (facePoint α h t))
      (Icc (b M) (π - b M) ∩ faceTimes α h) := by
  refine strictMonoOn_of_deriv_pos ((convex_Icc ..).inter (faceTimes_ordConnected α h).convex)
    (fun _ ht => (polynomialK_face_hasDerivAt _ _ _ (central_sin_pos ht.1).ne').continuousAt.continuousWithinAt) ?_
  intro t ht
  obtain ⟨hc, hp⟩ := interior_subset ht
  have hs := central_sin_pos hc
  rw [(polynomialK_face_hasDerivAt _ _ _ hs.ne').deriv]
  exact S.polynomialE_pos hc hp.1 (abs_trialU_le (p := facePoint α h t) hp hs)

end

end DelaunayDirect.MediumAngles
