import DelaunayDirect.EndRegions.ProfilePicard

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Set

variable {a b c d t : ℝ} {U V : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

def joinCurve (b : ℝ) (U V : ℝ → ℝ) (t : ℝ) := if t ≤ b then U t else V t

lemma joinCurve_left (ht : t ≤ b) : joinCurve b U V t = U t := ite_eq_left ht

lemma joinCurve_right (he : U b = V b) (ht : b ≤ t) : joinCurve b U V t = V t := by
  rcases ht.eq_or_lt with rfl | h
  · exact (joinCurve_left le_rfl).trans he
  exact ite_eq_right h.not_ge

private lemma deriv_on_closed_piece {W : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsClosed J) (hU : IsIntegralCurveOn U f J) (he : EqOn W U J) (t : ℝ) :
    HasDerivWithinAt W (f t (W t)) J t := by
  by_cases ht : t ∈ J
  · rw [he ht]
    exact (hU t ht).congr_of_mem (fun _ hx => he hx) ht
  exact HasFDerivWithinAt.of_notMem_closure (by rwa [hJ.closure_eq])

theorem integralCurveOn_join (hab : a ≤ b) (hbd : b ≤ d)
    (hU : IsIntegralCurveOn U f (Icc a b)) (hV : IsIntegralCurveOn V f (Icc b d))
    (he : U b = V b) : IsIntegralCurveOn (joinCurve b U V) f (Icc a d) := by
  have hL : EqOn (joinCurve b U V) U (Icc a b) := fun _ ht => joinCurve_left ht.2
  have hR : EqOn (joinCurve b U V) V (Icc b d) := fun _ ht => joinCurve_right he ht.1
  rw [← Icc_union_Icc_eq_Icc hab hbd]
  exact fun t _ => (deriv_on_closed_piece isClosed_Icc hU hL t).union
    (deriv_on_closed_piece isClosed_Icc hV hR t)

theorem regularODE_join (hb : r0_of a ≤ b) (hbd : b ≤ d)
    (hU : IsRegularODE a c (Icc (r0_of a) b) U)
    (hV : IsIntegralCurveOn V (odeRHS c) (Icc b d))
    (hv : ∀ r ∈ Icc b d, 0 < V r) (he : U b = V b) :
    IsRegularODE a c (Icc (r0_of a) d) (joinCurve b U V) := by
  have hj := integralCurveOn_join hb hbd (fun r hr => (hU.2 r hr).2) hV he
  refine ⟨(joinCurve_left hb).trans hU.1, fun r hr => ⟨?_, hj r hr⟩⟩
  rcases le_total r b with h | h
  · rw [joinCurve_left h]
    exact (hU.2 r ⟨hr.1, h⟩).1
  rw [joinCurve_right he h]
  exact hv r ⟨h, hr.2⟩

theorem profileZp_join {Y Z : ℝ → ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hY : IsIntegralCurveOn Y (fun r => profileZp c r (U r)) (Icc a b))
    (hZ : IsIntegralCurveOn Z (fun r => profileZp c r (V r)) (Icc b d))
    (hv : U b = V b) (hy : Y b = Z b) :
    IsIntegralCurveOn (joinCurve b Y Z) (fun r => profileZp c r (joinCurve b U V r))
      (Icc a d) := by
  refine integralCurveOn_join hab hbd ?_ ?_ hy
  · intro r hr
    dsimp only
    rw [joinCurve_left hr.2]
    exact hY r hr
  · intro r hr
    dsimp only
    rw [joinCurve_right hv hr.1]
    exact hZ r hr

theorem IsProfileMeshBox.exists_extension {m ρ l u B : ℝ} {F : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hF : ∀ c ∈ boxI, IsRegularODE a c (Icc (r0_of a) t) (F c))
    (hx : dist (F profileRef t) m ≤ ρ)
    (hd : ∀ c ∈ boxI, HasDerivWithinAt (fun y => F y t) (Z c) boxI c)
    (hz : ∀ c ∈ boxI, |Z c| ≤ 40) :
    ∃ G : ℝ → ℝ → ℝ, ∀ c ∈ boxI,
      EqOn (G c) (F c) (Icc (r0_of a) t) ∧
      IsRegularODE a c (Icc (r0_of a) (t + 1 / 1024)) (G c) ∧
      EqOn (G c) (ODE.picard (odeRHS c) t (F c t) (G c)) (profileCell t) ∧
      ∀ r ∈ profileCell t, |G c r - m| < ρ + 0.0009 ∧
        |G c r - F c t| ≤ B * (r - t) ∧ odeP c r (G c r) ∈ Ioo l u := by
  obtain ⟨V, hV⟩ := h.exists_step ha ht (x := fun y => F y t) hx hd hz
  refine ⟨fun c => joinCurve t (F c) (V c), fun c hc => ?_⟩
  obtain ⟨he, hode, _, hb, _⟩ := hV c hc
  have hj := regularODE_join ht.1 (by linarith : t ≤ t + 1 / 1024) (hF c hc) hode
    (fun r hr => (hb r hr).1) he.symm
  let W := joinCurve t (F c) (V c)
  have hw : IsIntegralCurveOn W (odeRHS c) (profileCell t) :=
    fun r hr => (hj.2 r ⟨ht.1.trans hr.1, hr.2⟩).2.mono (Icc_subset_Icc ht.1 le_rfl)
  have hem : W t = F c t := joinCurve_left le_rfl
  refine ⟨fun _ hr => joinCurve_left hr.2, hj, ?_, ?_⟩
  · intro r hr
    have hm := h.entry_margin (x := fun y => F y t) hx hd hz hc
    rw [← hem] at hm ⊢
    have htube := h.tube ha ht hc
    exact htube.eq_picard hw hr (((htube.solution_mem hw hm).mono_right
      ball_subset_closedBall).mono_left (Icc_subset_Icc le_rfl hr.2))
  · intro r hr
    simpa only [joinCurve_right he.symm hr.1] using (hb r hr).2

end DelaunayDirect.EndRegions
