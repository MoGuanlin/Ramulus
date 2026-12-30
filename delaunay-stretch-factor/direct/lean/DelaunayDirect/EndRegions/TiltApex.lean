import DelaunayDirect.EndRegions.TiltBounds
import DelaunayDirect.EndRegions.TiltContinuity

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {s : PhysState}

theorem Kminus_apex_bound (hs : IsClosedState s) (ht : s.t ≤ T M) :
    |Kminus P s - (P_pi2 - M.C_circ * sin s.φ)| ≤ 16 * s.t := by
  rcases hs.ht.1.eq_or_lt with hz | hp
  · rw [Kminus_zero P hz.symm, sub_self, abs_zero, ← hz, mul_zero]
  have hpos : s.t ∈ Ioc 0 (T M) := ⟨hp, ht⟩
  rw [abs_le]
  constructor
  · obtain ⟨θ, hθ, _, he⟩ := Kminus_attained P hs hpos
    have hsin := mul_nonneg (C_pos M).le (sin_nonneg_of_mem_Icc hs.hφ)
    have hcos := mul_le_of_le_one_right hsin (cos_le_one θ)
    rw [← he]
    linarith only [hcos, (abs_le.mp (tiltObjective_apex_bound P hs hpos hθ)).1]
  · have h₀ := zero_mem_tiltInterval s
    have hu := (abs_le.mp (tiltObjective_apex_bound P hs hpos h₀)).2
    rw [cos_zero, mul_one] at hu
    exact (sub_le_sub (Kminus_le_tiltObjective P hs hpos h₀) le_rfl).trans hu

theorem Kminus_tendsto_zero (ht : s.t = 0) :
    Tendsto (Kminus P ∘ stateOfCoords) (𝓝[lowerDomain M] (coordsOfState s))
      (𝓝 (P_pi2 - M.C_circ * sin s.φ)) := by
  have hc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => P_pi2 - M.C_circ * sin x.1) := by fun_prop
  have herr : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => 16 * x.2.1) := by fun_prop
  have htend := (herr.continuousWithinAt (x := coordsOfState s) (s := lowerDomain M)).tendsto
  rw [show (coordsOfState s).2.1 = 0 from ht, mul_zero] at htend
  refine (hc.continuousWithinAt (x := coordsOfState s) (s := lowerDomain M)).tendsto.congr_dist
    (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ htend)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dist_comm, Real.dist_eq]
  exact Kminus_apex_bound P (s := stateOfCoords x) hx.1 hx.2

theorem Kminus_continuousOn : ContinuousOn (Kminus P ∘ stateOfCoords) (lowerDomain M) := by
  intro x hx
  have hs : IsClosedState (stateOfCoords x) := hx.1
  rcases hs.ht.1.eq_or_lt with ht | ht
  · rw [ContinuousWithinAt, Function.comp_apply, Kminus_zero P ht.symm]
    exact Kminus_tendsto_zero P ht.symm
  · exact Kminus_continuousWithinAt_of_pos P hs ⟨ht, hx.2⟩

end DelaunayDirect.EndRegions
