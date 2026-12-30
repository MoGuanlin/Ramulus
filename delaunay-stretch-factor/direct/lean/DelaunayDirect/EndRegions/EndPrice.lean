import DelaunayDirect.EndRegions.EndReflection
import DelaunayDirect.EndRegions.TiltApex

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def upperDomain (M : MatchingRootBounds) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closedDomain ∩ {x | F M ≤ x.2.1}

def endDomain (M : MatchingRootBounds) := lowerDomain M ∪ upperDomain M

lemma isCompact_lowerDomain (M : MatchingRootBounds) : IsCompact (lowerDomain M) :=
  isCompact_closedDomain.inter_right (isClosed_le continuous_snd.fst continuous_const)

lemma isCompact_upperDomain (M : MatchingRootBounds) : IsCompact (upperDomain M) :=
  isCompact_closedDomain.inter_right (isClosed_le continuous_const continuous_snd.fst)

lemma isCompact_endDomain (M : MatchingRootBounds) : IsCompact (endDomain M) :=
  (isCompact_lowerDomain M).union (isCompact_upperDomain M)

variable {M : MatchingRootBounds} (P : ProfileBounds M) {s : PhysState}

lemma mem_endDomain_iff : coordsOfState s ∈ endDomain M ↔
    IsClosedState s ∧ (s.t ≤ T M ∨ F M ≤ s.t) :=
  and_or_left.symm

lemma reflectZ_lower_iff : (reflectZ s).t ≤ T M ↔ F M ≤ s.t := sub_le_comm

lemma reflectZ_upper_iff : F M ≤ (reflectZ s).t ↔ s.t ≤ T M :=
  sub_le_sub_iff_left π

lemma continuous_reflectZ :
    Continuous (fun x => coordsOfState (reflectZ (stateOfCoords x))) := by
  unfold coordsOfState reflectZ stateOfCoords
  fun_prop

lemma reflectZ_mapsTo_lower :
    MapsTo (fun x => coordsOfState (reflectZ (stateOfCoords x))) (upperDomain M) (lowerDomain M) :=
  fun _ hx => ⟨IsClosedState.reflectZ hx.1, reflectZ_lower_iff.mpr hx.2⟩

def Kplus (s : PhysState) := -Kminus P (reflectZ s)

lemma Kplus_pi (ht : s.t = π) : Kplus P s = -P_pi2 + M.C_circ * sin s.φ := by
  have hz : (reflectZ s).t = 0 := sub_eq_zero.mpr ht.symm
  rw [Kplus, Kminus_zero P hz, neg_sub, sub_eq_neg_add]
  rfl

theorem Kplus_apex_bound (hs : IsClosedState s) (ht : F M ≤ s.t) :
    |Kplus P s - (-P_pi2 + M.C_circ * sin s.φ)| ≤ 16 * (π - s.t) := by
  rw [Kplus, show -P_pi2 + M.C_circ * sin s.φ = -(P_pi2 - M.C_circ * sin s.φ) by ring,
    neg_sub_neg, abs_sub_comm]
  exact Kminus_apex_bound P hs.reflectZ (reflectZ_lower_iff.mpr ht)

theorem Kplus_continuousOn : ContinuousOn (Kplus P ∘ stateOfCoords) (upperDomain M) :=
  ((Kminus_continuousOn P).comp' continuous_reflectZ.continuousOn reflectZ_mapsTo_lower).neg

theorem Kplus_reflectY (hs : IsClosedState s) (ht : F M ≤ s.t) :
    Kplus P (reflectY s) = Kplus P s := by
  rw [Kplus, Kplus, reflectZ_reflectY, Kminus_reflectY P hs.reflectZ (reflectZ_lower_iff.mpr ht)]

def Kend (s : PhysState) :=
  if s.t ≤ T M then Kminus P s else if F M ≤ s.t then Kplus P s else 0

lemma Kend_lower (ht : s.t ≤ T M) : Kend P s = Kminus P s := ite_eq_left ht

lemma Kend_upper (ht : F M ≤ s.t) : Kend P s = Kplus P s := by
  rw [Kend, ite_eq_right ((cuts M).2.1.trans_le ht).not_ge, ite_eq_left ht]

lemma Kend_zero (ht : s.t = 0) : Kend P s = P_pi2 - M.C_circ * sin s.φ := by
  rw [Kend_lower P (by linarith [M.hr0_bounds]), Kminus_zero P ht]

lemma Kend_pi (ht : s.t = π) : Kend P s = -P_pi2 + M.C_circ * sin s.φ := by
  rw [Kend_upper P ((cuts M).2.2.le.trans_eq ht.symm), Kplus_pi P ht]

theorem Kend_reflectY (hs : IsClosedState s) : Kend P (reflectY s) = Kend P s := by
  by_cases hl : s.t ≤ T M
  · rw [Kend_lower P (s := reflectY s) hl, Kend_lower P hl, Kminus_reflectY P hs hl]
  by_cases hu : F M ≤ s.t
  · rw [Kend_upper P (s := reflectY s) hu, Kend_upper P hu, Kplus_reflectY P hs hu]
  simp [Kend, reflectY, hl, hu]

theorem Kend_reflectZ (s : PhysState) : Kend P (reflectZ s) = -Kend P s := by
  by_cases hl : s.t ≤ T M
  · rw [Kend_upper P (reflectZ_upper_iff.mpr hl), Kend_lower P hl, Kplus, reflectZ_reflectZ]
  by_cases hu : F M ≤ s.t
  · rw [Kend_lower P (reflectZ_lower_iff.mpr hu), Kend_upper P hu, Kplus, neg_neg]
  simp [Kend, reflectZ_lower_iff, reflectZ_upper_iff, hl, hu]

lemma Kend_reflectX (hs : IsClosedState s) : Kend P (reflectZ (reflectY s)) = -Kend P s := by
  rw [Kend_reflectZ, Kend_reflectY P hs]

theorem Kend_continuousOn : ContinuousOn (Kend P ∘ stateOfCoords) (endDomain M) := by
  apply ContinuousOn.union_of_isClosed _ _ (isCompact_lowerDomain M).isClosed
    (isCompact_upperDomain M).isClosed
  · exact (Kminus_continuousOn P).congr (fun x hx => Kend_lower P (s := stateOfCoords x) hx.2)
  · exact (Kplus_continuousOn P).congr (fun x hx => Kend_upper P (s := stateOfCoords x) hx.2)

end DelaunayDirect.EndRegions
