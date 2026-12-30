import DelaunayDirect.EndRegions.TableReturn

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s : PhysState} {v : ℝ}

namespace SignedTable

lemma reflectZ_interior (hs : s.IsInterior) : (reflectZ s).IsInterior := by
  obtain ⟨hp, hp', ht, ht', hd, hl, hu⟩ := hs
  refine ⟨hp, hp', sub_pos.mpr ht', sub_lt_self _ ht, ?_, ?_⟩
  · simpa only [reflectZ, sin_pi_sub] using hd
  · dsimp only [reflectZ]
    rw [show s.φ + (π - s.t) = s.φ - s.t + π by ring,
      show s.φ - (π - s.t) = s.φ + s.t - π by ring, cos_add_pi, cos_sub_pi]
    exact ⟨neg_lt_neg hu, neg_lt_neg hl⟩

inductive Entry (P : ProfileBounds M) : PhysState → ℝ → Prop
  | center {h : ℝ} (hh : h ∈ Ioo (-1) 1) : Entry P (central h) 0
  | diagonal {t : ℝ} (ht : t ∈ Icc (T M) P_pi2) :
      Entry P (fan (H P (T M) (T M)) t) 0
  | initial {t : ℝ} (ht : t ∈ Icc (T M) (beta M (T M))) :
      Entry P (positive P (T M) t) (k P (T M) t)
  | arm {r : ℝ} (hr : r ∈ Icc (T M) M.x_star) :
      Entry P (positive P r (beta M r)) (k P r (beta M r))
  | trialX {t : ℝ} (ht : t ∈ Icc (beta M M.x_star) (TStar M)) :
      Entry P (positive P M.x_star t) (k P M.x_star t)
  | trialY {t : ℝ} (ht : t ∈ Icc (RStar M) (beta M M.y_star)) :
      Entry P (positive P M.y_star t) (k P M.y_star t)
  | segment {w : ℝ} (hw : w ∈ Icc 0 (bStar M)) :
      Entry P (returnPoint P w) (k P M.x_star (TStar M))
  | imageY {s : PhysState} {v : ℝ} (h : Entry P s v) : Entry P (reflectY s) v
  | imageZ {s : PhysState} {v : ℝ} (h : Entry P s v) : Entry P (reflectZ s) (-v)

lemma Entry.imageX (h : Entry P s v) : Entry P (reflectZ (reflectY s)) (-v) :=
  h.imageY.imageZ

end SignedTable

open SignedTable

namespace EndRegionBounds

variable (cert : EndRegionBounds M P)
include cert

theorem signed_table (h : Entry P s v) :
    s.IsInterior ∧ (coordsOfState s ∈ endDomain M → Kend P s = v) := by
  induction h with
  | center hh =>
    exact ⟨central_interior_iff.mpr hh, fun he => (central_not_mem_endDomain M _ he).elim⟩
  | diagonal ht => exact ⟨cert.fan_physical ht, cert.Kend_fan ht⟩
  | initial ht => exact ⟨(cert.initial_saturated ht).1, cert.Kend_initial ht⟩
  | arm hr => exact ⟨(cert.arm_saturated hr).1, cert.Kend_arm hr⟩
  | trialX ht => exact ⟨(cert.x_trial ht).saturated.1, fun _ => (cert.x_trial ht).price⟩
  | trialY ht => exact ⟨(cert.y_trial ht).saturated.1, fun _ => (cert.y_trial ht).price⟩
  | segment hw => exact ⟨cert.return_interior hw, fun _ => cert.Kend_return hw⟩
  | @imageY s v _ ih =>
    have hs : IsClosedState s := .of_physical (.inr (.inr ih.1))
    refine ⟨reflectY_interior ih.1, fun he => (Kend_reflectY P hs).trans (ih.2 ?_)⟩
    exact mem_endDomain_iff.mpr ⟨hs, (mem_endDomain_iff.mp he).2⟩
  | @imageZ s v _ ih =>
    refine ⟨reflectZ_interior ih.1, fun he =>
      (Kend_reflectZ P s).trans (congrArg Neg.neg (ih.2 ?_))⟩
    refine mem_endDomain_iff.mpr ⟨.of_physical (.inr (.inr ih.1)), ?_⟩
    exact (mem_endDomain_iff.mp he).2.symm.imp reflectZ_upper_iff.mp reflectZ_lower_iff.mp

theorem signed_lower_table (h : Entry P s v) (hs : coordsOfState s ∈ positiveLowerDomain M) :
    Kend P s = v ∧
    (coordsOfState (reflectY s) ∈ positiveLowerDomain M ∧ Kend P (reflectY s) = v) ∧
    (coordsOfState (reflectZ s) ∈ upperDomain M ∧ Kend P (reflectZ s) = -v) ∧
    (coordsOfState (reflectZ (reflectY s)) ∈ upperDomain M ∧
      Kend P (reflectZ (reflectY s)) = -v) := by
  have hc : IsClosedState s := hs.1
  have hy : coordsOfState (reflectY s) ∈ positiveLowerDomain M := ⟨hc.reflectY, hs.2⟩
  have hz : coordsOfState (reflectZ s) ∈ upperDomain M :=
    ⟨hc.reflectZ, reflectZ_upper_iff.mpr hs.2.2⟩
  have hx : coordsOfState (reflectZ (reflectY s)) ∈ upperDomain M :=
    ⟨hc.reflectY.reflectZ, hz.2⟩
  exact ⟨(cert.signed_table h).2 (.inl ⟨hc, hs.2.2⟩),
    ⟨hy, (cert.signed_table h.imageY).2 (.inl ⟨hy.1, hy.2.2⟩)⟩,
    ⟨hz, (cert.signed_table h.imageZ).2 (.inr hz)⟩,
    ⟨hx, (cert.signed_table h.imageX).2 (.inr hx)⟩⟩

theorem signed_table_unique {v' : ℝ} (h : Entry P s v) (h' : Entry P s v')
    (he : coordsOfState s ∈ endDomain M) : v = v' :=
  ((cert.signed_table h).2 he).symm.trans ((cert.signed_table h').2 he)

end EndRegionBounds
end DelaunayDirect.EndRegions
