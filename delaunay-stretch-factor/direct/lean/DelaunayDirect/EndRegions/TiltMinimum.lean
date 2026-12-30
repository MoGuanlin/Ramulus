import DelaunayDirect.EndRegions.HeightRectangle
import DelaunayDirect.EndRegions.StoppingLipschitz

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def tiltLeft (s : PhysState) := min 0 (s.φ + s.t - π)

def tiltRight (s : PhysState) := max 0 (s.φ - s.t)

def tiltInterval (s : PhysState) := Icc (tiltLeft s) (tiltRight s)

lemma zero_mem_tiltInterval (s : PhysState) : 0 ∈ tiltInterval s :=
  ⟨min_le_left _ _, le_max_left _ _⟩

lemma tiltLeft_le_right (s : PhysState) : tiltLeft s ≤ tiltRight s :=
  (zero_mem_tiltInterval s).1.trans (zero_mem_tiltInterval s).2

variable {s : PhysState} {θ t : ℝ} {M : MatchingRootBounds}

lemma mem_tiltInterval_iff : θ ∈ tiltInterval s ↔
    s.φ - θ ∈ Icc (min s.φ s.t) (max s.φ (π - s.t)) := by
  simp only [tiltInterval, tiltLeft, tiltRight, mem_Icc, min_le_iff, le_max_iff]
  rw [and_comm]
  apply and_congr <;> apply or_congr <;> constructor <;> intro h <;> linarith

lemma IsClosedState.tilt_phi_mem (hs : IsClosedState s) (hθ : θ ∈ tiltInterval s) :
    s.φ - θ ∈ Icc 0 π :=
  Icc_subset_Icc (le_min hs.hφ.1 hs.ht.1) (max_le hs.hφ.2 (sub_le_self _ hs.ht.1))
    (mem_tiltInterval_iff.mp hθ)

lemma IsClosedState.abs_tilt_le_pi (hs : IsClosedState s) (hθ : θ ∈ tiltInterval s) :
    |θ| ≤ π := by
  obtain ⟨hl, hr⟩ := hs.tilt_phi_mem hθ
  exact abs_le.mpr ⟨by linarith [hs.hφ.1], by linarith [hs.hφ.2]⟩

lemma lowerAngle_mem_cap (ht : t ∈ Ioc 0 (T M)) : t ∈ Ioc 0 bCap :=
  Ioc_subset_Ioc_right (T_bounds M).2.le ht

theorem IsClosedState.tilt_mem_stoppingDomain (hs : IsClosedState s)
    (ht : s.t ∈ Ioc 0 (T M)) (hθ : θ ∈ tiltInterval s) :
    (s.φ - θ, s.e / sin s.t, s.t) ∈ stoppingDomain := by
  have hc := lowerAngle_mem_cap ht
  exact ⟨hs.tilt_phi_mem hθ, (label_div_sin_mem_iff (sin_pos_on_cap hc)).mpr hs.hd, hc⟩

def positiveLowerDomain (M : MatchingRootBounds) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closedDomain ∩ {x | x.2.1 ∈ Ioc 0 (T M)}

def tiltDomain (M : MatchingRootBounds) : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ positiveLowerDomain M ∧ p.2 ∈ tiltInterval (stateOfCoords p.1)}

variable (P : ProfileBounds M)

def tiltObjective (s : PhysState) (θ : ℝ) :=
  K₀ P (s.φ - θ) (s.e / sin s.t) s.t - M.C_circ * s.h * sin θ

def Kminus (s : PhysState) :=
  if s.t = 0 then P_pi2 - M.C_circ * sin s.φ
  else sInf (tiltObjective P s '' tiltInterval s)

lemma Kminus_zero (ht : s.t = 0) : Kminus P s = P_pi2 - M.C_circ * sin s.φ :=
  ite_eq_left ht

lemma Kminus_eq_sInf (ht : 0 < s.t) :
    Kminus P s = sInf (tiltObjective P s '' tiltInterval s) :=
  ite_eq_right ht.ne'

@[simp] lemma tiltObjective_zero (s : PhysState) :
    tiltObjective P s 0 = K₀ P s.φ (s.e / sin s.t) s.t := by
  simp [tiltObjective]

theorem tiltObjective_continuousOn_graph :
    ContinuousOn (fun p => tiltObjective P (stateOfCoords p.1) p.2) (tiltDomain M) := by
  have hz : ContinuousOn (fun p => p.1.2.2.1 / sin p.1.2.1) (tiltDomain M) :=
    continuousOn_fst.snd.snd.fst.div (continuous_sin.comp_continuousOn continuousOn_fst.snd.fst)
      (fun _ hp => (sin_pos_on_cap (lowerAngle_mem_cap hp.1.2)).ne')
  have hc : ContinuousOn (fun p => (p.1.1 - p.2, p.1.2.2.1 / sin p.1.2.1, p.1.2.1))
      (tiltDomain M) :=
    (continuousOn_fst.fst.sub continuousOn_snd).prodMk (hz.prodMk continuousOn_fst.snd.fst)
  have hm := (K₀_locallyLipschitzOn P).continuousOn.comp' hc
    (fun _ hp => IsClosedState.tilt_mem_stoppingDomain hp.1.1 hp.1.2 hp.2)
  have hd : ContinuousOn (fun p => M.C_circ * p.1.2.2.2 * sin p.2) (tiltDomain M) := by fun_prop
  exact hm.sub hd

lemma tiltObjective_continuousOn (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M)) :
    ContinuousOn (tiltObjective P s) (tiltInterval s) := by
  have hc : Continuous (fun θ : ℝ => (coordsOfState s, θ)) := continuous_const.prodMk continuous_id
  have h := (tiltObjective_continuousOn_graph P).comp' (hc.continuousOn (s := tiltInterval s))
    (fun _ hθ => ⟨⟨hs, ht⟩, hθ⟩)
  simpa only [stateOfCoords_coordsOfState] using h

theorem Kminus_isLeast (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M)) :
    IsLeast (tiltObjective P s '' tiltInterval s) (Kminus P s) := by
  rw [Kminus_eq_sInf P ht.1]
  exact (isCompact_Icc.image_of_continuousOn (tiltObjective_continuousOn P hs ht)).isLeast_sInf
    (Nonempty.image _ ⟨0, zero_mem_tiltInterval s⟩)

lemma Kminus_le_tiltObjective (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval s) : Kminus P s ≤ tiltObjective P s θ :=
  (Kminus_isLeast P hs ht).2 (mem_image_of_mem _ hθ)

theorem Kminus_attained (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M)) :
    ∃ θ ∈ tiltInterval s, IsMinOn (tiltObjective P s) (tiltInterval s) θ ∧
      tiltObjective P s θ = Kminus P s := by
  obtain ⟨θ, hθ, he⟩ := (Kminus_isLeast P hs ht).1
  exact ⟨θ, hθ, isMinOn_iff.mpr (fun _ h => he.trans_le (Kminus_le_tiltObjective P hs ht h)), he⟩

lemma Kminus_le_K₀ (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M)) :
    Kminus P s ≤ K₀ P s.φ (s.e / sin s.t) s.t := by
  simpa only [tiltObjective_zero] using Kminus_le_tiltObjective P hs ht (zero_mem_tiltInterval s)

end DelaunayDirect.EndRegions
