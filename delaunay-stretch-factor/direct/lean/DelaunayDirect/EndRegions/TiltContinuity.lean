import DelaunayDirect.EndRegions.TiltMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

lemma continuous_tiltLeft : Continuous (tiltLeft ∘ stateOfCoords) := by
  unfold Function.comp tiltLeft stateOfCoords
  fun_prop

lemma continuous_tiltRight : Continuous (tiltRight ∘ stateOfCoords) := by
  unfold Function.comp tiltRight stateOfCoords
  fun_prop

def tiltAt (s : PhysState) (q : ℝ) :=
  (1 - q) * tiltLeft s + q * tiltRight s

@[simp] lemma tiltAt_zero (s : PhysState) : tiltAt s 0 = tiltLeft s := by simp [tiltAt]

@[simp] lemma tiltAt_one (s : PhysState) : tiltAt s 1 = tiltRight s := by simp [tiltAt]

lemma continuous_tiltAt :
    Continuous (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => tiltAt (stateOfCoords p.1) p.2) :=
  ((continuous_const.sub continuous_snd).mul (continuous_tiltLeft.comp continuous_fst)).add
    (continuous_snd.mul (continuous_tiltRight.comp continuous_fst))

lemma tiltAt_mem (s : PhysState) {q : ℝ} (hq : q ∈ Icc 0 1) : tiltAt s q ∈ tiltInterval s :=
  (convex_Icc (𝕜 := ℝ) _ _) (left_mem_Icc.mpr (tiltLeft_le_right s))
    (right_mem_Icc.mpr (tiltLeft_le_right s)) (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel _ _)

theorem tiltAt_image (s : PhysState) : tiltAt s '' Icc 0 1 = tiltInterval s := by
  have hc : Continuous (tiltAt s) := by unfold tiltAt; fun_prop
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hq => tiltAt_mem s hq)) ?_
  simpa only [tiltAt_zero, tiltAt_one, tiltInterval] using
    intermediate_value_Icc zero_le_one hc.continuousOn

private lemma continuousOn_sInf_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {K : Set Y} {f : X → Y → ℝ} (hk : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ K)) :
    ContinuousOn (fun x => sInf (f x '' K)) D := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun p : D × K => f p.1 p.2) :=
    hf.comp_continuous (f := fun p : D × K => ((p.1 : X), (p.2 : Y)))
      (by fun_prop) (fun p => ⟨p.1.property, p.2.property⟩)
  have hmin := isCompact_univ.continuous_sInf (f := fun x : D => K.domRestrict (f x)) hc
  rw [continuousOn_iff_continuous_domRestrict, domRestrict_def]
  simpa only [image_univ, range_domRestrict] using hmin

variable {M : MatchingRootBounds} (P : ProfileBounds M) {s : PhysState}

lemma Kminus_eq_rescaled (ht : 0 < s.t) :
    Kminus P s = sInf ((fun q => tiltObjective P s (tiltAt s q)) '' Icc 0 1) := by
  rw [Kminus_eq_sInf P ht, ← tiltAt_image s, image_image]

lemma tiltObjective_rescaled_continuousOn :
    ContinuousOn (fun p => tiltObjective P (stateOfCoords p.1) (tiltAt (stateOfCoords p.1) p.2))
      (positiveLowerDomain M ×ˢ Icc 0 1) := by
  have hc := continuous_fst.prodMk continuous_tiltAt
  have hg := (tiltObjective_continuousOn_graph P).comp'
    (hc.continuousOn (s := positiveLowerDomain M ×ˢ Icc 0 1))
    (fun _ hp => ⟨hp.1, tiltAt_mem _ hp.2⟩)
  exact hg

theorem Kminus_continuousOn_pos :
    ContinuousOn (Kminus P ∘ stateOfCoords) (positiveLowerDomain M) := by
  have hc := continuousOn_sInf_image
    (f := fun x q => tiltObjective P (stateOfCoords x) (tiltAt (stateOfCoords x) q))
    isCompact_Icc (tiltObjective_rescaled_continuousOn P)
  exact hc.congr (fun _ hx => Kminus_eq_rescaled P hx.2.1)

def lowerDomain (M : MatchingRootBounds) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closedDomain ∩ {x | x.2.1 ≤ T M}

theorem Kminus_continuousWithinAt_of_pos (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M)) :
    ContinuousWithinAt (Kminus P ∘ stateOfCoords) (lowerDomain M) (coordsOfState s) := by
  have hc := Kminus_continuousOn_pos P (coordsOfState s) ⟨hs, ht⟩
  apply hc.mono_of_mem_nhdsWithin
  have hp : ContinuousWithinAt (fun x => x.2.1) (lowerDomain M) (coordsOfState s) :=
    continuous_snd.fst.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hp (Ioi_mem_nhds ht.1)] with x hx hx'
  exact ⟨hx.1, hx', hx.2⟩

end DelaunayDirect.EndRegions
