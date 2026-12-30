import DelaunayDirect.MediumAngles.ExitUniqueness

namespace DelaunayDirect.MediumAngles

open Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u A y : ℝ}

def IsExitMin (φ u A y : ℝ) : Prop :=
  y ∈ exitInterval M A ∧ exitCost P φ u A y = exitMinimum P φ u A

def exitArgmin (φ u A : ℝ) : ℝ := Classical.epsilon (IsExitMin P φ u A)

theorem exitArgmin_spec (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    IsExitMin P φ u A (exitArgmin P φ u A) :=
  Classical.epsilon_spec (p := IsExitMin P φ u A) (exitMinimum_isLeast P φ u hA).1

theorem exitArgmin_eq (U : UniqueSign P) (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : IsExitMin P φ u A y) : exitArgmin P φ u A = y :=
  (exitMinimum_unique P U hu hA).unique (exitArgmin_spec P φ u (Ioo_subset_Icc_self hA)) hy

theorem exitInterval_subset (hA : A ∈ Icc (T M) (F M)) : exitInterval M A ⊆ Icc 0 π :=
  Icc_subset_Icc (exitAngle_mem hA).1.le (sub_le_self _ (exitAngle_mem hA).1.le)

section

variable {ι : Type*} {l : Filter ι} {a v w z : ι → ℝ}

theorem isExitMin_of_tendsto [l.NeBot] (hA : A ∈ Ioo (T M) (F M))
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 φ)) (hw : Tendsto w l (𝓝 u))
    (hz : Tendsto z l (𝓝 y)) (hm : ∀ᶠ i in l, IsExitMin P (v i) (w i) (a i) (z i)) :
    IsExitMin P φ u A y := by
  have hf := ((exitAngle_continuous M).continuousAt (Icc_mem_nhds hA.1 hA.2)).tendsto.comp ha
  refine ⟨⟨le_of_tendsto_of_tendsto hf hz (hm.mono fun _ h => h.1.1),
    le_of_tendsto_of_tendsto hz (hf.const_sub π) (hm.mono fun _ h => h.1.2)⟩, ?_⟩
  let s := {p : ℝ × ℝ × ℝ × ℝ | p.1 ∈ Icc (T M) (F M)}
  have hs : s ∈ 𝓝 (A, φ, u, y) := continuousAt_fst.preimage_mem_nhds (Icc_mem_nhds hA.1 hA.2)
  have h₁ : Continuous (fun p : s => p.val.1) := by fun_prop
  have h₂ : Continuous (fun p : s => p.val.2.1) := by fun_prop
  have h₃ : Continuous (fun p : s => p.val.2.2.1) := by fun_prop
  have hg : ContinuousOn (fun p => exitCost P p.2.1 p.2.2.1 p.1 p.2.2.2) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact exitCost_continuous P h₂ h₃ h₁ (by fun_prop) (fun p => p.property)
  have hc : ContinuousOn (fun p => exitMinimum P p.2.1 p.2.2.1 p.1) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact exitMinimum_continuous P h₂ h₃ h₁ (fun p => p.property)
  have hp := ha.prodMk_nhds (hv.prodMk_nhds (hw.prodMk_nhds hz))
  exact tendsto_nhds_unique_of_eventuallyEq ((hg.continuousAt hs).tendsto.comp hp)
    ((hc.continuousAt hs).tendsto.comp hp) (hm.mono fun _ h => h.2)

theorem tendsto_of_isExitMin (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y)
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 φ)) (hw : Tendsto w l (𝓝 u))
    (hm : ∀ᶠ i in l, IsExitMin P (v i) (w i) (a i) (z i)) :
    Tendsto z l (𝓝 y) := by
  have hb : ∀ᶠ i in l, z i ∈ Icc 0 π := by
    filter_upwards [ha.eventually_mem (Icc_mem_nhds hA.1 hA.2), hm] with i hi h
    exact exitInterval_subset hi h.1
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb ?_
  intro x _ hx
  obtain ⟨L, hL, hz⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have hx' := isExitMin_of_tendsto P hA (ha.mono_left hL) (hv.mono_left hL)
    (hw.mono_left hL) hz (hm.filter_mono hL)
  exact (exitMinimum_unique P U hu hA).unique hx' hy

theorem exitMin_eventually_interior (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y)
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 φ)) (hw : Tendsto w l (𝓝 u))
    (hm : ∀ᶠ i in l, IsExitMin P (v i) (w i) (a i) (z i)) :
    ∀ᶠ i in l,
      let J := Ioo (exitAngle M A) (π - exitAngle M A) ∩
        Ioo (exitAngle M (a i)) (π - exitAngle M (a i))
      y ∈ J ∧ z i ∈ J := by
  have hi := exitMinimum_interior P hu hA hy.1 hy.2
  have hz := tendsto_of_isExitMin P U hu hA hy ha hv hw hm
  have hf := ((exitAngle_continuous M).continuousAt (Icc_mem_nhds hA.1 hA.2)).tendsto.comp ha
  have hg := hf.const_sub π
  have hold := (hf.eventually_lt_const hi.1).and (hg.eventually_const_lt hi.2)
  have hnew := (hf.eventually_lt hz hi.1).and (hz.eventually_lt hg hi.2)
  filter_upwards [hold, hz.eventually_mem (Ioo_mem_nhds hi.1 hi.2), hnew] with i hy' hz' hi'
  exact ⟨⟨hi, hy'⟩, hz', hi'⟩

theorem exitMinimum_sub_mem_Icc {φ' u' A' z : ℝ}
    (hA : A ∈ Icc (T M) (F M)) (hA' : A' ∈ Icc (T M) (F M))
    (hy : IsExitMin P φ u A y) (hz : IsExitMin P φ' u' A' z)
    (hy' : y ∈ exitInterval M A') (hz' : z ∈ exitInterval M A) :
    exitMinimum P φ' u' A' - exitMinimum P φ u A ∈
      Icc (exitCost P φ' u' A' z - exitCost P φ u A z)
        (exitCost P φ' u' A' y - exitCost P φ u A y) :=
  ⟨sub_le_sub hz.2.le ((exitMinimum_isLeast P φ u hA).2 (mem_image_of_mem _ hz')),
    sub_le_sub ((exitMinimum_isLeast P φ' u' hA').2 (mem_image_of_mem _ hy')) hy.2.le⟩

theorem exitMinimum_eventually_sub_mem_Icc (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y)
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 φ)) (hw : Tendsto w l (𝓝 u))
    (hm : ∀ᶠ i in l, IsExitMin P (v i) (w i) (a i) (z i)) :
    ∀ᶠ i in l, exitMinimum P (v i) (w i) (a i) - exitMinimum P φ u A ∈
      Icc (exitCost P (v i) (w i) (a i) (z i) - exitCost P φ u A (z i))
        (exitCost P (v i) (w i) (a i) y - exitCost P φ u A y) := by
  have hi := exitMin_eventually_interior P U hu hA hy ha hv hw hm
  filter_upwards [ha.eventually_mem (Icc_mem_nhds hA.1 hA.2), hm, hi] with i ha' hz hi'
  exact exitMinimum_sub_mem_Icc P (Ioo_subset_Icc_self hA) ha' hy hz
    (Ioo_subset_Icc_self hi'.1.2) (Ioo_subset_Icc_self hi'.2.1)

end

private theorem exitArgmin_eventually (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    ∀ᶠ p in 𝓝 (A, φ, u), IsExitMin P p.2.1 p.2.2 p.1 (exitArgmin P p.2.1 p.2.2 p.1) := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Icc_mem_nhds hA.1 hA.2)] with p hp
  exact exitArgmin_spec P _ _ hp

theorem exitArgmin_continuousAt (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => exitArgmin P p.2.1 p.2.2 p.1) (A, φ, u) :=
  tendsto_of_isExitMin P U hu hA (exitArgmin_spec P φ u (Ioo_subset_Icc_self hA))
    continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_snd.comp continuousAt_snd) (exitArgmin_eventually P φ u hA)

theorem exitMinimum_sub_bounds (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y) :
    ∀ᶠ p in 𝓝 (A, φ, u),
      let z := exitArgmin P p.2.1 p.2.2 p.1
      exitMinimum P p.2.1 p.2.2 p.1 - exitMinimum P φ u A ∈
        Icc (exitCost P p.2.1 p.2.2 p.1 z - exitCost P φ u A z)
          (exitCost P p.2.1 p.2.2 p.1 y - exitCost P φ u A y) :=
  exitMinimum_eventually_sub_mem_Icc P U hu hA hy
    continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_snd.comp continuousAt_snd) (exitArgmin_eventually P φ u hA)

end

end DelaunayDirect.MediumAngles
