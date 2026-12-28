module

public import DelaunayStretch.LowerBound.SidePathLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain.SidePathLimit
open Set Filter Calibration

variable {R : ODERootData} {C : LowerNumericCertificate R} {n : ℕ} {hn : 0 < n}
  (γ : SidePathLimit C hn) {s t : ℝ} {J : Set ℝ}

theorem notMem_interior_powerCell (ht : t ∈ Icc (0 : ℝ) 6)
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    γ.curve t ∉ interior ((twoWingChain C n).powerCell i) :=
  notMem_interior_powerCell_of_tendsto_sideGraphSet C hn γ.tendsto_mesh (γ.tendsto_at ht)
    (Eventually.of_forall fun j => shortestSideCurve_mem_sideGraphSet C hn (γ.mesh_ge j) t) i

theorem mem_diskUnion_iff (ht : t ∈ Icc (0 : ℝ) 6) :
    γ.curve t ∈ (twoWingChain C n).diskUnion ↔ γ.curve t ∈ railsAndGates C n := by
  rw [railsAndGates_eq_sdiff C hn, Set.mem_sdiff, mem_iUnion, not_exists,
    and_iff_left (γ.notMem_interior_powerCell ht)]

theorem mapsTo_diskUnion_compl (hJ : J ⊆ Icc (0 : ℝ) 6)
    (hF : MapsTo γ.curve J (excursionSet C hn)ᶜ) :
    MapsTo γ.curve J (twoWingChain C n).diskUnionᶜ :=
  fun _ ht hk => hF ht (railsAndGates_subset_excursionSet C hn
    ((γ.mem_diskUnion_iff (hJ ht)).mp hk))

theorem dist_le_of_exterior_Icc (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 6)
    (hout : MapsTo γ.curve (Icc s t) (twoWingChain C n).diskUnionᶜ) :
    dist (γ.curve s) (γ.curve t) ≤ railK * (t - s) := by
  have hsub := Icc_subset_Icc hs ht
  have he : MapsTo γ.curve (Icc s t) (hexExterior C n) :=
    fun _ ha => mem_hexExterior_of_mem_pathBox (γ.mapsTo_pathBox (hsub ha)) (hout ha)
  have hbound := eventually_dist_shortestSideCurve_le C hn γ.tendsto_mesh γ.mesh_ge
    (γ.uniform.mono hsub) he hs hst
  have hd := γ.tendsto_dist (hsub (left_mem_Icc.mpr hst)) (hsub (right_mem_Icc.mpr hst))
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp γ.tendsto_mesh
  have hu := (tendsto_const_nhds (x := railK * (t - s))).add herr
  simpa only [add_zero] using le_of_tendsto_of_tendsto hd hu hbound

theorem lipschitzOnWith_of_exterior (hJ : J ⊆ Icc (0 : ℝ) 6) (hc : OrdConnected J)
    (hout : MapsTo γ.curve J (twoWingChain C n).diskUnionᶜ) :
    LipschitzOnWith railK.toNNReal γ.curve J := by
  have h {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
      dist (γ.curve a) (γ.curve b) ≤ railK * dist a b := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact γ.dist_le_of_exterior_Icc (hJ ha).1 hab (hJ hb).2 (hout.mono_left (hc.out ha hb))
  refine .of_dist_le' fun a ha b hb => ?_
  rcases le_total a b with hab | hba
  · exact h ha hb hab
  · rw [dist_comm, dist_comm a]
    exact h hb ha hba

theorem lipschitzOnWith_Icc_of_exterior_Ioo (hs : 0 ≤ s) (ht : t ≤ 6)
    (hout : MapsTo γ.curve (Ioo s t) (twoWingChain C n).diskUnionᶜ) :
    LipschitzOnWith railK.toNNReal γ.curve (Icc s t) := by
  rcases eq_or_ne s t with rfl | hne
  · simp [LipschitzOnWith]
  have hsub := Icc_subset_Icc hs ht
  have hc := γ.lipschitzOnWith.continuousOn.mono hsub
  rw [← closure_Ioo hne] at hc ⊢
  exact .closure hc (γ.lipschitzOnWith_of_exterior (Ioo_subset_Icc_self.trans hsub)
    ordConnected_Ioo hout)

private theorem railK_pos : 0 < railK := lt_trans (by norm_num) railK_mem.1

theorem dist_le_of_exterior_Ioo (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 6)
    (hout : MapsTo γ.curve (Ioo s t) (twoWingChain C n).diskUnionᶜ) :
    dist (γ.curve s) (γ.curve t) ≤ railK * (t - s) := by
  have h := (γ.lipschitzOnWith_Icc_of_exterior_Ioo hs ht hout).dist_le_mul
    s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst)
  rwa [Real.coe_toNNReal _ railK_pos.le, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hst)] at h

theorem abs_excursionLabel_sub_le_of_gap (hn₂ : 2 ≤ n) (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ 6) (hF : MapsTo γ.curve (Ioo s t) (excursionSet C hn)ᶜ)
    (ha : γ.curve s ∈ excursionSet C hn) (hb : γ.curve t ∈ excursionSet C hn) :
    |excursionLabel C hn (γ.curve s) - excursionLabel C hn (γ.curve t)| ≤ t - s := by
  have hsub := Icc_subset_Icc hs ht
  have ho := Ioo_subset_Icc_self.trans hsub
  have hout := γ.mapsTo_diskUnion_compl ho hF
  have hbox : MapsTo γ.curve (Ioo s t) (pathBox R \ excursionSet C hn) :=
    fun _ hu => ⟨γ.mapsTo_pathBox (ho hu), hF hu⟩
  have hchord := exterior_excursion_chord C hn₂ hst
    (γ.lipschitzOnWith.continuousOn.mono hsub) hbox hout ha hb
  exact (mul_le_mul_iff_right₀ railK_pos).mp
    (hchord.trans (γ.dist_le_of_exterior_Ioo hs hst.le ht hout))

end DelaunayStretch.LowerBound.TwoWingChain.SidePathLimit
