import DelaunayDirect.EndRegions.NumericAux

noncomputable section
namespace DelaunayDirect.EndRegions.IsProfileTable
open DirectModel Real Set PriceChecks Topology

variable {a c x : ℝ} {R : ℕ → ProfileRowData} {V Z : ℝ → ℝ → ℝ}
  (ht : IsProfileTable a 1238 R V Z)
include ht

theorem reads (hc : c ∈ boxI) (hx : x ∈ Icc (r0_of a) (profileTime a 1238)) :
    Reads R a c x ⟨V c x, odeRHS c x (V c x), profileVpp c x (V c x), Z c x⟩ := by
  intro q C R₀ Δ H hy hr hC hh ha hδ E
  have hu := ht.uniqueDiff x hx
  have hd := ((ht.regular c hc).2 x hx).2.derivWithin hu
  have hk := (ht.variations hc hx).1.derivWithin hu
  have he := ht.eval hy hh ha hδ hc hC ⟨hr, hx⟩
  refine ⟨he.state, hd ▸ he.slope, hk ▸ he.second, he.level, fun D hD => ?_⟩
  exact hk ▸ (ht.eval_sharp hy hh ha hδ hD hc hC ⟨hr, hx⟩).second

lemma core_reads (ha : IsCosineRoot a) (hc : c ∈ boxI) (hx : x ∈ Ioo (r0_of a) (135 / 100)) :
    Reads R a c x ⟨V c x, deriv (V c) x, deriv (deriv (V c)) x, Z c x⟩ := by
  have hn := Icc_mem_nhds hx.1 (hx.2.trans (lt_trans (by norm_num) (profileTime_last ha).2))
  have hm := mem_of_mem_nhds hn
  have hv := ht.regular c hc
  rw [((hv.2 x hm).2.hasDerivAt hn).deriv,
    (regularODE_second hv hn (ht.bounds hc hm).regular).deriv]
  exact ht.reads hc hm

theorem contact (ha : IsCosineRoot a) (test : Scalar R a)
    (hv : ∀ c ∈ boxI, IsRegularODE a c (domExt a) (V c)) :
    ∃ c x s, IsStripContact a V c x s := by
  have smooth (c : ℝ) (hc : c ∈ boxI) := regularODE_core_differentiable ha hc (hv c hc)
  have sub : Ioo (r0_of a) (135 / 100) ⊆ Icc (r0_of a) (profileTime a 1238) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (le_trans (by norm_num) (profileTime_last ha).2.le))
  have localTest (c : ℝ) (hc : c ∈ boxI) (x s : ℝ) (h : (x, s) ∈ stripBox) :
      1 < stripJc (Z c) x s ∧ stripMinorTest 0.001 c (V c) x s :=
    test.minors c hc x s h _ _ (ht.core_reads ha hc (stripBox_core ha h).hx)
      (ht.core_reads ha hc (stripBox_core ha h).hy)
  obtain ⟨b, hb, center⟩ := test.center
  have h : InStripCore a stripCenter.1 stripCenter.2 := stripBox_core ha stripCenter_mem
  have cen (c : ℝ) (hc : c ∈ Icc stripCMinus stripCPlus) :=
    center c hc _ _ (ht.core_reads ha (stripBracket_subset hc) h.hx)
      (ht.core_reads ha (stripBracket_subset hc) h.hy)
  refine stripGap_exists_contact (Bg := b) ha (fun c hc => (smooth c hc).1)
    (fun c hc => (smooth c hc).2) (fun _ hc _ hx => ht.level hc (sub hx))
    (fun _ hc _ hx => (ht.bounds hc (sub hx)).sensitivity)
    (fun c hc x s h => (localTest c hc x s h).1) (fun c hc x s h => (localTest c hc x s h).2)
    (fun c hc => (cen c hc).1) ?_ ?_ hb
  · rw [h.gap_eq]
    exact (cen _ (left_mem_Icc.mpr stripCMinus_lt_stripCPlus.le)).2.1 rfl
  · rw [h.gap_eq]
    exact (cen _ (right_mem_Icc.mpr stripCMinus_lt_stripCPlus.le)).2.2 rfl

end DelaunayDirect.EndRegions.IsProfileTable
