module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonClosedCuts
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {u v : P.faces}
  {p : P.dual.Walk u v} {d e : P.dual.Dart} {γ : I → P.vertices → ℝ} {s t : I}

noncomputable def firstHit (γ : I → P.vertices → ℝ) (d : P.dual.Dart) : I :=
  sInf (γ ⁻¹' cutRegion d.snd d.fst)

theorem firstHit_le_of_mem_cutRegion (ht : γ t ∈ cutRegion d.snd d.fst) :
    firstHit γ d ≤ t :=
  sInf_le (s := γ ⁻¹' cutRegion d.snd d.fst) ht

theorem firstHit_le_of_mem_closedHinge (ht : γ t ∈ closedHinge d) : firstHit γ d ≤ t := by
  rw [closedHinge_eq_cutRegion_inter] at ht
  exact firstHit_le_of_mem_cutRegion ht.2

theorem isLeast_firstHit (hp : p.IsPath) (hd : d ∈ p.darts)
    (hγ : Continuous γ) (h₁ : γ 1 ∈ P.simplex v.val) :
    IsLeast (γ ⁻¹' cutRegion d.snd d.fst) (firstHit γ d) :=
  ((isClosed_cutRegion d.snd d.fst).preimage hγ).isCompact.isLeast_sInf
    ⟨1, (endpoints_subset_cutRegion hp hd).2 h₁⟩

theorem exists_mem_closedHinge_Icc (hγ : Continuous γ) (hmem : ∀ r, γ r ∈ P.realization)
    (hst : s ≤ t) (hs : γ s ∈ cutRegion d.fst d.snd) (ht : γ t ∈ cutRegion d.snd d.fst) :
    ∃ r ∈ Set.Icc s t, γ r ∈ closedHinge d := by
  have hcover : Set.Icc s t ⊆ (γ ⁻¹' cutRegion d.fst d.snd) ∪ (γ ⁻¹' cutRegion d.snd d.fst) :=
    fun r _ => mem_cutRegion_or d.adj (hmem r)
  obtain ⟨r, hr, ha, hb⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    ((isClosed_cutRegion d.fst d.snd).preimage hγ) ((isClosed_cutRegion d.snd d.fst).preimage hγ)
    hcover ⟨s, Set.left_mem_Icc.mpr hst, hs⟩ ⟨t, Set.right_mem_Icc.mpr hst, ht⟩
  rw [closedHinge_eq_cutRegion_inter]
  exact ⟨r, hr, ha, hb⟩

theorem firstHit_mem_closedHinge (hp : p.IsPath) (hd : d ∈ p.darts)
    (hγ : Continuous γ) (hmem : ∀ r, γ r ∈ P.realization)
    (h₀ : γ 0 ∈ P.simplex u.val) (h₁ : γ 1 ∈ P.simplex v.val) :
    γ (firstHit γ d) ∈ closedHinge d := by
  obtain ⟨t, ht, hh⟩ := exists_mem_closedHinge_Icc (d := d) hγ hmem unitInterval.nonneg'
    ((endpoints_subset_cutRegion hp hd).1 h₀) (isLeast_firstHit hp hd hγ h₁).1
  rwa [ht.2.antisymm (firstHit_le_of_mem_closedHinge hh)] at hh

theorem pairwise_firstHit_le (hp : p.IsPath) (γ : I → P.vertices → ℝ) :
    p.darts.Pairwise fun d e => firstHit γ d ≤ firstHit γ e :=
  (pairwise_cutRegion_ssubset hp).imp fun h => sInf_le_sInf (Set.preimage_mono h.1)

theorem monotone_firstHit (hp : p.IsPath) (γ : I → P.vertices → ℝ) :
    Monotone fun i : Fin p.darts.length => firstHit γ (p.darts.get i) :=
  monotone_iff_forall_lt.mpr fun _ _ hij => (pairwise_firstHit_le hp γ).rel_get_of_lt hij

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
