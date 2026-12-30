import DelaunayChains.Switches.SlideDerivative
import DelaunayChains.Switches.Ends

namespace DelaunayChains.Switches

open Interfaces Real Set Filter Topology

section ClosedCover

variable {ι : Type*} [Finite ι] {s : ι → Set ℝ} {F : ℝ → ℝ} {a b : ℝ}

theorem eventually_gt_of_incident_deriv_pos (hc : ∀ i, IsClosed (s i))
    (hd : ∀ i x, x ∈ s i → ∃ d, 0 < d ∧ HasDerivWithinAt F d (s i) x) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, y ∈ ⋃ i, s i → F x < F y := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ s i → x < y → 0 < slope F x y := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : x ∈ s i
    · obtain ⟨d, hpos, hder⟩ := hd i x hi
      have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hder).eventually_const_lt hpos
      filter_upwards [eventually_nhdsWithin_iff.mp hs] with y hy hyi hxy
      exact hy ⟨hyi, hxy.ne'⟩
    · filter_upwards [(hc i).isOpen_compl.mem_nhds hi] with y hy hyi
      exact (hy hyi).elim
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact (slope_pos_iff_of_le (le_of_lt hxy)).mp (hy i hi hxy)

theorem isMaxOn_right_of_incident_deriv_pos (hab : a ≤ b) (hcover : Icc a b ⊆ ⋃ i, s i)
    (hc : ∀ i, IsClosed (s i))
    (hd : ∀ i x, x ∈ s i → ∃ d, 0 < d ∧ HasDerivWithinAt F d (s i) x) :
    IsMaxOn F (Icc a b) b := by
  have hcont : ContinuousOn F (⋃ i, s i) := by
    refine (locallyFinite_of_finite s).continuousOn_iUnion hc fun i x hx => ?_
    obtain ⟨_, _, h⟩ := hd i x hx
    exact h.continuousWithinAt
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (hcont.mono hcover)
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact hm
  obtain ⟨y, hy, hlt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxb)).and
    (eventually_gt_of_incident_deriv_pos hc hd x)).exists
  have h : y ∈ Icc a b := ⟨hx.1.trans hy.1.le, hy.2.le⟩
  exact ((hlt (hcover h)).not_ge (isMaxOn_iff.mp hm y h)).elim

theorem monotoneOn_of_incident_deriv_nonneg (hcover : Icc a b ⊆ ⋃ i, s i)
    (hc : ∀ i, IsClosed (s i))
    (hd : ∀ i x, x ∈ s i → ∃ d, 0 ≤ d ∧ HasDerivWithinAt F d (s i) x) :
    MonotoneOn F (Icc a b) := by
  have ht (x : ℝ) : Tendsto (fun ε => F x + ε * x) (𝓝[>] 0) (𝓝 (F x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : Continuous (fun ε : ℝ => F x + ε * x) := by fun_prop
    simpa only [zero_mul, add_zero] using h.tendsto 0
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (ht x) (ht y)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hsub := (Icc_subset_Icc hx.1 hy.2).trans hcover
  have hm : IsMaxOn (fun z => F z + ε * z) (Icc x y) y := by
    refine isMaxOn_right_of_incident_deriv_pos hxy hsub hc fun i z hz => ?_
    obtain ⟨d, hd₀, hder⟩ := hd i z hz
    exact ⟨_, add_pos_of_nonneg_of_pos hd₀ (mul_pos hε one_pos),
      hder.fun_add ((hasDerivAt_id' z).const_mul ε).hasDerivWithinAt⟩
  exact isMaxOn_iff.mp hm x (left_mem_Icc.mpr hxy)

end ClosedCover

variable {σ : Bool} {γ ψ a b : ℝ}

def slideCell (σ : Bool) (γ ψ a b : ℝ) (i : Bool × Bool) : Set ℝ :=
  {θ | (θ ∈ Icc a b ∧ 0 ≤ slideX i.1 θ) ∧ BoSide i.2 (slideV i.1 σ γ ψ θ)}

theorem slideCell_cover (σ : Bool) (γ ψ a b : ℝ) :
    Icc a b ⊆ ⋃ i, slideCell σ γ ψ a b i := by
  intro θ hθ
  obtain ⟨side, hx⟩ : ∃ side, 0 ≤ slideX side θ := by
    rcases le_total (cos θ) 0 with h | h
    · exact ⟨true, by simpa [slideX, sgn] using h⟩
    · exact ⟨false, by simpa [slideX, sgn] using h⟩
  rcases le_total (slideV side σ γ ψ θ) 0 with hv | hv
  · exact mem_iUnion.mpr ⟨(side, false), ⟨hθ, hx⟩, hv⟩
  · exact mem_iUnion.mpr ⟨(side, true), ⟨hθ, hx⟩, hv⟩

theorem slideCell_closed (ha : SignedDomain σ γ ψ a) (hb : SignedDomain σ γ ψ b)
    (i : Bool × Bool) : IsClosed (slideCell σ γ ψ a b i) := by
  rcases i with ⟨side, cubic⟩
  let K := {θ | θ ∈ Icc a b ∧ 0 ≤ slideX side θ}
  have hk : IsClosed K :=
    isClosed_Icc.isClosed_le continuousOn_const (by unfold slideX; fun_prop)
  have hz : ContinuousOn (height σ γ ψ) K := fun θ hθ =>
    (height_differentiableAt (signedDomain_between ha hb hθ.1)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (slideV side σ γ ψ) K := hz.const_mul _
  cases cubic
  · exact hk.isClosed_le hv continuousOn_const
  · exact hk.isClosed_le continuousOn_const hv

theorem one_sign {S : ShootingBounds} (B : BoxBounds S) (σ : Bool) (γ ψ : ℝ) :
    MonotoneOn (potential B σ γ ψ) {θ | SignedDomain σ γ ψ θ} := by
  intro a ha b hb hab
  have hm : MonotoneOn (potential B σ γ ψ) (Icc a b) := by
    refine monotoneOn_of_incident_deriv_nonneg (slideCell_cover σ γ ψ a b)
      (slideCell_closed ha hb) fun i θ hθ => ?_
    obtain ⟨d, hd, hder⟩ := slidePiece_deriv_nonneg B
      (signedDomain_between ha hb hθ.1.1) hθ.1.2 hθ.2
    exact ⟨d, hd, hder.hasDerivWithinAt.congr
      (fun _ hy => potential_eq_piece B hy.1.2 hy.2) (potential_eq_piece B hθ.1.2 hθ.2)⟩
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

end DelaunayChains.Switches
