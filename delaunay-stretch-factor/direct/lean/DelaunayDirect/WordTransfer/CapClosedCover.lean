module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

public section

namespace DelaunayDirect.WordTransfer.Cap

open Filter Set
open scoped Topology

variable {ι : Type*} [Finite ι]

theorem monotoneOn_of_closed_cover {l r : ℝ} {q : ℝ → ℝ}
    (hc : ContinuousOn q (Icc l r)) (Z : ι → Set ℝ) (g : ι → ℝ → ℝ)
    (hZ : ∀ j, IsClosed (Z j)) (hcover : ∀ x ∈ Icc l r, ∃ j, x ∈ Z j)
    (hpiece : ∀ j, ∀ x ∈ Icc l r, x ∈ Z j →
      g j x = q x ∧ ∃ d, HasDerivAt (g j) d x ∧ 0 ≤ d) :
    MonotoneOn q (Icc l r) := by
  intro a ha b hb hab
  have sub := Icc_subset_Icc ha.1 hb.2
  have tilted (ε : ℝ) (hε : 0 < ε) : q a + ε * a ≤ q b + ε * b := by
    have hcont : ContinuousOn (fun t => q t + ε * t) (Icc a b) :=
      (hc.mono sub).add (continuousOn_const.mul continuousOn_id)
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
    suffices m = b by
      subst m
      exact hmax (left_mem_Icc.mpr hab)
    by_contra hne
    have right : ∀ᶠ t in 𝓝[>] m, t ∈ Ioc m b := Ioc_mem_nhdsGT (lt_of_le_of_ne hm.2 hne)
    have within (t : ℝ) (ht : t ∈ Ioc m b) : t ∈ Icc a b := ⟨hm.1.trans ht.1.le, ht.2⟩
    have visits : ∃ᶠ t in 𝓝[>] m, ∃ j, t ∈ Z j :=
      (right.mono fun t ht => hcover t (sub (within t ht))).frequently
    obtain ⟨j, hj⟩ := frequently_exists.mp visits
    have hmj := (hZ j).mem_of_frequently_of_tendsto (f := id) hj
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨he, d, hd, hd0⟩ := hpiece j m (sub hm) hmj
    have htilt := hd.fun_add ((hasDerivAt_id' m).const_mul ε)
    have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp htilt).2
    have hpos := hslope.eventually (lt_mem_nhds (add_pos_of_nonneg_of_pos hd0
      (mul_pos hε one_pos)))
    obtain ⟨t, htj, ht, hs⟩ := (hj.and_eventually (right.and hpos)).exists
    have ht' := within t ht
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr ht.1), sub_pos,
      he, (hpiece j t (sub ht') htj).1] at hs
    exact hs.not_ge (hmax ht')
  have lim (x : ℝ) : Tendsto (fun ε => q x + ε * x) (𝓝[>] (0 : ℝ)) (𝓝 (q x)) := by
    have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (he.mul_const x).const_add (q x)
  exact le_of_tendsto_of_tendsto (lim a) (lim b) (eventually_mem_nhdsWithin.mono tilted)

end DelaunayDirect.WordTransfer.Cap
