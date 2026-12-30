module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.Compact

public section

namespace DelaunayChains.SignedPotential

open Set Filter
open scoped Topology

variable {ι : Type*} [Finite ι] {a b : ℝ} {g : ℝ → ℝ} {P : ι → Set ℝ}

private theorem eventually_gt_on_piece {s : Set ℝ} {x : ℝ} (hs : IsClosed s)
    (hd : x ∈ s → ∃ d, HasDerivWithinAt g d s x ∧ 0 < d) :
    ∀ᶠ y in 𝓝[>] x, y ∈ s → g x < g y := by
  by_cases hx : x ∈ s
  · obtain ⟨d, hd, hp⟩ := hd hx
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp h),
      self_mem_nhdsWithin] with y hy hxy hys
    exact (slope_pos_iff_of_le (le_of_lt hxy)).mp (hy ⟨hys, ne_of_gt hxy⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hx)] with y hy hys
  exact (hy hys).elim

private theorem monotoneOn_of_piecewise_pos (hg : ContinuousOn g (Icc a b))
    (hc : ∀ i, IsClosed (Icc a b ∩ P i)) (hu : ∀ x ∈ Icc a b, ∃ i, x ∈ P i)
    (hd : ∀ i, ∀ x ∈ Icc a b ∩ P i, ∃ d, HasDerivWithinAt g d (Icc a b ∩ P i) x ∧ 0 < d) :
    MonotoneOn g (Icc a b) := by
  intro u hu' v hv huv
  have hsub := Icc_subset_Icc hu'.1 hv.2
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) (hg.mono hsub)
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact hmax (left_mem_Icc.mpr huv)
  have hnear : ∀ᶠ y in 𝓝[>] x, ∀ i, y ∈ Icc a b ∩ P i → g x < g y :=
    eventually_all.mpr fun i => eventually_gt_on_piece (hc i) (hd i x)
  obtain ⟨y, hy, hxy, hyv⟩ := (hnear.and (Ioo_mem_nhdsGT hlt)).exists
  have hy' : y ∈ Icc u v := ⟨hx.1.trans (le_of_lt hxy), le_of_lt hyv⟩
  obtain ⟨i, hi⟩ := hu y (hsub hy')
  exact ((hy i ⟨hsub hy', hi⟩).not_ge (hmax hy')).elim

theorem monotoneOn_of_piecewise_nonneg (hg : ContinuousOn g (Icc a b))
    (hc : ∀ i, IsClosed (Icc a b ∩ P i)) (hu : ∀ x ∈ Icc a b, ∃ i, x ∈ P i)
    (hd : ∀ i, ∀ x ∈ Icc a b ∩ P i, ∃ d, HasDerivWithinAt g d (Icc a b ∩ P i) x ∧ 0 ≤ d) :
    MonotoneOn g (Icc a b) := by
  have hlim (x : ℝ) : Tendsto (fun ε : ℝ => g x + ε * x) (𝓝[>] 0) (𝓝 (g x)) := by
    have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := g x)).add (he.mul_const x)
  intro u hu' v hv huv
  refine le_of_tendsto_of_tendsto (hlim u) (hlim v) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine monotoneOn_of_piecewise_pos (hg.add (continuousOn_const.mul continuousOn_id))
    hc hu ?_ hu' hv huv
  intro i x hx
  obtain ⟨d, hd, h⟩ := hd i x hx
  exact ⟨_, hd.fun_add ((hasDerivWithinAt_id x _).const_mul ε),
    add_pos_of_nonneg_of_pos h (by simpa using (show 0 < ε from hε))⟩

theorem abs_sub_le_of_piecewise_deriv_le {M : ℝ} (hg : ContinuousOn g (Icc a b))
    (hc : ∀ i, IsClosed (Icc a b ∩ P i)) (hu : ∀ x ∈ Icc a b, ∃ i, x ∈ P i)
    (hd : ∀ i, ∀ x ∈ Icc a b ∩ P i, ∃ d, HasDerivWithinAt g d (Icc a b ∩ P i) x ∧ |d| ≤ M)
    {u v : ℝ} (hul : a ≤ u) (huv : u ≤ v) (hvr : v ≤ b) :
    |g v - g u| ≤ M * (v - u) := by
  have h₁ : MonotoneOn (fun x => M * x + g x) (Icc a b) := by
    refine monotoneOn_of_piecewise_nonneg ((continuousOn_const.mul continuousOn_id).add hg)
      hc hu ?_
    intro i x hx
    obtain ⟨d, hd, h⟩ := hd i x hx
    exact ⟨_, ((hasDerivWithinAt_id x _).const_mul M).fun_add hd,
      by linarith only [(abs_le.mp h).1]⟩
  have h₂ : MonotoneOn (fun x => M * x - g x) (Icc a b) := by
    refine monotoneOn_of_piecewise_nonneg ((continuousOn_const.mul continuousOn_id).sub hg)
      hc hu ?_
    intro i x hx
    obtain ⟨d, hd, h⟩ := hd i x hx
    exact ⟨_, ((hasDerivWithinAt_id x _).const_mul M).fun_sub hd,
      by linarith only [(abs_le.mp h).2]⟩
  have hu' : u ∈ Icc a b := ⟨hul, huv.trans hvr⟩
  have hv : v ∈ Icc a b := ⟨hul.trans huv, hvr⟩
  rw [abs_le]
  exact ⟨by linarith only [h₁ hu' hv huv], by linarith only [h₂ hu' hv huv]⟩

theorem centered_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : Set (κ → ℝ)} {Q : ι → Set (κ → ℝ)} {F : (κ → ℝ) → ℝ} {m x w M : κ → ℝ}
    (hs : Convex ℝ s) (hm : m ∈ s) (hx : x ∈ s) (hw : ∀ j, |x j - m j| ≤ w j)
    (hf : ContinuousOn F s) (hc : ∀ i, IsClosed (s ∩ Q i)) (hu : ∀ y ∈ s, ∃ i, y ∈ Q i)
    (hd : ∀ i, ∀ y ∈ s ∩ Q i, ∃ D : (κ → ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt F D (s ∩ Q i) y ∧ ∀ j, |D (Pi.single j 1)| ≤ M j) :
    F m - ∑ j, w j * M j ≤ F x := by
  let l : ℝ → κ → ℝ := AffineMap.lineMap m x
  let P i := l ⁻¹' (s ∩ Q i)
  have hl : ContinuousOn l (Icc 0 1) :=
    fun _ _ => AffineMap.hasDerivAt_lineMap.continuousAt.continuousWithinAt
  have hmap : MapsTo l (Icc 0 1) s := hs.mapsTo_lineMap hm hx
  have hc' (i) : IsClosed (Icc 0 1 ∩ P i) :=
    hl.preimage_isClosed_of_isClosed isClosed_Icc (hc i)
  have hu' (t) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ i, t ∈ P i := by
    obtain ⟨i, hi⟩ := hu _ (hmap ht)
    exact ⟨i, hmap ht, hi⟩
  have hb : |(F ∘ l) 1 - (F ∘ l) 0| ≤ (∑ j, w j * M j) * (1 - 0) := by
    refine abs_sub_le_of_piecewise_deriv_le (hf.comp hl hmap) hc' hu' ?_ le_rfl zero_le_one le_rfl
    intro i t ht
    obtain ⟨D, hD, hM⟩ := hd i _ ht.2
    refine ⟨D (x - m), hD.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap
      (fun _ ht => ht.2), ?_⟩
    rw [← Finset.univ_sum_single (x - m), map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hj := Pi.single_smul' j (x j - m j) (1 : ℝ)
    rw [smul_eq_mul, mul_one] at hj
    rw [Pi.sub_apply, hj, map_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul (hw j) (hM j) (abs_nonneg _) ((abs_nonneg _).trans (hw j))
  simp only [l, Function.comp_apply, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
    sub_zero, mul_one] at hb
  linarith only [(abs_le.mp hb).1]

end DelaunayChains.SignedPotential
