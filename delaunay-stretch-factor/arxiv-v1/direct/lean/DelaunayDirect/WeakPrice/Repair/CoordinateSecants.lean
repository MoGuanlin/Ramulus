module

public import DelaunayDirect.WeakPrice.Repair.Reflection
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Filter Real Set
open scoped Topology

theorem sub_le_of_finite_closed_cover {ι : Type*} [Finite ι] {S : ι → Set ℝ}
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ x ∈ Icc a b, ∃ i, x ∈ S i) (heq : ∀ i, EqOn f (g i) (S i))
    (hd : ∀ i, ∀ x ∈ Ico a b, x ∈ S i → ∃ d ≤ C, HasDerivAt (g i) d x) :
    f b - f a ≤ C * (b - a) := by
  let B := fun x => f a + C * (x - a)
  have hB (x : ℝ) : HasDerivAt B C x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul C).const_add (f a)
  rw [sub_le_iff_le_add']
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := fun _ => C)
    hf (by simp [B]) (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
  intro x hx r hr
  have hright : ∀ᶠ y in 𝓝[>] x, ∃ i, y ∈ S i := by
    filter_upwards [Icc_mem_nhdsGT_of_mem hx] using hcover
  obtain ⟨i, hi⟩ := frequently_exists.mp hright.frequently
  have hxi : x ∈ S i :=
    (hclosed i).mem_of_frequently_of_tendsto hi (tendsto_id'.mpr nhdsWithin_le_nhds)
  obtain ⟨d, hC, hd⟩ := hd i x hx hxi
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hlt : ∀ᶠ y in 𝓝[>] x, slope (g i) x y < r := hlim (Iio_mem_nhds (hC.trans_lt hr))
  refine (hi.and_eventually hlt).mono ?_
  rintro y ⟨hy, hs⟩
  rwa [slope_def_field, heq i hy, heq i hxi, ← slope_def_field]

variable {l : Level} {R : Rounding l} {F : Nodal l} {V : ℝ}

theorem Feasible.repairedH_line_secant (hF : Feasible R F V) {γ : ℝ → Triple}
    {a b lo hi : ℝ} (hγ : Continuous γ) (hm : MapsTo γ (Icc a b) centeredBox)
    (hd : ∀ (p : FullPiece l) t, γ t ∈ p.region →
      ∃ d ∈ Icc lo hi, HasDerivAt (onTriple (p.formula F V) ∘ γ) d t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    onTriple (repairedH F V) (γ y) - onTriple (repairedH F V) (γ x) ∈
      Icc (lo * (y - x)) (hi * (y - x)) := by
  let S (p : FullPiece l) := γ ⁻¹' p.region
  let g (p : FullPiece l) := onTriple (p.formula F V) ∘ γ
  let f := onTriple (repairedH F V) ∘ γ
  have hbox := hm.mono_left (Icc_subset_Icc hx.1 hy.2)
  have hf : ContinuousOn f (Icc x y) := hF.continuousOn_repairedH.comp hγ.continuousOn hbox
  have hc (p : FullPiece l) : IsClosed (S p) := p.isClosed_region.preimage hγ
  have hcov (t : ℝ) (ht : t ∈ Icc x y) : ∃ p, t ∈ S p :=
    FullPiece.exists_mem_region l (hbox ht)
  have he (p : FullPiece l) : EqOn f (g p) (S p) := fun _ ht => p.eqOn_formula hF ht
  change f y - f x ∈ _
  constructor
  · rw [← neg_le_neg_iff, neg_sub', ← neg_mul]
    refine sub_le_of_finite_closed_cover (g := fun p t => -g p t) hxy hf.neg hc hcov
      (fun p _ ht => congrArg Neg.neg (he p ht)) ?_
    intro p t _ ht
    obtain ⟨d, hd', h⟩ := hd p t ht
    exact ⟨-d, neg_le_neg hd'.1, h.fun_neg⟩
  · refine sub_le_of_finite_closed_cover hxy hf hc hcov he ?_
    intro p t _ ht
    obtain ⟨d, hd', h⟩ := hd p t ht
    exact ⟨d, hd'.2, h⟩

private theorem abs_sub_le_of_ordered (f : ℝ → ℝ) {s : Set ℝ} {x y K : ℝ}
    (hx : x ∈ s) (hy : y ∈ s)
    (h : ∀ {u v}, u ∈ s → v ∈ s → u ≤ v → |f v - f u| ≤ K * (v - u)) :
    |f x - f y| ≤ K * |x - y| := by
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h hy hx hxy
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h hx hy hxy

namespace Feasible

variable {A A' k k' r r' : ℝ}

theorem repairedH_angle_of_le (hF : Feasible R F V) (hk : k ∈ Icc (-1) 1)
    (hr : r ∈ Icc (-1) 1) (ha : A ∈ Icc 0 π) (ha' : A' ∈ Icc 0 π) (haa' : A ≤ A') :
    repairedH F V A' k r - repairedH F V A k r ∈ Icc (-(2 * l.B * (A' - A))) 0 := by
  have hs := hF.repairedH_line_secant (γ := fun a => (a, k, r)) (lo := -(2 * l.B)) (hi := 0)
    (by fun_prop) (fun _ ht => ⟨ht, hk, hr⟩) (fun p t hp =>
      ⟨_, ⟨(abs_le.mp (p.abs_d₁_formula_le_two_mul_B hF hp)).1, (p.formula_tests hF hp).2.1⟩,
        (p.hasJet_formula F V hp).first⟩) ha ha' haa'
  simpa only [onTriple, neg_mul, zero_mul] using hs

theorem antitoneOn_repairedH_angle (hF : Feasible R F V) (hk : k ∈ Icc (-1) 1)
    (hr : r ∈ Icc (-1) 1) : AntitoneOn (fun a => repairedH F V a k r) (Icc 0 π) :=
  fun _ ha _ ha' haa' => sub_nonpos.mp (hF.repairedH_angle_of_le hk hr ha ha' haa').2

theorem repairedH_angle (hF : Feasible R F V) (hk : k ∈ Icc (-1) 1)
    (hr : r ∈ Icc (-1) 1) (ha : A ∈ Icc 0 π) (ha' : A' ∈ Icc 0 π) :
    |repairedH F V A k r - repairedH F V A' k r| ≤ 2 * l.B * |A - A'| := by
  refine abs_sub_le_of_ordered (fun a => repairedH F V a k r) ha ha' ?_
  intro u v hu hv huv
  obtain ⟨hlo, hhi⟩ := hF.repairedH_angle_of_le hk hr hu hv huv
  exact abs_le.mpr ⟨hlo, hhi.trans (mul_nonneg (mul_pos two_pos l.B_pos).le (sub_nonneg.mpr huv))⟩

theorem repairedH_label (hF : Feasible R F V) (ha : A ∈ Icc 0 π)
    (hr : r ∈ Icc (-1) 1) (hk : k ∈ Icc (-1) 1) (hk' : k' ∈ Icc (-1) 1) :
    |repairedH F V A k r - repairedH F V A k' r| ≤ |k - k'| := by
  rw [← one_mul |k - k'|]
  refine abs_sub_le_of_ordered (fun t => repairedH F V A t r) hk hk' ?_
  intro u v hu hv huv
  have hs := hF.repairedH_line_secant (γ := fun t => (A, t, r)) (lo := -1) (hi := 1)
    (by fun_prop) (fun _ ht => ⟨ha, ht, hr⟩) (fun p t hp =>
      ⟨_, abs_le.mp (p.formula_tests hF hp).1, (p.hasJet_formula F V hp).second⟩) hu hv huv
  simpa only [onTriple, neg_mul, mem_Icc, ← abs_le] using hs

theorem repairedH_position (hF : Feasible R F V) (ha : A ∈ Icc 0 π)
    (hk : k ∈ Icc (-1) 1) (hr : r ∈ Icc (-1) 1) (hr' : r' ∈ Icc (-1) 1) :
    |repairedH F V A k r - repairedH F V A k r'| ≤ (V + 3 * l.ε) * |r - r'| := by
  refine abs_sub_le_of_ordered (repairedH F V A k) hr hr' ?_
  intro u v hu hv huv
  have hs := hF.repairedH_line_secant (γ := fun t => (A, k, t))
    (lo := -(V + 3 * l.ε)) (hi := V + 3 * l.ε)
    (by fun_prop) (fun _ ht => ⟨ha, hk, ht⟩) (fun p t hp =>
      ⟨_, abs_le.mp (p.formula_tests hF hp).2.2.1, (p.hasJet_formula F V hp).third⟩) hu hv huv
  simpa only [onTriple, neg_mul, mem_Icc, ← abs_le] using hs

theorem dist_repairedH_le (hF : Feasible R F V) {X Y : Triple}
    (hX : X ∈ centeredBox) (hY : Y ∈ centeredBox) :
    dist (onTriple (repairedH F V) X) (onTriple (repairedH F V) Y) ≤
      2 * l.B * dist X.1 Y.1 + dist X.2.1 Y.2.1 + (V + 3 * l.ε) * dist X.2.2 Y.2.2 := by
  have ha := hF.repairedH_angle hX.2.1 hX.2.2 hX.1 hY.1
  have hk := hF.repairedH_label hY.1 hX.2.2 hX.2.1 hY.2.1
  have hr := hF.repairedH_position hY.1 hY.2.1 hX.2.2 hY.2.2
  rw [← Real.dist_eq, ← Real.dist_eq] at ha hk hr
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ha hk) hr)

theorem lipschitzOnWith_repairedH (hF : Feasible R F V) :
    LipschitzOnWith (2 * l.B + 1 + (V + 3 * l.ε)).toNNReal (onTriple (repairedH F V))
      centeredBox := by
  refine LipschitzOnWith.of_dist_le' fun X hX Y hY => (hF.dist_repairedH_le hX hY).trans ?_
  conv_rhs => rw [add_mul, add_mul, one_mul]
  have hp : 0 ≤ V + 3 * l.ε := by linarith only [hF.price.1, l.ε_pos]
  have ht : dist X.2 Y.2 ≤ dist X Y := le_max_right _ _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (mul_pos two_pos l.B_pos).le) ((le_max_left _ _).trans ht))
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hp)

end Feasible

end DelaunayDirect.WeakPrice.Repair
