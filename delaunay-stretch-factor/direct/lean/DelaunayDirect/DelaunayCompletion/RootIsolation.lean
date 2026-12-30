module

public import DelaunayDirect.DelaunayCompletion.RootBisection
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Filter Polynomial Set Topology

variable {x : ℝ} {p : ℚ[X]}

theorem AlgebraicInput.minpoly_derivative_ne_zero (hx : IsAlgebraic ℚ x) :
    aeval x (minpoly ℚ x).derivative ≠ 0 := by
  have hd : (minpoly ℚ x).derivative ≠ 0 :=
    derivative_ne_zero.mpr (minpoly.natDegree_pos hx.isIntegral).ne'
  intro h
  exact (degree_derivative_lt (minpoly.ne_zero hx.isIntegral)).not_ge
    (minpoly.degree_le_of_ne_zero ℚ x hd h)

namespace RatInterval

variable {I : RatInterval}

theorem strict_of_derivative_ne_zero (hd : ∀ y ∈ I.carrier, aeval y p.derivative ≠ 0) :
    StrictMonoOn (fun y : ℝ => aeval y p) I.carrier ∨
    StrictAntiOn (fun y : ℝ => aeval y p) I.carrier := by
  by_cases hn : ∃ z ∈ I.carrier, aeval z p.derivative < 0
  · obtain ⟨z, hz, hneg⟩ := hn
    right
    refine strictAntiOn_of_deriv_neg (convex_Icc ..) p.continuousOn_aeval ?_
    intro y hy
    rw [p.deriv_aeval]
    by_contra! hy'
    obtain ⟨w, hw, hw'⟩ := isPreconnected_Icc.intermediate_value hz
      (interior_subset hy) p.derivative.continuousOn_aeval ⟨hneg.le, hy'⟩
    exact hd w hw hw'
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) p.continuousOn_aeval ?_
    intro y hy
    rw [p.deriv_aeval]
    have hmem : y ∈ I.carrier := interior_subset hy
    exact (hd y hmem).lt_or_gt.resolve_left fun h => hn ⟨y, hmem, h⟩

theorem Isolates.of_derivative_ne_zero (hx : x ∈ Ioo (I.lo : ℝ) I.hi)
    (hroot : aeval x p = 0) (hd : ∀ y ∈ I.carrier, aeval y p.derivative ≠ 0) :
    I.Isolates p x := by
  have hle := (hx.1.trans hx.2).le
  have hl : (I.lo : ℝ) ∈ I.carrier := left_mem_Icc.mpr hle
  have hr : (I.hi : ℝ) ∈ I.carrier := right_mem_Icc.mpr hle
  have hm : x ∈ I.carrier := Ioo_subset_Icc_self hx
  have hstrict := strict_of_derivative_ne_zero hd
  refine ⟨hx, ?_, hroot, ?_⟩
  · have hs : aeval (I.lo : ℝ) p * aeval (I.hi : ℝ) p < 0 := by
      rcases hstrict with h | h
      · exact mul_neg_of_neg_of_pos ((h hl hm hx.1).trans_eq hroot)
          (hroot.symm.trans_lt (h hm hr hx.2))
      · exact mul_neg_of_pos_of_neg (hroot.symm.trans_lt (h hl hm hx.1))
          ((h hm hr hx.2).trans_eq hroot)
    rw [aeval_rat, aeval_rat] at hs
    exact_mod_cast hs
  · intro y hy he
    have hinj : InjOn (fun z : ℝ => aeval z p) I.carrier :=
      hstrict.elim StrictMonoOn.injOn StrictAntiOn.injOn
    exact hinj (Ioo_subset_Icc_self hy) hm (he.trans hroot.symm)

theorem exists_mem_subset {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ I : RatInterval, x ∈ Ioo (I.lo : ℝ) I.hi ∧ I.carrier ⊆ s := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨l, hal, hl⟩ := exists_rat_btwn ha
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn hb
  exact ⟨⟨l, r⟩, ⟨hl, hr⟩, fun _ hy => hab ⟨hal.trans_le hy.1, hy.2.trans_lt hrb⟩⟩

theorem exists_isolates_subset (hroot : aeval x p = 0) (hd : aeval x p.derivative ≠ 0)
    {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ I : RatInterval, I.Isolates p x ∧ I.carrier ⊆ s ∧
      ∀ y ∈ I.carrier, aeval y p.derivative ≠ 0 := by
  have hn : {y : ℝ | aeval y p.derivative ≠ 0} ∈ 𝓝 x :=
    p.derivative.continuousAt_aeval.eventually_ne hd
  obtain ⟨I, hx, hsub⟩ := exists_mem_subset (inter_mem hs hn)
  have hd' : ∀ y ∈ I.carrier, aeval y p.derivative ≠ 0 := fun _ hy => (hsub hy).2
  exact ⟨I, .of_derivative_ne_zero hx hroot hd', fun _ hy => (hsub hy).1, hd'⟩

theorem eventually_isolates (hroot : aeval x p = 0) (hd : aeval x p.derivative ≠ 0)
    {J : ℕ → RatInterval} (hx : ∀ᶠ n in atTop, x ∈ Ioo ((J n).lo : ℝ) (J n).hi)
    (hl : Tendsto (fun n => ((J n).lo : ℝ)) atTop (𝓝 x))
    (hr : Tendsto (fun n => ((J n).hi : ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (J n).Isolates p x ∧ ∀ y ∈ (J n).carrier, aeval y p.derivative ≠ 0 := by
  obtain ⟨I, hI, _, hne⟩ := exists_isolates_subset hroot hd univ_mem
  filter_upwards [hx, hl.eventually_const_lt hI.mem.1, hr.eventually_lt_const hI.mem.2]
    with n hn hln hrn
  have hsub : (J n).carrier ⊆ I.carrier := Icc_subset_Icc hln.le hrn.le
  have hd' : ∀ y ∈ (J n).carrier, aeval y p.derivative ≠ 0 := fun y hy => hne y (hsub hy)
  exact ⟨.of_derivative_ne_zero hn hroot hd', hd'⟩

end RatInterval

namespace AlgebraicInput

theorem Represents.unique {a : AlgebraicInput} {y : ℝ} (hx : a.Represents x)
    (hy : a.Represents y) : y = x := by
  cases a with
  | rational q => exact (show y = q from hy).trans (show x = q from hx).symm
  | root cs I =>
    simp only [Represents] at hx hy
    exact hx.unique y hy.mem hy.root

theorem Represents.isAlgebraic {a : AlgebraicInput} (h : a.Represents x) :
    IsAlgebraic ℚ x := by
  cases a with
  | rational q =>
    rw [show x = q from h]
    exact isAlgebraic_ratCast ℚ q
  | root cs I =>
    change I.Isolates (ofCoeffList cs) x at h
    exact ⟨_, h.ne_zero, h.root⟩

theorem exists_root_minpoly (hx : IsAlgebraic ℚ x) :
    ∃ I, (root (minpoly ℚ x).coeffList.reverse I).Represents x := by
  obtain ⟨I, hI, _⟩ := RatInterval.exists_isolates_subset (minpoly.aeval ℚ x)
    (minpoly_derivative_ne_zero hx) univ_mem
  exact ⟨I, (represents_coeffList _ _ _).mpr hI⟩

theorem exists_represents_iff : (∃ a : AlgebraicInput, a.Represents x) ↔ IsAlgebraic ℚ x := by
  refine ⟨fun ⟨_, h⟩ => h.isAlgebraic, fun hx => ?_⟩
  obtain ⟨I, hI⟩ := exists_root_minpoly hx
  exact ⟨_, hI⟩

theorem exists_approximate (hx : IsAlgebraic ℚ x) :
    ∃ a : AlgebraicInput, a.Represents x ∧
      ∀ (δ : ℚ) (hδ : 0 < δ), |(a.approximate δ hδ : ℝ) - x| ≤ δ := by
  obtain ⟨a, ha⟩ := exists_represents_iff.mpr hx
  exact ⟨a, ha, fun _ hδ => ha.approximate_error hδ⟩

end AlgebraicInput
end DelaunayDirect.DelaunayCompletion
