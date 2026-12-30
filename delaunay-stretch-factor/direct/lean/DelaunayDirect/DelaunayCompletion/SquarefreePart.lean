module

public import DelaunayDirect.DelaunayCompletion.RootIsolation
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Filter Polynomial Set Topology

noncomputable def squarefreePart (p : ℚ[X]) : ℚ[X] := p / gcd p p.derivative

namespace squarefreePart

variable {p : ℚ[X]}

theorem eq_divByMonic (hp : p ≠ 0) :
    squarefreePart p = p /ₘ normalize (EuclideanDomain.gcd p p.derivative) := by
  have hg : gcd p p.derivative = normalize (EuclideanDomain.gcd p p.derivative) :=
    gcd_eq_normalize
      (EuclideanDomain.dvd_gcd (gcd_dvd_left ..) (gcd_dvd_right ..))
      (dvd_gcd (EuclideanDomain.gcd_dvd_left ..) (EuclideanDomain.gcd_dvd_right ..))
  have hn : EuclideanDomain.gcd p p.derivative ≠ 0 :=
    fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  rw [squarefreePart, hg, divByMonic_eq_div _ (monic_normalize hn)]

theorem gcd_mul (hp : p ≠ 0) : gcd p p.derivative * squarefreePart p = p :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hp) (gcd_dvd_left ..)

theorem ne_zero (hp : p ≠ 0) : squarefreePart p ≠ 0 :=
  left_div_gcd_ne_zero hp

section Multiplicities

variable {K : Type*} [Field K] [Algebra ℚ K] {x : K}

theorem map_gcd_multiplicity {q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (x : K) :
    ((gcd p q).map (algebraMap ℚ K)).rootMultiplicity x =
      min ((p.map (algebraMap ℚ K)).rootMultiplicity x)
        ((q.map (algebraMap ℚ K)).rootMultiplicity x) := by
  apply le_antisymm
  · exact le_min
      (rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero hp)
        (Polynomial.map_dvd _ (gcd_dvd_left ..)) x)
      (rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero hq)
        (Polynomial.map_dvd _ (gcd_dvd_right ..)) x)
  rw [le_rootMultiplicity_iff (map_ne_zero (gcd_ne_zero_of_left hp))]
  obtain ⟨u, v, hg⟩ := exists_gcd_eq_mul_add_mul p q
  rw [hg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
  exact dvd_add
    (dvd_mul_of_dvd_left ((le_rootMultiplicity_iff (map_ne_zero hp)).mp (min_le_left ..)) _)
    (dvd_mul_of_dvd_left ((le_rootMultiplicity_iff (map_ne_zero hq)).mp (min_le_right ..)) _)

theorem derivative_multiplicity (hx : aeval x p = 0) :
    (p.derivative.map (algebraMap ℚ K)).rootMultiplicity x =
      (p.map (algebraMap ℚ K)).rootMultiplicity x - 1 := by
  let := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rw [← derivative_map]
  exact derivative_rootMultiplicity_of_root (by rwa [IsRoot.def, eval_map_algebraMap])

theorem gcd_multiplicity (hp : p ≠ 0) (hx : aeval x p = 0) :
    ((gcd p p.derivative).map (algebraMap ℚ K)).rootMultiplicity x =
      (p.map (algebraMap ℚ K)).rootMultiplicity x - 1 := by
  have hdeg := natDegree_pos_of_aeval_root hp hx
    ((injective_iff_map_eq_zero _).mp (algebraMap ℚ K).injective)
  have hd := derivative_ne_zero.mpr hdeg.ne'
  rw [map_gcd_multiplicity hp hd, derivative_multiplicity hx, min_eq_right (Nat.sub_le ..)]

theorem multiplicity_eq_one (hp : p ≠ 0) (hx : aeval x p = 0) :
    ((squarefreePart p).map (algebraMap ℚ K)).rootMultiplicity x = 1 := by
  have hpos : 0 < (p.map (algebraMap ℚ K)).rootMultiplicity x :=
    (rootMultiplicity_pos (map_ne_zero hp)).mpr (by rwa [IsRoot.def, eval_map_algebraMap])
  have hmul := congrArg (Polynomial.map (algebraMap ℚ K)) (gcd_mul hp)
  rw [Polynomial.map_mul] at hmul
  have hadd := congrArg (rootMultiplicity x) hmul
  rw [rootMultiplicity_mul (ne_of_eq_of_ne hmul (map_ne_zero hp)), gcd_multiplicity hp hx] at hadd
  omega

theorem aeval_eq_zero_iff (hp : p ≠ 0) (x : K) :
    aeval x (squarefreePart p) = 0 ↔ aeval x p = 0 := by
  constructor
  · intro h
    rw [← gcd_mul hp, map_mul, h, mul_zero]
  · intro h
    rw [← eval_map_algebraMap, ← IsRoot.def, ← rootMultiplicity_pos (map_ne_zero (ne_zero hp)),
      multiplicity_eq_one hp h]
    exact zero_lt_one

theorem multiplicity_le_one (hp : p ≠ 0) (x : K) :
    ((squarefreePart p).map (algebraMap ℚ K)).rootMultiplicity x ≤ 1 := by
  by_cases h : aeval x p = 0
  · exact (multiplicity_eq_one hp h).le
  · rw [rootMultiplicity_eq_zero (by
      rw [IsRoot.def, eval_map_algebraMap, aeval_eq_zero_iff hp]
      exact h)]
    exact Nat.zero_le _

end Multiplicities

theorem separable (hp : p ≠ 0) : (squarefreePart p).Separable := by
  classical
  apply (nodup_aroots_iff_of_splits (ne_zero hp) (SplittingField.splits _)).mp
  rw [aroots_def, Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  exact multiplicity_le_one hp x

theorem squarefree (hp : p ≠ 0) : Squarefree (squarefreePart p) :=
  (separable hp).squarefree

theorem aeval_derivative_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (hp : p ≠ 0) (hx : aeval x p = 0) : aeval x (squarefreePart p).derivative ≠ 0 :=
  (separable hp).aeval_derivative_ne_zero ((aeval_eq_zero_iff hp x).mpr hx)

end squarefreePart

namespace RatInterval

variable {p : ℚ[X]} {x : ℝ}

theorem eventually_isolates_squarefreePart (hp : p ≠ 0) (hroot : aeval x p = 0)
    {J : ℕ → RatInterval} (hx : ∀ᶠ n in atTop, x ∈ Ioo ((J n).lo : ℝ) (J n).hi)
    (hl : Tendsto (fun n => ((J n).lo : ℝ)) atTop (𝓝 x))
    (hr : Tendsto (fun n => ((J n).hi : ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (J n).Isolates (squarefreePart p) x ∧
      ∀ y ∈ (J n).carrier, aeval y (squarefreePart p).derivative ≠ 0 :=
  eventually_isolates ((squarefreePart.aeval_eq_zero_iff hp x).mpr hroot)
    (squarefreePart.aeval_derivative_ne_zero hp hroot) hx hl hr

theorem Isolates.exists_squarefree_input {I : RatInterval} (h : I.Isolates p x) :
    ∃ J : RatInterval, J.carrier ⊆ Ioo (I.lo : ℝ) I.hi ∧
      (AlgebraicInput.root (squarefreePart p).coeffList.reverse J).Represents x ∧
      ∀ y ∈ J.carrier, aeval y (squarefreePart p).derivative ≠ 0 := by
  obtain ⟨J, hJ, hsub, hd⟩ := exists_isolates_subset
    ((squarefreePart.aeval_eq_zero_iff h.ne_zero x).mpr h.root)
    (squarefreePart.aeval_derivative_ne_zero h.ne_zero h.root)
    (Ioo_mem_nhds h.mem.1 h.mem.2)
  exact ⟨J, hsub, (AlgebraicInput.represents_coeffList _ _ _).mpr hJ, hd⟩

end RatInterval
end DelaunayDirect.DelaunayCompletion
