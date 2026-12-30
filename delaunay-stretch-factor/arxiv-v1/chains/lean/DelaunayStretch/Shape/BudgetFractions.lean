module

public import DelaunayStretch.Shape.GateInsertionTilt
public import DelaunayStretch.UpperBound.SignedCircleCosts.FixedFractions

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set Side SignedCircleCosts

variable {n m : ℕ} {C D : DiskChain n} {marks : Finset (Fin (n + 1))}
  {e : Fin (n + 2) → ℝ} {l : Fin (n + 2)}

namespace DiskChain

namespace HasPureLabels

variable (h : C.HasPureLabels)
include h

theorem fractionTurns : FractionTurns C (levelSign C) :=
  (fractionTurns_iff_levelSign (levelSign_zero C) (levelSign_last C)).mpr ⟨h.1, rfl⟩

theorem abs_levelSign_le_one (l : Fin (n + 2)) : |levelSign C l| ≤ 1 := by
  cases l using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp
    | cast j => exact (abs_levelSign_le_one_iff C j).mpr (h.2 j)

theorem turn (i : Fin (n + 1)) :
    C.phiOut i - C.phiIn i =
      levelSign C i.castSucc * sin (C.thetaIn i) - levelSign C i.succ * sin (C.thetaOut i) :=
  h.fractionTurns (C.diskGates i)

theorem symmetry (σ : Symmetry) : (C.symmetry σ).HasPureLabels := by
  apply (C.symmetry σ).critical_rails_iff_pure_labels.mp
  intro i s
  simpa only [Symmetry.index_index, opposite_opposite] using
    (C.critical_symmetry_rail_iff σ (σ.index i) s.opposite).mpr (h.critical_rail _ _)

end HasPureLabels

def OutwardTurns (C : DiskChain n) (e : Fin (n + 2) → ℝ) (l : Fin (n + 2)) : Prop :=
  ∀ ⦃i : Fin (n + 1)⦄ ⦃a φ b ψ⦄, l < i.succ → DiskGates C i a φ b ψ →
    ψ - φ = e i.castSucc * sin a - e i.succ * sin b

theorem outwardTurns_iff_of_gates {a φ b ψ : Fin (n + 1) → ℝ}
    (g : ∀ i, DiskGates C i (a i) (φ i) (b i) (ψ i)) :
    C.OutwardTurns e l ↔ ∀ i : Fin (n + 1), l < i.succ →
      ψ i - φ i = e i.castSucc * sin (a i) - e i.succ * sin (b i) := by
  refine ⟨fun h i hi => h hi (g i), ?_⟩
  intro h i a' φ' b' ψ' hi g'
  exact g'.turn_iff_rail_difference.mpr ((g i).turn_iff_rail_difference.mp (h i hi))

theorem outwardTurns_zero_iff : C.OutwardTurns e 0 ↔ FractionTurns C e := by
  rw [outwardTurns_iff_of_gates C.diskGates, fractionTurns_iff_of_gates C.diskGates]
  simp

theorem outwardTurns_castSucc_iff {i : Fin (n + 1)} {a φ b ψ : ℝ}
    (g : DiskGates C i a φ b ψ) :
    C.OutwardTurns e i.castSucc ↔
      ψ - φ = e i.castSucc * sin a - e i.succ * sin b ∧ C.OutwardTurns e i.succ := by
  constructor
  · intro h
    exact ⟨h i.castSucc_lt_succ g, fun _ _ _ _ _ hj => h (i.castSucc_lt_succ.trans hj)⟩
  rintro ⟨hi, ht⟩ j a' φ' b' ψ' hj g'
  rcases (Fin.castSucc_lt_succ_iff.mp hj).eq_or_lt with rfl | hlt
  · exact g'.turn_iff_rail_difference.mpr (g.turn_iff_rail_difference.mp hi)
  · exact ht (Fin.succ_lt_succ_iff.mpr hlt) g'

theorem OutwardTurns.of_scaled_rails (ht : C.OutwardTurns e l) {r : ℝ}
    (hh : ∀ k, l ≤ k → D.h k = r * C.h k)
    (hr : ∀ i : Fin (n + 1), l < i.succ → ∀ s, D.rail i s = r * C.rail i s) :
    D.OutwardTurns e l := by
  intro i a φ b ψ hi g
  have gi := C.diskGates i
  apply g.turn_iff_rail_difference.mpr
  rw [hr i hi, hr i hi, ← mul_sub, gi.turn_iff_rail_difference.mp (ht hi gi),
    hh _ hi.le, hh _ (Fin.le_castSucc_iff.mpr hi), mul_sub, mul_left_comm 2 r,
    mul_left_comm 2 r, mul_assoc r, mul_assoc r]

theorem OutwardTurns.reflect (ht : C.OutwardTurns e l) :
    (C.symmetry .reflect).OutwardTurns (-e) l := by
  intro i a φ b ψ hi g
  have gf := g.reflect
  rw [C.symmetry_symmetry] at gf
  apply fraction_turn_reflect_iff.mp
  simp only [Pi.neg_apply, neg_neg]
  exact ht hi gf

end DiskChain

namespace SignedCircleCosts.FractionTurns

variable (ht : FractionTurns C e)
include ht

theorem outwardTurns (l : Fin (n + 2)) : C.OutwardTurns e l :=
  fun _ _ _ _ _ _ g => ht g

theorem reverse : FractionTurns (C.symmetry .reverse) (e ∘ Fin.rev) := by
  intro i a φ b ψ g
  have gr := g.reverse
  rw [C.symmetry_symmetry] at gr
  have h := ht gr
  rw [← Fin.rev_succ, ← Fin.rev_castSucc] at h
  exact fraction_turn_reverse_iff.mp h

theorem reflect : FractionTurns (C.symmetry .reflect) (-e) :=
  DiskChain.outwardTurns_zero_iff.mp (ht.outwardTurns 0).reflect

end SignedCircleCosts.FractionTurns

namespace DiskChain

theorem fractionTurns_iff_two_views (C : DiskChain n) (e : Fin (n + 2) → ℝ)
    (l : Fin (n + 2)) :
    FractionTurns C e ↔ (C.symmetry .reverse).OutwardTurns (e ∘ Fin.rev) l.rev ∧
      C.OutwardTurns e l := by
  refine ⟨fun ht => ⟨ht.reverse.outwardTurns _, ht.outwardTurns _⟩, ?_⟩
  rintro ⟨hl, hr⟩
  apply (fractionTurns_iff_outward C.diskGates l).mpr
  refine ⟨fun i hi => ?_, (outwardTurns_iff_of_gates C.diskGates).mp hr⟩
  have hi' : l.rev < i.rev.succ := by rw [← Fin.rev_castSucc, Fin.rev_lt_rev]; exact hi
  simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using
    hl hi' (C.diskGates i).reverse

namespace HasPureLabels

variable (h : C.HasPureLabels)
include h

theorem levelSign_reverse : levelSign (C.symmetry .reverse) = levelSign C ∘ Fin.rev :=
  ((fractionTurns_iff_levelSign (by simp) (by simp)).mp h.fractionTurns.reverse).2

theorem levelSign_reflect : levelSign (C.symmetry .reflect) = -levelSign C :=
  ((fractionTurns_iff_levelSign (by simp) (by simp)).mp h.fractionTurns.reflect).2

theorem fixed_fractions_iff_outward (D : DiskChain n) (l : Fin (n + 2)) :
    FractionTurns D (levelSign C) ↔
      (D.symmetry .reverse).OutwardTurns (levelSign (C.symmetry .reverse)) l.rev ∧
      D.OutwardTurns (levelSign C) l := by
  rw [h.levelSign_reverse, D.fractionTurns_iff_two_views]

theorem outwardTurns_reflect_iff (D : DiskChain n) (l : Fin (n + 2)) :
    (D.symmetry .reflect).OutwardTurns (levelSign (C.symmetry .reflect)) l ↔
      D.OutwardTurns (levelSign C) l := by
  rw [h.levelSign_reflect]
  exact ⟨fun ht => by simpa using ht.reflect, fun ht => ht.reflect⟩

end HasPureLabels

def outwardMean (C : DiskChain n) (l : Fin (n + 2)) : ℝ :=
  ∑ i : Fin (n + 1) with l < i.succ, (C.disk i).radius * C.meanRailAngle i

theorem outwardMean_castSucc (C : DiskChain n) (i : Fin (n + 1)) :
    C.outwardMean i.castSucc = (C.disk i).radius * C.meanRailAngle i + C.outwardMean i.succ := by
  have hf : (Finset.univ.filter fun k : Fin (n + 1) => i.castSucc < k.succ) =
      insert i (Finset.univ.filter fun k : Fin (n + 1) => i.succ < k.succ) := by
    ext k
    simp [le_iff_eq_or_lt, eq_comm]
  rw [outwardMean, hf, Finset.sum_insert (by simp)]
  rfl

theorem outwardMean_reflect (C : DiskChain n) (l : Fin (n + 2)) :
    (C.symmetry .reflect).outwardMean l = C.outwardMean l := by
  simp only [outwardMean, C.symmetry_radius, C.symmetry_meanRailAngle, Symmetry.reflect_index]

theorem outwardMean_reverse (C : DiskChain n) (l : Fin (n + 2)) :
    (C.symmetry .reverse).outwardMean l.rev =
      ∑ i : Fin (n + 1) with i.castSucc < l, (C.disk i).radius * C.meanRailAngle i := by
  unfold outwardMean
  refine Finset.sum_equiv Fin.revPerm ?_ ?_
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
    rw [← Fin.rev_succ]
    exact Fin.rev_lt_iff
  · intro i _
    rw [C.symmetry_radius, C.symmetry_meanRailAngle]
    rfl

theorem outwardMean_of_scaled_rails {r : ℝ}
    (hr : ∀ i : Fin (n + 1), l < i.succ → ∀ s, D.rail i s = r * C.rail i s) :
    D.outwardMean l = r * C.outwardMean l := by
  rw [outwardMean, outwardMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hr i (Finset.mem_filter.mp hi).2
  rw [← D.mean_rail_eq, ← C.mean_rail_eq, h, h, ← mul_add, mul_div_assoc]

namespace HasPureLabels

variable (h : C.HasPureLabels)
include h

theorem P_eq_outward_means_of_fixed_fractions (ht : FractionTurns D (levelSign C))
    (l : Fin (n + 2)) :
    D.P = (D.symmetry .reverse).outwardMean l.rev + D.outwardMean l := by
  rw [D.outwardMean_reverse]
  simpa only [outwardMean, meanRailAngle, sub_sub_sub_cancel_left] using
    ht.P_eq_outward_means D.diskGates (fun _ => h.abs_levelSign_le_one _) l

theorem P_eq_outward_means (l : Fin (n + 2)) :
    C.P = (C.symmetry .reverse).outwardMean l.rev + C.outwardMean l :=
  h.P_eq_outward_means_of_fixed_fractions h.fractionTurns l

end HasPureLabels

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

variable (l : Fin (n + 2))
  (hl : (D.symmetry .reverse).OutwardTurns (levelSign (C.symmetry .reverse)) l.rev)
  (hr : D.OutwardTurns (levelSign C) l)
include hl hr

theorem P_eq_of_outwardTurns :
    D.P = (D.symmetry .reverse).outwardMean l.rev + D.outwardMean l :=
  h.pure_labels.P_eq_outward_means_of_fixed_fractions
    ((h.pure_labels.fixed_fractions_iff_outward D l).mpr ⟨hl, hr⟩) l

theorem outward_comparison {kept : Finset (Fin (n + 1))} (ha : D.Admissible m kept) :
    (B_m m)⁻¹ * ((D.symmetry .reverse).outwardMean l.rev + D.outwardMean l) - D.L ≤
      (B_m m)⁻¹ * ((C.symmetry .reverse).outwardMean l.rev + C.outwardMean l) - C.L := by
  rw [← h.P_eq_of_outwardTurns l hl hr, ← h.pure_labels.P_eq_outward_means l]
  exact h.inv_mul_P_sub_le ha

end IsBudgetMaximizer
end DiskChain
end DelaunayStretch
