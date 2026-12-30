import DelaunayChains.LabelExtension.ProductTasks
import DelaunayChains.LabelExtension.LevelSites
import DelaunayChains.LabelExtension.OppositeArm
import DelaunayChains.LabelExtension.PieceLabels

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def axialRays : Set Pt := {X | x X = 0 ∧ 1 ≤ |y X|}

namespace Central

variable (N : LimitFigureBounds)

def rightArc : Set Pt := point '' Icc 0 (2 * N.H)

theorem zero_mem_interval : (0 : ℝ) ∈ Icc (-(2 * N.H)) (2 * N.H) :=
  let h := (mul_pos zero_lt_two N.hH_root.1).le
  ⟨neg_nonpos.mpr h, h⟩

theorem rightArc_eq : rightArc N = arc N ∩ {X | 0 ≤ x X} := by
  have hx {s : ℝ} (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) : 0 ≤ x (point s) ↔ 0 ≤ s := by
    simpa only [x_point, sin_zero] using (arc_x_strictMonoOn N).le_iff_le (zero_mem_interval N) hs
  ext X
  constructor
  · rintro ⟨s, hs, rfl⟩
    have ha : s ∈ Icc (-(2 * N.H)) (2 * N.H) :=
      ⟨(zero_mem_interval N).1.trans hs.1, hs.2⟩
    exact ⟨mem_image_of_mem _ ha, (hx ha).mpr hs.1⟩
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact ⟨s, ⟨(hx hs).mp h, hs.2⟩, rfl⟩

end Central

variable {N : LimitFigureBounds}

private theorem iUnion_three_curves (Z A Y : Set Pt) :
    (⋃ i : Fin 3, ![Z, A, Y] i) = Z ∪ (A ∪ Y) := by
  ext X
  simp [Fin.exists_iff_succ]

namespace UnitPeriod

variable (P : UnitPeriod N)

def curve : Fin 3 → Set Pt :=
  ![Switch.arc N, conjPt '' (P.U.site .short '' Icc P.U.a P.U.g),
    conjPt '' (P.U.site .long '' Icc P.U.a P.U.g)]

theorem apex_mem_curve : Switch.apex N ∈ P.curve 2 :=
  ⟨_, ⟨_, left_mem_Icc.mpr P.U.ordered.le, rfl⟩, P.long_start⟩

theorem iUnion_curve : (⋃ i, P.curve i) = P.sites := by
  rw [sites, P.U.sites_eq_union, image_union, curve, iUnion_three_curves]
  exact (insert_eq_of_mem (Or.inr (Or.inr P.apex_mem_curve))).symm

end UnitPeriod

namespace MainRun

variable (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (κ : ℝ)

def rootCurve : Fin 3 → Set Pt :=
  ![Central.rightArc N, M.run.site .short '' Icc M.run.a M.run.g,
    M.run.site .long '' Icc M.run.a M.run.g]

theorem apex_mem_rootCurve : Central.apex ∈ M.rootCurve 2 :=
  ⟨_, left_mem_Icc.mpr M.run.ordered.le, M.long_start⟩

theorem iUnion_rootCurve :
    (⋃ i, M.rootCurve i) = Central.rightArc N ∪ M.run.sites := by
  rw [M.run.sites_eq_union]
  exact iUnion_three_curves _ _ _

def levelCurve (l : ℕ) (i : Fin 3) : Set Pt :=
  (M.place ∘ periodMap τ κ l) '' P.curve i

theorem iUnion_levelCurve (l : ℕ) :
    (⋃ i, M.levelCurve P τ κ l i) = M.levelSites P τ κ l := by
  rw [levelSites, ← P.iUnion_curve, image_iUnion]
  rfl

def curveSites : BoundaryCurve → Set Pt
  | (none, i) => M.rootCurve i
  | (some l, i) => M.levelCurve P τ κ l i

def rightSites : Set Pt := M.sites P τ κ ∩ {X | 0 ≤ x X}

variable {P τ κ} (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
include h hk ho

theorem rightSites_eq : M.rightSites P τ κ = Central.rightArc N ∪ M.arm P τ κ := by
  rw [rightSites, Central.rightArc_eq]
  ext X
  constructor
  · rintro ⟨(hc | ha) | ⟨Y, hy, rfl⟩, hx⟩
    · rcases hc with rfl | hc
      · exact Or.inr (M.apex_mem_arm P τ κ)
      · exact Or.inl ⟨hc, hx⟩
    · exact Or.inr ha
    · by_cases he : Y = Central.apex
      · rw [he, Central.star_apex]
        exact Or.inr (M.apex_mem_arm P τ κ)
      exact ((M.arm_x_pos h hk ho hy he).not_ge (neg_nonneg.mp hx)).elim
  · rintro (⟨hc, hx⟩ | ha)
    · exact ⟨Or.inl (Or.inl (mem_insert_of_mem _ hc)), hx⟩
    · refine ⟨Or.inl (Or.inr ha), ?_⟩
      by_cases he : X = Central.apex
      · rw [he]
        exact le_refl (0 : ℝ)
      exact (M.arm_x_pos h hk ho ha he).le

theorem rightSites_eq_curves :
    M.rightSites P τ κ = (⋃ i, M.rootCurve i) ∪ M.place '' P.forwardSites τ κ := by
  rw [M.rightSites_eq h hk ho, M.iUnion_rootCurve, union_assoc, arm]

theorem rightSites_eq_curves_tail :
    M.rightSites P τ κ = (⋃ c, M.curveSites P τ κ c) ∪ M.tailSites P τ κ := by
  rw [M.rightSites_eq_curves h hk ho, M.place_forwardSites, iUnion_prod', iUnion_option, union_assoc]
  simp only [curveSites, M.iUnion_levelCurve]

theorem curveSites_subset (c : BoundaryCurve) : M.curveSites P τ κ c ⊆ M.sites P τ κ := by
  refine Subset.trans ?_ (show M.rightSites P τ κ ⊆ M.sites P τ κ from inter_subset_left)
  rw [M.rightSites_eq_curves_tail h hk ho]
  exact (subset_iUnion _ c).trans subset_union_left

theorem sites_inter_axis :
    M.sites P τ κ ∩ {X | x X = 0} = {Central.apex, Central.point 0} := by
  refine Subset.antisymm ?_ (pair_subset_iff.mpr ⟨⟨Or.inl (Or.inl (mem_insert ..)), rfl⟩,
    ⟨Or.inl (Or.inl (mem_insert_of_mem _ (mem_image_of_mem _ (Central.zero_mem_interval N)))),
      by simp⟩⟩)
  rintro X ⟨hs, hx : x X = 0⟩
  have hr : X ∈ M.rightSites P τ κ := ⟨hs, hx.ge⟩
  rw [M.rightSites_eq h hk ho, Central.rightArc_eq] at hr
  rcases hr with ⟨⟨s, ht, rfl⟩, _⟩ | ha
  · have he := (Central.arc_x_strictMonoOn N).injOn ht (Central.zero_mem_interval N)
      (show x (Central.point s) = x (Central.point 0) by rw [hx]; simp)
    exact Or.inr (congrArg Central.point he)
  · exact Or.inl (by_contra fun hn => (M.arm_x_pos h hk ho ha hn).ne' hx)

theorem sites_inter_rays :
    M.sites P τ κ ∩ axialRays = {Central.apex, Central.point 0} := by
  rw [← M.sites_inter_axis h hk ho]
  refine Subset.antisymm (fun _ hp => ⟨hp.1, hp.2.1⟩) fun X hp => ⟨hp.1, hp.2, ?_⟩
  rw [M.sites_inter_axis h hk ho] at hp
  rcases hp with rfl | rfl
  · norm_num [Central.apex, y]
  · simp

end MainRun
end DelaunayChains.LabelExtension
