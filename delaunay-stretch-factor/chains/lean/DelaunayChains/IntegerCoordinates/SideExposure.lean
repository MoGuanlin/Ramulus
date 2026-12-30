import DelaunayChains.IntegerCoordinates.ExposureLimits

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology
open scoped InnerProductSpace

variable {S : Finset Pt} {D : DelaunayTriangulation S} {α : ℝ}
  (J : hullSides S) (p q : S)

private theorem eventually_inner_lt_of_scaled {w a b : ℕ → Pt} {c : ℝ}
    (h : Tendsto (fun k => ⟪w k, a k - b k⟫_ℝ / copyTime k) atTop (𝓝 c)) (hc : c < 0) :
    ∀ᶠ k in atTop, ⟪w k, a k⟫_ℝ < ⟪w k, b k⟫_ℝ := by
  filter_upwards [h.eventually_lt_const hc] with k hk
  rwa [div_lt_iff₀ (copyTime_pos k), zero_mul, inner_sub_right, sub_neg] at hk

theorem VelocityConditions.eventually_side_lt (h : VelocityConditions D α)
    (hp : p.val ∈ J.val) (hq : q.val ∈ J.val) (hne : q ≠ p) :
    ∀ᶠ k in atTop, ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J q hq)⟫_ℝ <
      ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J p hp)⟫_ℝ := by
  have hs : sideParam S J.val q.val ≠ sideParam S J.val p.val :=
    fun he => hne (Subtype.ext ((mem_hullSides.mp J.property).sideParam_injOn hq hp he))
  exact eventually_inner_lt_of_scaled (tendsto_scaled_side_difference D α J p q hp hq)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos h.pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)))

theorem VelocityConditions.eventually_competitor_lt (h : VelocityConditions D α)
    (l : copyLabels D) (hl : l.val.1 ∈ J.val) (hne : l.val.2 ≠ .inr J.val) :
    ∀ᶠ k in atTop, ⟪exposureVector S J.val α k p.val, roundedCopy D α k l⟫_ℝ <
      ⟪exposureVector S J.val α k p.val,
        roundedCopy D α k (sideLabel D J (labelSite D l) hl)⟫_ℝ := by
  obtain ⟨hq, hj⟩ := (mem_copyLabels D).mp l.property
  apply eventually_inner_lt_of_scaled (tendsto_scaled_competitor D α J p l hl)
  rw [inner_sub_right, sub_neg]
  simpa only [inner_sub_right, sub_pos] using h.side_gap _ J.property _ hq hl _ hj hne

variable (D α)

theorem eventually_off_side_lt (hp : p.val ∈ J.val) (l : copyLabels D) (hl : l.val.1 ∉ J.val) :
    ∀ᶠ k in atTop, ⟪exposureVector S J.val α k p.val, roundedCopy D α k l⟫_ℝ <
      ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J p hp)⟫_ℝ := by
  have hn := (mem_hullSides.mp J.property).inner_normal_neg hp
    (subset_convexHull ℝ _ ((mem_copyLabels D).mp l.property).1) hl
  have hd := (tendsto_roundedCopy D α l).sub (tendsto_roundedCopy D α (sideLabel D J p hp))
  simpa only [inner_sub_right, sub_neg] using
    ((tendsto_exposureVector S J.val α p.val).inner (𝕜 := ℝ) hd).eventually_lt_const hn

variable {D α}

theorem VelocityConditions.eventually_exposure_lt (h : VelocityConditions D α)
    (hp : p.val ∈ J.val) (l : copyLabels D) (hne : l ≠ sideLabel D J p hp) :
    ∀ᶠ k in atTop, ⟪exposureVector S J.val α k p.val, roundedCopy D α k l⟫_ℝ <
      ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J p hp)⟫_ℝ := by
  by_cases hl : l.val.1 ∈ J.val
  · let q := labelSite D l
    have he (hj : l.val.2 = .inr J.val) : l = sideLabel D J q hl :=
      Subtype.ext (Prod.ext rfl hj)
    by_cases hqp : q = p
    · subst p
      exact h.eventually_competitor_lt J q l hl (fun hj => hne (he hj))
    have hlt := h.eventually_side_lt J p q hp hl hqp
    by_cases hj : l.val.2 = .inr J.val
    · rw [he hj]
      exact hlt
    filter_upwards [h.eventually_competitor_lt J p l hl hj, hlt] with k hk hk'
    exact hk.trans hk'
  exact eventually_off_side_lt D α J p hp l hl

variable (D α)

def SideExposure (k : ℕ) : Prop :=
  ∀ (J : hullSides S) (p : S) (hp : p.val ∈ J.val), ∀ z ∈ roundedSites D α k,
    z ≠ roundedCopy D α k (sideLabel D J p hp) →
      ⟪exposureVector S J.val α k p.val, z⟫_ℝ <
        ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J p hp)⟫_ℝ

variable {D α} {k : ℕ}

theorem eventually_sideExposure (h : VelocityConditions D α) :
    ∀ᶠ k in atTop, SideExposure D α k := by
  unfold SideExposure
  refine eventually_all.mpr fun J => eventually_all.mpr fun p => eventually_all.mpr fun hp => ?_
  have hall : ∀ᶠ k in atTop, ∀ l : copyLabels D, l ≠ sideLabel D J p hp →
      ⟪exposureVector S J.val α k p.val, roundedCopy D α k l⟫_ℝ <
        ⟪exposureVector S J.val α k p.val, roundedCopy D α k (sideLabel D J p hp)⟫_ℝ :=
    eventually_all.mpr fun l => eventually_imp_distrib_left.mpr (h.eventually_exposure_lt J p hp l)
  filter_upwards [hall] with k hk
  intro z hz hne
  obtain ⟨l, rfl⟩ := (mem_roundedSites D α k).mp hz
  exact hk l fun he => hne (congrArg (roundedCopy D α k) he)

theorem SideExposure.supports (h : SideExposure D α k) (hp : p.val ∈ J.val) :
    Supports (roundedSites D α k) (roundedCopy D α k (sideLabel D J p hp))
      (innerSL ℝ (exposureVector S J.val α k p.val)) := by
  apply Supports.of_sites ((mem_hullSides.mp J.property).exposure_ne_zero α k p.val)
  intro z hz'
  rcases eq_or_ne z (roundedCopy D α k (sideLabel D J p hp)) with rfl | hne
  · exact le_rfl
  exact (h J p hp z hz' hne).le

theorem SideExposure.exposed (h : SideExposure D α k) (hp : p.val ∈ J.val) :
    roundedCopy D α k (sideLabel D J p hp) ∈
      (convexHull ℝ (roundedSites D α k : Set Pt)).exposedPoints ℝ := by
  let X := (roundedSites D α k : Set Pt)
  let a := roundedCopy D α k (sideLabel D J p hp)
  let f := innerSL ℝ (exposureVector S J.val α k p.val)
  let E := f.toExposed (convexHull ℝ X)
  have he : IsExposed ℝ (convexHull ℝ X) E := ContinuousLinearMap.toExposed.isExposed
  have ha : a ∈ X := (mem_roundedSites D α k).mpr ⟨sideLabel D J p hp, rfl⟩
  have hc := subset_convexHull ℝ X ha
  have hcut : X ∩ E = {a} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ha, hc, (h.supports J p hp).2⟩, ?_⟩
    exact fun z hz => by_contra fun hn => (h J p hp z hz.1 hn).not_ge (hz.2.2 a hc)
  have heq := ChainReduction.convexHull_inter_of_isExtreme (convex_convexHull ℝ X)
    (he.convex (convex_convexHull ℝ X)) he.isExtreme (subset_convexHull ℝ X)
  rw [Set.inter_eq_right.mpr he.subset, hcut, convexHull_singleton] at heq
  exact mem_exposedPoints_iff_exposed_singleton.mpr (heq ▸ he)

theorem SideExposure.mem_hullSites (h : SideExposure D α k) (hp : p.val ∈ J.val) :
    roundedCopy D α k (sideLabel D J p hp) ∈ hullSites (roundedSites D α k) := by
  have hz := (mem_roundedSites D α k).mpr ⟨sideLabel D J p hp, rfl⟩
  exact IntegerCoordinates.mem_hullSites.mpr ⟨hz, (h.supports J p hp).frontier (subset_convexHull ℝ _ hz)⟩

theorem SideExposure.boundary_representative (h : SideExposure D α k) (hp : p.val ∈ hullSites S) :
    ∃ z : roundedSites D α k, copyProjection D α k z = p ∧
      z.val ∈ hullSites (roundedSites D α k) := by
  obtain ⟨H, hH⟩ := (incidentSides_nonempty_iff D p.property).mpr hp
  obtain ⟨hJ, hm⟩ := mem_incidentSides.mp hH
  let J : hullSides S := ⟨H, hJ⟩
  exact ⟨roundedEquiv D α k (sideLabel D J p hm), copyProjection_roundedEquiv D α k _,
    h.mem_hullSites J p hm⟩

theorem eventually_boundary_representatives (h : VelocityConditions D α) :
    ∀ᶠ k in atTop, ∀ p : S, p.val ∈ hullSites S →
      ∃ z : roundedSites D α k, copyProjection D α k z = p ∧
        z.val ∈ hullSites (roundedSites D α k) := by
  filter_upwards [eventually_sideExposure h] with k hk
  exact fun p => hk.boundary_representative p

end DelaunayChains.IntegerCoordinates
