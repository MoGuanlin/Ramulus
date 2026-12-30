import DelaunayChains.LimitFigure.PlacedSpeeds
import DelaunayChains.LimitFigure.PlacedDisks

namespace DelaunayChains.LimitFigure

open Set Filter
open scoped Topology

noncomputable section

theorem isometry_siteStar : Isometry siteStar := by
  apply Isometry.of_dist_eq
  intro s t
  simp only [Prod.dist_eq, siteStar, dist_pointStar, dist_neg_neg]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

def figureSites : Set (ℂ × ℝ) :=
  (centralFan fig).sites ∪ (p.armSites ∪ siteStar '' p.armSites)

def Sigma : Set Pt := (fun s : ℂ × ℝ => toPt s.1) '' p.figureSites

theorem isCompact_MSites : IsCompact p.MSites :=
  (isCompact_Icc.image_of_continuousOn p.isRun_M.short_speed.continuous_site).union
    (isCompact_Icc.image_of_continuousOn p.isRun_M.long_speed.continuous_site)

theorem isCompact_USites : IsCompact p.USites :=
  (isCompact_Icc.image_of_continuousOn p.isRun_U.short_speed.conjugate.continuous_site).union
    (isCompact_Icc.image_of_continuousOn p.isRun_U.long_speed.conjugate.continuous_site)

theorem isCompact_periodSites : IsCompact p.periodSites :=
  p.switchFan.isCompact_sites.union p.isCompact_USites

theorem continuous_placeSite (l : ℕ) : Continuous (p.placeSite l) :=
  (LipschitzWith.of_dist_le' (fun s t => (p.dist_placeSite l s t).le)).continuous

theorem isCompact_levelSites (l : ℕ) : IsCompact (p.levelSites l) :=
  p.isCompact_periodSites.image (p.continuous_placeSite l)

theorem tendstoUniformlyOn_placeSite :
    TendstoUniformlyOn p.placeSite (fun _ => (p.T, p.L)) atTop p.periodSites := by
  obtain ⟨B, hB⟩ := p.isCompact_periodSites.isBounded.subset_closedBall (p.τ, p.Linf)
  have ht := p.tendsto_scale.mul_const B
  rw [zero_mul] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with l hl s hs
  rw [dist_comm, ← p.placeSite_tip l, p.dist_placeSite]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hB hs))
    (p.scale_pos l).le) hl

theorem isCompact_periodsWithTip : IsCompact p.periodsWithTip := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  by_cases h : ∃ n, ∃ᶠ i in atTop, x i ∈ accumulate p.levelSites n
  · obtain ⟨n, hn⟩ := h
    obtain ⟨a, ha, hsub⟩ := (isCompact_accumulate p.isCompact_levelSites n).tendsto_subseq' hn
    exact ⟨a, mem_insert_of_mem _ (accumulate_subset_iUnion n ha), hsub⟩
  · refine ⟨(p.T, p.L), mem_insert _ _, id, strictMono_id, ?_⟩
    change Tendsto x atTop (𝓝 (p.T, p.L))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp p.tendstoUniformlyOn_placeSite ε hε)
    filter_upwards [not_frequently.mp (not_exists.mp h n)] with i hi
    rcases hx i with ht | hlevels
    · rwa [ht, dist_self]
    obtain ⟨l, hl⟩ := mem_iUnion.mp hlevels
    have hnl : n < l := lt_of_not_ge fun hle => hi (mem_accumulate.mpr ⟨l, hle, hl⟩)
    obtain ⟨s, hs, he⟩ := hl
    rw [← he, dist_comm]
    exact hn l hnl.le s hs

theorem closure_levelSites : closure (⋃ l, p.levelSites l) = p.periodsWithTip := by
  refine Subset.antisymm (closure_minimal (subset_insert _ _) p.isCompact_periodsWithTip.isClosed)
    (insert_subset ?_ subset_closure)
  apply mem_closure_of_tendsto (p.tendsto_placeSite (p.E, 0))
  exact Eventually.of_forall fun l =>
    mem_iUnion.mpr ⟨l, mem_image_of_mem _ (Or.inl (mem_insert _ _))⟩

theorem isCompact_armSites : IsCompact p.armSites :=
  p.isCompact_MSites.union p.isCompact_periodsWithTip

theorem isCompact_figureSites : IsCompact p.figureSites :=
  (centralFan fig).isCompact_sites.union
    (p.isCompact_armSites.union (p.isCompact_armSites.image isometry_siteStar.continuous))

theorem isCompact_Sigma : IsCompact p.Sigma :=
  p.isCompact_figureSites.image (toPt.continuous.comp continuous_fst)

theorem figure_reflection : siteStar '' p.figureSites = p.figureSites := by
  rw [figureSites, image_union, central_reflection, image_union, image_image]
  simp only [siteStar_siteStar, image_id']
  rw [union_comm p.armSites]

@[simp] theorem siteStar_mem_figureSites_iff (s : ℂ × ℝ) :
    siteStar s ∈ p.figureSites ↔ s ∈ p.figureSites := by
  rw [← mem_image_iff_of_inverse (f := siteStar) siteStar_siteStar siteStar_siteStar,
    p.figure_reflection]

theorem mem_figureSites_iff {s : ℂ × ℝ} :
    s ∈ p.figureSites ↔
      s ∈ (centralFan fig).sites ∨ s ∈ p.armSites ∨ siteStar s ∈ p.armSites := by
  rw [figureSites, mem_union, mem_union, mem_image_iff_of_inverse siteStar_siteStar siteStar_siteStar]

theorem mem_armSites_iff {s : ℂ × ℝ} :
    s ∈ p.armSites ↔ s ∈ p.MSites ∨ s = (p.T, p.L) ∨ ∃ l, s ∈ p.levelSites l := by
  rw [armSites, mem_union, periodsWithTip, mem_insert_iff, mem_iUnion]

theorem armSites_subset : p.armSites ⊆ p.figureSites :=
  fun _ hs => Or.inr (Or.inl hs)

theorem levelSites_subset (l : ℕ) : p.levelSites l ⊆ p.figureSites :=
  fun _ hs => p.armSites_subset (p.mem_armSites_iff.mpr (Or.inr (Or.inr ⟨l, hs⟩)))

theorem central_spoke_sites {s : ℝ} (hs : s ∈ Icc (-(2 * fig.H)) (2 * fig.H)) :
    (Qf, 0) ∈ p.figureSites ∧ (Zf s, s) ∈ p.figureSites := by
  obtain ⟨ha, hb⟩ := (centralFan fig).spoke_sites hs
  exact ⟨Or.inl ha, Or.inl hb⟩

theorem M_chord_sites {x : ℝ} (hx : x ∈ Icc (-fig.H) p.g) :
    (p.M.A x, p.M.FA x) ∈ p.figureSites ∧ (p.M.Y x, p.M.FY x) ∈ p.figureSites :=
  ⟨p.armSites_subset (.inl (.inl ⟨x, hx, rfl⟩)), p.armSites_subset (.inl (.inr ⟨x, hx, rfl⟩))⟩

theorem placedSwitch_spoke_sites (l : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    p.placeSite l (p.E, 0) ∈ p.figureSites ∧
    p.placeSite l (unitDir θ, p.switchLabel θ) ∈ p.figureSites := by
  obtain ⟨ha, hb⟩ := p.switchFan.spoke_sites hθ
  exact ⟨p.levelSites_subset l (mem_image_of_mem _ (.inl ha)),
    p.levelSites_subset l (mem_image_of_mem _ (.inl hb))⟩

theorem placedU_chord_sites (l : ℕ) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.placeSite l (p.AU x, p.U.FA x) ∈ p.figureSites ∧
    p.placeSite l (p.YU x, p.U.FY x) ∈ p.figureSites :=
  ⟨p.levelSites_subset l (mem_image_of_mem _ (.inr (.inl ⟨x, hx, rfl⟩))),
    p.levelSites_subset l (mem_image_of_mem _ (.inr (.inr ⟨x, hx, rfl⟩)))⟩

theorem tip_mem_figureSites : (p.T, p.L) ∈ p.figureSites :=
  p.armSites_subset (.inr (mem_insert _ _))

theorem tipStar_mem_figureSites : (pointStar p.T, -p.L) ∈ p.figureSites :=
  (p.siteStar_mem_figureSites_iff _).mpr p.tip_mem_figureSites

theorem site_mem_Sigma {z : ℂ} {b : ℝ} (hs : (z, b) ∈ p.figureSites) : toPt z ∈ p.Sigma :=
  ⟨(z, b), hs, rfl⟩

theorem mem_Sigma_iff {a : Pt} : a ∈ p.Sigma ↔ ∃ b, (toPt.symm a, b) ∈ p.figureSites := by
  constructor
  · rintro ⟨⟨z, b⟩, hs, rfl⟩
    exact ⟨b, by simpa only [toPt.symm_apply_apply] using hs⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, toPt.apply_symm_apply a⟩

theorem Sigma_reflection : mapPt pointStar '' p.Sigma = p.Sigma := by
  calc
    _ = (fun s : ℂ × ℝ => toPt s.1) '' (siteStar '' p.figureSites) := by
      simp only [Sigma, image_image, mapPt_toPt, siteStar]
    _ = _ := by rw [p.figure_reflection, Sigma]

theorem tip_mem_Sigma : toPt p.T ∈ p.Sigma := p.site_mem_Sigma p.tip_mem_figureSites

theorem tipStar_mem_Sigma : toPt (pointStar p.T) ∈ p.Sigma :=
  p.site_mem_Sigma p.tipStar_mem_figureSites

end RunTemplates

end

end DelaunayChains.LimitFigure
