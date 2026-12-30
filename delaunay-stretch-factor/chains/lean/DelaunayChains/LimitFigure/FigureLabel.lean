import DelaunayChains.LimitFigure.FigureSites

namespace DelaunayChains.LimitFigure.RunTemplates

open Set

noncomputable section

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

open Classical in
def F (a : Pt) : ℝ :=
  if ha : a ∈ p.Sigma then (p.mem_Sigma_iff.mp ha).choose else 0

theorem F_mem_figureSites {a : Pt} (ha : a ∈ p.Sigma) :
    (toPt.symm a, p.F a) ∈ p.figureSites := by
  rw [F, dite_eq_left ha]
  exact (p.mem_Sigma_iff.mp ha).choose_spec

theorem F_eq_zero_of_notMem {a : Pt} (ha : a ∉ p.Sigma) : p.F a = 0 := by
  rw [F, dite_eq_right ha]

theorem mapPt_pointStar_mem_Sigma_iff (a : Pt) :
    mapPt pointStar a ∈ p.Sigma ↔ a ∈ p.Sigma := by
  have inv : Function.Involutive (mapPt pointStar) := by
    intro b
    simp [mapPt]
  rw [← mem_image_iff_of_inverse inv inv, p.Sigma_reflection]

def siteProjection (s : p.figureSites) : p.Sigma :=
  ⟨toPt s.val.1, s.val, s.property, rfl⟩

theorem isQuotientMap_siteProjection : Topology.IsQuotientMap p.siteProjection := by
  let : CompactSpace p.figureSites := isCompact_iff_compactSpace.mp p.isCompact_figureSites
  apply Topology.IsQuotientMap.of_surjective_continuous
  · rintro ⟨_, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  · exact (toPt.continuous.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _

section Consistent

variable (hinj : InjOn Prod.fst p.figureSites)
include hinj

theorem F_site {z : ℂ} {b : ℝ} (hs : (z, b) ∈ p.figureSites) : p.F (toPt z) = b := by
  have h := p.F_mem_figureSites (p.site_mem_Sigma hs)
  exact congrArg Prod.snd (hinj h hs (toPt.symm_apply_apply z))

theorem mem_figureSites_iff_F {z : ℂ} {b : ℝ} :
    (z, b) ∈ p.figureSites ↔ toPt z ∈ p.Sigma ∧ p.F (toPt z) = b := by
  refine ⟨fun h => ⟨p.site_mem_Sigma h, p.F_site hinj h⟩, ?_⟩
  rintro ⟨hz, rfl⟩
  simpa only [toPt.symm_apply_apply] using p.F_mem_figureSites hz

theorem continuousOn_F : ContinuousOn p.F p.Sigma := by
  rw [continuousOn_iff_continuous_domRestrict, p.isQuotientMap_siteProjection.continuous_iff]
  have hc : Continuous (fun s : p.figureSites => s.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  apply hc.congr
  rintro ⟨⟨z, b⟩, hs⟩
  exact (p.F_site hinj hs).symm

theorem F_reflection (a : Pt) : p.F (mapPt pointStar a) = -p.F a := by
  by_cases ha : a ∈ p.Sigma
  · exact p.F_site hinj ((p.siteStar_mem_figureSites_iff _).mpr (p.F_mem_figureSites ha))
  · rw [p.F_eq_zero_of_notMem ha,
      p.F_eq_zero_of_notMem (mt (p.mapPt_pointStar_mem_Sigma_iff a).mp ha), neg_zero]

theorem F_tip : p.F (toPt p.T) = p.L := p.F_site hinj p.tip_mem_figureSites

theorem F_tipStar : p.F (toPt (pointStar p.T)) = -p.L :=
  p.F_site hinj p.tipStar_mem_figureSites

theorem F_sub_tips : p.F (toPt p.T) - p.F (toPt (pointStar p.T)) = 2 * p.L := by
  rw [p.F_tip hinj, p.F_tipStar hinj, sub_neg_eq_add, two_mul]

theorem F_place (l : ℕ) {s : ℂ × ℝ} (hs : s ∈ p.periodSites) :
    p.F (toPt (p.place l s.1)) = p.L + p.scale l * (s.2 - p.Linf) := by
  rw [← p.placeLabel_eq]
  exact p.F_site hinj (p.levelSites_subset l (mem_image_of_mem _ hs))

theorem F_central {s : ℝ} (hs : s ∈ Icc (-(2 * fig.H)) (2 * fig.H)) :
    p.F (toPt Qf) = 0 ∧ p.F (toPt (Zf s)) = s :=
  ⟨p.F_site hinj (p.central_spoke_sites hs).1, p.F_site hinj (p.central_spoke_sites hs).2⟩

theorem F_M {x : ℝ} (hx : x ∈ Icc (-fig.H) p.g) :
    p.F (toPt (p.M.A x)) = p.M.FA x ∧ p.F (toPt (p.M.Y x)) = p.M.FY x :=
  ⟨p.F_site hinj (p.M_chord_sites hx).1, p.F_site hinj (p.M_chord_sites hx).2⟩

theorem F_placedSwitch (l : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    p.F (toPt (p.place l p.E)) = p.placeLabel l 0 ∧
    p.F (toPt (p.place l (unitDir θ))) = p.placeLabel l (p.switchLabel θ) :=
  ⟨p.F_site hinj (p.placedSwitch_spoke_sites l hθ).1,
    p.F_site hinj (p.placedSwitch_spoke_sites l hθ).2⟩

theorem F_placedU (l : ℕ) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.F (toPt (p.place l (p.AU x))) = p.placeLabel l (p.U.FA x) ∧
    p.F (toPt (p.place l (p.YU x))) = p.placeLabel l (p.U.FY x) :=
  ⟨p.F_site hinj (p.placedU_chord_sites l hx).1,
    p.F_site hinj (p.placedU_chord_sites l hx).2⟩

theorem F_M_chord {x : ℝ} (hx : x ∈ Icc (-fig.H) p.g) :
    |p.F (toPt (p.M.A x)) - p.F (toPt (p.M.Y x))| =
      dist (toPt (p.M.A x)) (toPt (p.M.Y x)) := by
  obtain ⟨hA, hY⟩ := p.F_M hinj hx
  obtain ⟨hd, hF⟩ := p.isRun_M.chord_label hx
  rw [hA, hY, toPt.dist_map, hd, hF]

theorem F_placedU_chord (l : ℕ) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    |p.F (toPt (p.place l (p.AU x))) - p.F (toPt (p.place l (p.YU x)))| =
      dist (toPt (p.place l (p.AU x))) (toPt (p.place l (p.YU x))) := by
  obtain ⟨hA, hY⟩ := p.F_placedU hinj l hx
  obtain ⟨hd, hF⟩ := p.placedU_chord_label l hx
  rw [hA, hY, toPt.dist_map, hd, hF]

end Consistent

inductive GeneratingChord (p : RunTemplates fig) : Disk → Pt → Pt → Prop where
  | central {s : ℝ} (hs : s ∈ Icc (-(2 * fig.H)) (2 * fig.H)) :
      GeneratingChord p fanDisk (toPt Qf) (toPt (Zf s))
  | initial {x : ℝ} (hx : x ∈ Icc (-fig.H) p.g) :
      GeneratingChord p (p.MDisk hx) (toPt (p.M.A x)) (toPt (p.M.Y x))
  | switch (l : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
      GeneratingChord p (p.switchDisk l) (toPt (p.place l p.E)) (toPt (p.place l (unitDir θ)))
  | periodic (l : ℕ) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
      GeneratingChord p (p.placedUDisk l hx) (toPt (p.place l (p.AU x))) (toPt (p.place l (p.YU x)))
  | reflected {D : Disk} {a b : Pt} (h : GeneratingChord p D a b) :
      GeneratingChord p (diskStar D) (mapPt pointStar a) (mapPt pointStar b)

namespace GeneratingChord

variable {p : RunTemplates fig} {D : Disk} {a b : Pt} (h : p.GeneratingChord D a b)
include h

theorem labeled_sites :
    ∃ s ∈ p.figureSites, ∃ t ∈ p.figureSites,
      toPt s.1 = a ∧ toPt t.1 = b ∧ IsLabeledChord D s t := by
  induction h with
  | central hs =>
    obtain ⟨hu, hv⟩ := p.central_spoke_sites hs
    exact ⟨_, hu, _, hv, rfl, rfl, (centralFan fig).spoke_chord hs⟩
  | initial hx =>
    obtain ⟨hu, hv⟩ := p.M_chord_sites hx
    exact ⟨_, hu, _, hv, rfl, rfl, p.M_chord hx⟩
  | switch l hθ =>
    obtain ⟨hu, hv⟩ := p.placedSwitch_spoke_sites l hθ
    exact ⟨_, hu, _, hv, rfl, rfl, p.placedSwitch_spoke l hθ⟩
  | periodic l hx =>
    obtain ⟨hu, hv⟩ := p.placedU_chord_sites l hx
    exact ⟨_, hu, _, hv, rfl, rfl, p.placedU_chord l hx⟩
  | reflected _ ih =>
    obtain ⟨s, hs, t, ht, rfl, rfl, hc⟩ := ih
    rw [mapPt_toPt, mapPt_toPt]
    exact ⟨siteStar s, (p.siteStar_mem_figureSites_iff s).mpr hs,
      siteStar t, (p.siteStar_mem_figureSites_iff t).mpr ht, rfl, rfl, hc.reflected⟩

theorem mem_Sigma : a ∈ p.Sigma ∧ b ∈ p.Sigma := by
  obtain ⟨s, hs, t, ht, rfl, rfl, _⟩ := h.labeled_sites
  exact ⟨p.site_mem_Sigma hs, p.site_mem_Sigma ht⟩

theorem F_le (hinj : InjOn Prod.fst p.figureSites) : |p.F a - p.F b| ≤ dist a b := by
  obtain ⟨⟨z, u⟩, hz, ⟨w, v⟩, hw, rfl, rfl, hc⟩ := h.labeled_sites
  rw [p.F_site hinj hz, p.F_site hinj hw]
  exact hc.label_le

end GeneratingChord

end

end DelaunayChains.LimitFigure.RunTemplates
