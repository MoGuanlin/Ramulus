import DelaunayChains.LabelExtension.FigureJoins
import DelaunayChains.LabelExtension.PeriodLabels

noncomputable section

namespace DelaunayChains.LabelExtension.MainRun

open Real Set

variable {N : LimitFigureBounds}

section

variable {s κ : ℝ} {τ : Pt} (M : MainRun N) (F : M.run.ShortLabel (2 * N.H))

theorem central_agree :
    EqOn (Central.label N).val F.onSites.val (Central.sites N ∩ M.run.sites) := by
  rintro _ ⟨hx, hr⟩
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hr
  rw [F.onSites_site i hs]
  rcases hx with he | ⟨t, ht, he⟩
  · obtain ⟨rfl, rfl⟩ := (M.main_eq_apex_iff hs).mp he
    simp only [M.long_start, Central.label_apex, PositiveRun.ShortLabel.along, F.start,
      M.start_height, sub_self]
  · obtain ⟨rfl, rfl, rfl⟩ := (M.main_eq_arc_iff hs ht).mp he.symm
    rw [← he, Central.label_point N ht, PositiveRun.ShortLabel.along, F.start]

def rootLabel : PieceLabel (Central.sites N ∪ M.run.sites) :=
  (Central.label N).glue F.onSites (M.central_agree F) rfl

theorem rootLabel_central : EqOn (M.rootLabel F).val (Central.label N).val (Central.sites N) := by
  unfold rootLabel
  apply PieceLabel.glue_left

theorem rootLabel_site (i : RunSite) (hs : s ∈ Icc M.run.a M.run.g) :
    (M.rootLabel F).val (M.run.site i s) = F.along i s := by
  refine Eq.trans ?_ (F.onSites_site i hs)
  unfold rootLabel
  apply PieceLabel.glue_right
  exact mem_iUnion.mpr ⟨i, s, hs, rfl⟩

theorem rootLabel_end (i : RunSite) :
    (M.rootLabel F).val (M.run.site i M.run.g) =
      F.value M.run.g + M.scale * Switch.entryLabel N i := by
  rw [M.rootLabel_site F i (right_mem_Icc.mpr M.run.ordered.le)]
  apply F.along_end
  rw [scale, div_mul_cancel₀ _ (Switch.sin_q_pos N).ne']

theorem rootLabel_agree (M : MainRun N) (F : M.run.ShortLabel (2 * N.H))
    {P : UnitPeriod N} (h : P.Tests τ) (hk : PeriodScaleBounds κ)
    (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) {z : Pt} (hz : z ∈ P.sites)
    (hx : M.place z ∈ Central.sites N ∪ M.run.sites) :
    (M.rootLabel F).val (M.place z) = F.value M.run.g + M.scale * (h.label G).val z := by
  have hf : z ∈ P.forwardSites τ κ := by rw [UnitPeriod.forwardSites_eq]; exact Or.inl hz
  rcases hx with hc | hm
  · exact ((M.forward_power_pos h hk hf).ne' (Central.power_eq_zero N hc)).elim
  obtain ⟨i, s, hs, he⟩ := mem_iUnion.mp hm
  obtain ⟨rfl, rfl⟩ := (M.main_eq_forward_iff h hk i hs hf).mp he
  rw [← he, M.rootLabel_end, h.label_entry]

end

section

variable (M : MainRun N) {P : UnitPeriod N} {τ d X z : Pt} {κ s : ℝ}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)

theorem continuous_place : Continuous M.place := by
  unfold place
  fun_prop

def tipLabel (κ : ℝ) : ℝ := F.value M.run.g + M.scale * P.tipLabel G κ

theorem tip_mem_sites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) : M.place τ ∈ M.sites P τ κ :=
  Or.inl (Or.inr (Or.inr (mem_image_of_mem _ (mem_insert ..))))

def placedLabel : PieceLabel (M.place '' P.forwardSites τ κ) :=
  PieceLabel.ofParam (f := fun z => F.value M.run.g + M.scale * (h.forwardLabel G hk hj).val z)
    (h.forwardLabel G hk hj).compact M.continuous_place.continuousOn M.place_injective.injOn
    (continuousOn_const.add (continuousOn_const.mul (h.forwardLabel G hk hj).continuousOn))

theorem placedLabel_place (hz : z ∈ P.forwardSites τ κ) :
    (M.placedLabel F G h hk hj).val (M.place z) =
      F.value M.run.g + M.scale * (h.forwardLabel G hk hj).val z :=
  PieceLabel.ofParam_apply _ _ _ _ hz

theorem placedLabel_agree :
    EqOn (M.rootLabel F).val (M.placedLabel F G h hk hj).val
      ((Central.sites N ∪ M.run.sites) ∩ M.place '' P.forwardSites τ κ) := by
  rintro _ ⟨hx, z, hz, rfl⟩
  have hu : z ∈ P.sites := by
    rcases hx with hc | hm
    · exact ((M.forward_power_pos h hk hz).ne' (Central.power_eq_zero N hc)).elim
    rw [UnitPeriod.forwardSites_eq] at hz
    exact hz.resolve_right fun hl =>
      Set.disjoint_left.mp (M.main_disjoint_laterSites h hk) hm (mem_image_of_mem _ hl)
  rw [M.placedLabel_place F G h hk hj hz, h.forwardLabel_unit G hk hj hu]
  exact M.rootLabel_agree F h hk G hu hx

def rightLabel : PieceLabel (Central.sites N ∪ M.arm P τ κ) :=
  (M.rootLabel F).glue (M.placedLabel F G h hk hj) (M.placedLabel_agree F G h hk hj)
    (union_assoc ..).symm

theorem rightLabel_root :
    EqOn (M.rightLabel F G h hk hj).val (M.rootLabel F).val (Central.sites N ∪ M.run.sites) := by
  unfold rightLabel
  apply PieceLabel.glue_left

theorem rightLabel_central :
    EqOn (M.rightLabel F G h hk hj).val (Central.label N).val (Central.sites N) :=
  ((M.rightLabel_root F G h hk hj).mono subset_union_left).trans (M.rootLabel_central F)

def reflectedLabel : PieceLabel (starPt '' M.arm P τ κ) :=
  PieceLabel.ofParam (F.onSites.compact.union (M.placedLabel F G h hk hj).compact)
    starPt.continuous.continuousOn starPt.injective.injOn
    (((M.rightLabel F G h hk hj).continuousOn.mono subset_union_right).neg)

theorem reflectedLabel_star (hx : X ∈ M.arm P τ κ) :
    (M.reflectedLabel F G h hk hj).val (starPt X) = -(M.rightLabel F G h hk hj).val X :=
  PieceLabel.ofParam_apply _ _ _ _ hx

variable (ho : PlacementBounds M.origin M.scale)

include ho in
theorem reflectedLabel_agree :
    EqOn (M.rightLabel F G h hk hj).val (M.reflectedLabel F G h hk hj).val
      ((Central.sites N ∪ M.arm P τ κ) ∩ starPt '' M.arm P τ κ) := by
  rintro _ ⟨hx, X, hX, rfl⟩
  have hs : starPt X ∈ Central.sites N := by
    rcases hx with hc | ha
    · exact hc
    rw [((M.arm_eq_star_iff h hk ho ha hX).mp rfl).1]
    exact mem_insert ..
  have hc : X ∈ Central.sites N := by
    simpa only [starPt_starPt] using Central.star_mem N hs
  rw [M.reflectedLabel_star F G h hk hj hX, M.rightLabel_central F G h hk hj hs,
    M.rightLabel_central F G h hk hj hc, Central.label_star N hc]

def label : PieceLabel (M.sites P τ κ) :=
  (M.rightLabel F G h hk hj).glue (M.reflectedLabel F G h hk hj)
    (M.reflectedLabel_agree F G h hk hj ho) rfl

theorem label_right :
    EqOn (M.label F G h hk hj ho).val (M.rightLabel F G h hk hj).val
      (Central.sites N ∪ M.arm P τ κ) := by
  unfold label
  apply PieceLabel.glue_left

theorem label_central :
    EqOn (M.label F G h hk hj ho).val (Central.label N).val (Central.sites N) :=
  ((M.label_right F G h hk hj ho).mono subset_union_left).trans (M.rightLabel_central F G h hk hj)

theorem label_main (i : RunSite) (hs : s ∈ Icc M.run.a M.run.g) :
    (M.label F G h hk hj ho).val (M.run.site i s) = F.along i s := by
  have hx : M.run.site i s ∈ M.run.sites := mem_iUnion.mpr ⟨i, s, hs, rfl⟩
  rw [M.label_right F G h hk hj ho (Or.inr (Or.inl hx)), M.rightLabel_root F G h hk hj (Or.inr hx),
    M.rootLabel_site F i hs]

theorem label_place (hz : z ∈ P.forwardSites τ κ) :
    (M.label F G h hk hj ho).val (M.place z) =
      F.value M.run.g + M.scale * (h.forwardLabel G hk hj).val z := by
  have hx := mem_image_of_mem M.place hz
  rw [M.label_right F G h hk hj ho (Or.inr (Or.inr hx)), ← M.placedLabel_place F G h hk hj hz]
  unfold rightLabel
  exact PieceLabel.glue_right _ _ _ _ hx

theorem label_level (l : ℕ) (hz : z ∈ P.sites) :
    (M.label F G h hk hj ho).val (M.place (periodMap τ κ l z)) =
      M.tipLabel F G κ + M.scale * κ ^ l * ((h.label G).val z - P.tipLabel G κ) := by
  have hf : periodMap τ κ l z ∈ P.forwardSites τ κ :=
    mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, mem_image_of_mem _ hz⟩)
  rw [M.label_place F G h hk hj ho hf, h.forwardLabel_level G hk hj l hz, periodLabel,
    tipLabel, mul_add, ← add_assoc, mul_assoc]

theorem label_star_arm (hx : X ∈ M.arm P τ κ) :
    (M.label F G h hk hj ho).val (starPt X) = -(M.label F G h hk hj ho).val X := by
  rw [M.label_right F G h hk hj ho (Or.inr hx), ← M.reflectedLabel_star F G h hk hj hx]
  unfold label
  exact PieceLabel.glue_right _ _ _ _ (mem_image_of_mem starPt hx)

theorem label_star (hx : X ∈ M.sites P τ κ) :
    (M.label F G h hk hj ho).val (starPt X) = -(M.label F G h hk hj ho).val X := by
  rcases hx with (hc | ha) | ⟨Y, hy, rfl⟩
  · rw [M.label_central F G h hk hj ho (Central.star_mem N hc), M.label_central F G h hk hj ho hc,
      Central.label_star N hc]
  · exact M.label_star_arm F G h hk hj ho ha
  · rw [starPt_starPt, M.label_star_arm F G h hk hj ho hy, neg_neg]

theorem label_tip : (M.label F G h hk hj ho).val (M.place τ) = M.tipLabel F G κ := by
  rw [M.label_place F G h hk hj ho (mem_insert ..), h.forwardLabel_tip G hk hj, tipLabel]

theorem label_tips :
    (M.label F G h hk hj ho).val (M.place τ) -
      (M.label F G h hk hj ho).val (starPt (M.place τ)) = 2 * M.tipLabel F G κ := by
  rw [M.label_star F G h hk hj ho (M.tip_mem_sites P τ κ), M.label_tip, sub_neg_eq_add, two_mul]

end

variable (M : MainRun N) {P : UnitPeriod N} {τ : Pt} {κ : ℝ} {d : Pt}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
  (ho : PlacementBounds M.origin M.scale)

def boundaryLabel : Pt → ℝ := (M.sites P τ κ).indicator (M.label F G h hk hj ho).val

theorem boundaryLabel_sites :
    EqOn (M.boundaryLabel F G h hk hj ho) (M.label F G h hk hj ho).val (M.sites P τ κ) :=
  fun _ hx => indicator_of_mem hx _

end DelaunayChains.LabelExtension.MainRun
