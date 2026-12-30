import DelaunayChains.LabelExtension.FiniteLabels
import DelaunayChains.LabelExtension.PeriodLabels
import DelaunayChains.LabelExtension.FigureContacts
import DelaunayChains.LabelExtension.FigureJoins
import DelaunayChains.LabelExtension.GeneratingChords

noncomputable section

namespace DelaunayChains.LabelExtension

open Filter Set Topology

def pieceSweep (A B : ℝ → Pt) (I : Set ℝ) : Set Pt :=
  {z | ∃ s ∈ I, z ∈ segment ℝ (A s) (B s)}

theorem isCompact_pieceSweep {A B : ℝ → Pt} {I : Set ℝ} (hI : IsCompact I)
    (hA : ContinuousOn A I) (hB : ContinuousOn B I) : IsCompact (pieceSweep A B I) := by
  let f (p : ℝ × ℝ) := (1 - p.2) • A p.1 + p.2 • B p.1
  have he : pieceSweep A B I = f '' (I ×ˢ Icc 0 1) := by
    ext z
    simp only [pieceSweep, mem_ofPred_eq, segment_eq_image]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨s, hs, t, ht, rfl⟩
  rw [he]
  refine (hI.prod isCompact_Icc).image_of_continuousOn ?_
  have hp : MapsTo Prod.fst (I ×ˢ Icc (0 : ℝ) 1) I := fun _ h => h.1
  exact ((continuousOn_const.sub continuousOn_snd).smul (hA.comp continuousOn_fst hp)).add
    (continuousOn_snd.smul (hB.comp continuousOn_fst hp))

variable {N : LimitFigureBounds}

def Central.closedSweep (N : LimitFigureBounds) : Set Pt :=
  pieceSweep (fun _ => Central.apex) Central.point (Icc (-(2 * N.H)) (2 * N.H))

def PositiveRun.closedSweep (R : PositiveRun) : Set Pt :=
  pieceSweep (R.site .short) (R.site .long) (Icc R.a R.g)

def UnitPeriod.closedSweep (P : UnitPeriod N) : Set Pt :=
  pieceSweep (fun _ => Switch.apex N) normal (Icc (Switch.startAngle N) (Switch.endAngle N)) ∪
    conjPt '' P.U.closedSweep

theorem Central.isCompact_closedSweep (N : LimitFigureBounds) : IsCompact (Central.closedSweep N) :=
  isCompact_pieceSweep isCompact_Icc continuousOn_const Central.continuous_point.continuousOn

theorem PositiveRun.isCompact_closedSweep (R : PositiveRun) : IsCompact R.closedSweep :=
  isCompact_pieceSweep isCompact_Icc (R.continuousOn_site .short) (R.continuousOn_site .long)

theorem UnitPeriod.isCompact_closedSweep (P : UnitPeriod N) : IsCompact P.closedSweep :=
  (isCompact_pieceSweep isCompact_Icc continuousOn_const continuous_normal.continuousOn).union
    (P.U.isCompact_closedSweep.image conjPt.continuous)

theorem star_segment (a b : Pt) :
    starPt '' segment ℝ a b = segment ℝ (starPt a) (starPt b) :=
  image_segment ℝ starPt.toLinearMap.toAffineMap a b

theorem conj_segment (a b : Pt) :
    conjPt '' segment ℝ a b = segment ℝ (conjPt a) (conjPt b) :=
  image_segment ℝ conjPt.toLinearMap.toAffineMap a b

namespace MainRun

variable (M : MainRun N) (P : UnitPeriod N) (τ : Pt) {κ : ℝ}

def levelAffine (κ : ℝ) (l : ℕ) : Pt →ᵃ[ℝ] Pt where
  toFun := M.levelMap τ κ l
  linear := (M.scale * κ ^ l) • (conjPt ^ l).toLinearMap
  map_vadd' z v := by
    change M.levelMap τ κ l (v + z) =
      (M.scale * κ ^ l) • (conjPt ^ l) v + M.levelMap τ κ l z
    simp only [levelMap, place, periodMap, add_sub_assoc, map_add, smul_add, mul_smul]
    rw [add_left_comm (M.scale • τ), add_left_comm M.origin]

theorem levelMap_segment (κ : ℝ) (l : ℕ) (a b : Pt) :
    M.levelMap τ κ l '' segment ℝ a b =
      segment ℝ (M.levelMap τ κ l a) (M.levelMap τ κ l b) :=
  image_segment ℝ (M.levelAffine τ κ l) a b

def closedArm (κ : ℝ) : Set Pt :=
  M.run.closedSweep ∪ insert (M.place τ) (⋃ l, M.levelMap τ κ l '' P.closedSweep)

def closedSweep (κ : ℝ) : Set Pt :=
  Central.closedSweep N ∪ M.closedArm P τ κ ∪ starPt '' M.closedArm P τ κ

section Compact

variable (hk : PeriodScaleBounds κ)
include hk

theorem tendstoUniformlyOn_levelMap :
    TendstoUniformlyOn (M.levelMap τ κ) (fun _ => M.place τ) atTop P.closedSweep := by
  obtain ⟨C, hC⟩ := P.isCompact_closedSweep.isBounded.subset_closedBall τ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.pos.le hk.lt_one).mul_const (M.scale * C)
  rw [zero_mul] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with l hl z hz
  rw [dist_comm, levelMap, M.dist_place, dist_periodMap_tip hk.pos.le, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hC hz))
    M.scale_pos.le) (pow_nonneg hk.pos.le l)).trans_lt hl

theorem isCompact_closedArm : IsCompact (M.closedArm P τ κ) :=
  M.run.isCompact_closedSweep.union (isCompact_insert_iUnion_of_tendstoUniformlyOn
    P.isCompact_closedSweep
    (fun l => (M.levelAffine τ κ l).continuous_of_finiteDimensional.continuousOn)
    (M.tendstoUniformlyOn_levelMap P τ hk))

theorem isCompact_closedSweep : IsCompact (M.closedSweep P τ κ) := by
  have ha := M.isCompact_closedArm P τ hk
  exact ((Central.isCompact_closedSweep N).union ha).union (ha.image starPt.continuous)

end Compact

variable {P τ} {z : Pt}

theorem star_mem_closedSweep (hz : z ∈ M.closedSweep P τ κ) :
    starPt z ∈ M.closedSweep P τ κ := by
  rcases hz with (⟨s, hs, hz⟩ | ha) | ⟨w, hw, rfl⟩
  · refine Or.inl (Or.inl ⟨-s, ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩, ?_⟩)
    rw [← Central.star_point, ← Central.star_apex, ← star_segment]
    exact mem_image_of_mem _ hz
  · exact Or.inr (mem_image_of_mem _ ha)
  · rw [starPt_starPt]
    exact Or.inl (Or.inr hw)

theorem levelMap_mem_closedSweep (l : ℕ) (hz : z ∈ P.closedSweep) :
    M.levelMap τ κ l z ∈ M.closedSweep P τ κ :=
  Or.inl (Or.inr (Or.inr (mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, mem_image_of_mem _ hz⟩))))

theorem Chord.segment_subset_closedSweep {M : MainRun N} {hk₀ : 0 < κ} {D : Disk} {a b : Pt}
    (hc : M.Chord P τ hk₀ D a b) : segment ℝ a b ⊆ M.closedSweep P τ κ := by
  induction hc with
  | central hs => exact fun _ hz => Or.inl (Or.inl ⟨_, hs, hz⟩)
  | main hs => exact fun _ hz => Or.inl (Or.inr (Or.inl ⟨_, hs, hz⟩))
  | switch l hθ =>
    rw [← M.levelMap_segment]
    rintro _ ⟨w, hw, rfl⟩
    exact M.levelMap_mem_closedSweep l (Or.inl ⟨_, hθ, hw⟩)
  | outgoing l hs =>
    rw [← M.levelMap_segment, ← conj_segment]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact M.levelMap_mem_closedSweep l (Or.inr (mem_image_of_mem _ ⟨_, hs, hw⟩))
  | star _ ih =>
    rw [← star_segment]
    rintro _ ⟨w, hw, rfl⟩
    exact M.star_mem_closedSweep (ih hw)

theorem mem_closedSweep_iff (P : UnitPeriod N) (τ : Pt) (hk₀ : 0 < κ) :
    z ∈ M.closedSweep P τ κ ↔ z = M.place τ ∨ z = starPt (M.place τ) ∨
      ∃ D a b, M.Chord P τ hk₀ D a b ∧ z ∈ segment ℝ a b := by
  have arm {w : Pt} (hw : w ∈ M.closedArm P τ κ) :
      w = M.place τ ∨ ∃ D a b, M.Chord P τ hk₀ D a b ∧ w ∈ segment ℝ a b := by
    rcases hw with ⟨s, hs, hw⟩ | ht | hw
    · exact Or.inr ⟨_, _, _, .main hs, hw⟩
    · exact Or.inl ht
    obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.mp hw
    rcases hu with ⟨θ, hθ, hu⟩ | ⟨v, ⟨s, hs, hv⟩, rfl⟩
    · refine Or.inr ⟨_, _, _, .switch l hθ, ?_⟩
      rw [← M.levelMap_segment]
      exact mem_image_of_mem _ hu
    · refine Or.inr ⟨_, _, _, .outgoing l hs, ?_⟩
      rw [← M.levelMap_segment, ← conj_segment]
      exact mem_image_of_mem _ (mem_image_of_mem _ hv)
  constructor
  · rintro ((⟨s, hs, hz⟩ | ha) | ⟨w, hw, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, _, _, .central hs, hz⟩)
    · exact (arm ha).imp_right Or.inr
    rcases arm hw with rfl | ⟨D, a, b, hc, hw⟩
    · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ⟨_, _, _, hc.star, ?_⟩)
    rw [← star_segment]
    exact mem_image_of_mem _ hw
  · have ht : M.place τ ∈ M.closedSweep P τ κ := Or.inl (Or.inr (Or.inr (mem_insert ..)))
    rintro (rfl | rfl | ⟨D, a, b, hc, hz⟩)
    · exact ht
    · exact M.star_mem_closedSweep ht
    · exact hc.segment_subset_closedSweep hz

end MainRun
end DelaunayChains.LabelExtension
