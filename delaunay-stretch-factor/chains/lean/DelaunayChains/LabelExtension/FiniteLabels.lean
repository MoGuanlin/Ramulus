import DelaunayChains.LabelExtension.CentralFan
import DelaunayChains.LabelExtension.PieceLabels
import DelaunayChains.LabelExtension.PeriodJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set

variable {N : LimitFigureBounds} {s θ κ : ℝ} {τ d X : Pt}

namespace Central

theorem continuous_point : Continuous point := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i <;> simp [point, tangent] <;> fun_prop

variable (N)

def label : PieceLabel (sites N) :=
  (PieceLabel.ofParam isCompact_Icc continuous_point.continuousOn (arc_injOn N)
    continuousOn_id).withApex (apex_notMem_arc N)

theorem label_apex : (label N).val apex = 0 := by
  unfold label
  apply PieceLabel.withApex_apex

theorem label_point (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) :
    (label N).val (point s) = s := by
  erw [label, PieceLabel.withApex_eq _ _ (mem_image_of_mem point hs)]
  exact PieceLabel.ofParam_apply _ _ _ _ hs

theorem label_star (hx : X ∈ sites N) : (label N).val (starPt X) = -(label N).val X := by
  rcases hx with rfl | ⟨s, hs, rfl⟩
  · rw [star_apex, label_apex, neg_zero]
  · rw [star_point, label_point N hs, label_point N ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩]

end Central

theorem continuous_normal : Continuous normal := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

namespace Switch

variable (N)

def arcLabel (θ : ℝ) : ℝ := θ - startAngle N - 2 * sin N.q_star

theorem arcLabel_start : arcLabel N (startAngle N) = -(2 * sin N.q_star) := by
  rw [arcLabel, sub_self, zero_sub]

theorem arcLabel_end : arcLabel N (endAngle N) = 2 * sin (N.wfun N.q_star) := by
  have hq : |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.2
  rw [abs_le, q0_center] at hq
  have hw := N.hwfun_spec N.q_star (by linarith only [hq.1])
    (by linarith only [hq.2, one_le_pi_div_two])
  unfold arcLabel endAngle startAngle
  linarith only [hw.2.2]

def entryLabel : RunSite → ℝ
  | .short => 0
  | .long => -(2 * sin N.q_star)

variable (hf : SwitchEndpoints (apex N) (normal (startAngle N)) (normal (endAngle N)))

def label : PieceLabel (insert (apex N) (arc N)) :=
  (PieceLabel.ofParam isCompact_Icc continuous_normal.continuousOn (arc_injOn N)
    (show ContinuousOn (arcLabel N) _ by unfold arcLabel; fun_prop)).withApex
      (apex_notMem_arc N hf)

theorem label_apex : (label N hf).val (apex N) = 0 := by
  unfold label
  apply PieceLabel.withApex_apex

theorem label_point (hθ : θ ∈ Icc (startAngle N) (endAngle N)) :
    (label N hf).val (normal θ) = arcLabel N θ := by
  erw [label, PieceLabel.withApex_eq _ _ (mem_image_of_mem normal hθ)]
  exact PieceLabel.ofParam_apply _ _ _ _ hθ

theorem label_entry (i : RunSite) : (label N hf).val (entry N i) = entryLabel N i := by
  cases i with
  | short => exact label_apex N hf
  | long =>
    have hle := ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le
    exact (label_point N hf (left_mem_Icc.mpr hle)).trans (arcLabel_start N)

end Switch

theorem PositiveRun.ShortLabel.along_end {R : PositiveRun} {b r : ℝ} (F : R.ShortLabel b)
    (hh : (R.disk R.g).radius * R.t R.g = r * sin N.q_star) (i : RunSite) :
    F.along i R.g = F.value R.g + r * Switch.entryLabel N i := by
  cases i <;> simp [along, Switch.entryLabel, hh]
  ring

namespace UnitPeriod

open Switch

variable (P : UnitPeriod N) (F : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))

def nativeLabel : PieceLabel (conjPt '' P.U.sites) :=
  PieceLabel.ofParam F.onSites.compact conjPt.continuous.continuousOn conjPt.injective.injOn
    F.onSites.continuousOn

theorem nativeLabel_site (i : RunSite) (hs : s ∈ Icc P.U.a P.U.g) :
    (P.nativeLabel F).val (conjPt (P.U.site i s)) = F.along i s := by
  refine Eq.trans ?_ (F.onSites_site i hs)
  unfold nativeLabel
  apply PieceLabel.ofParam_apply
  exact mem_iUnion.mpr ⟨i, s, hs, rfl⟩

theorem Joins.end_height {P : UnitPeriod N} (hj : P.Joins τ d κ) (hk : 0 < κ) :
    (P.U.disk P.U.g).radius * P.U.t P.U.g = κ * sin N.q_star := by
  have he : κ⁻¹ * (P.U.disk P.U.g).radius * P.U.t P.U.g = sin N.q_star :=
    (P.next_incoming hk hj.short_end hj.long_end).end_chord.1
  rw [mul_assoc] at he
  rw [← he, mul_inv_cancel_left₀ hk.ne']

namespace Tests

variable {P} (h : P.Tests τ)
include h

theorem fan_agree :
    EqOn (Switch.label N h.fan).val (P.nativeLabel F).val
      (insert (apex N) (arc N) ∩ conjPt '' P.U.sites) := by
  rintro _ ⟨hx, X, hr, rfl⟩
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hr
  rw [P.nativeLabel_site F i hs]
  rcases hx with he | ⟨θ, hθ, he⟩
  · obtain ⟨rfl, rfl⟩ := (P.outgoing_eq_apex_iff hs).mp he
    simp only [P.long_start, Switch.label_apex, PositiveRun.ShortLabel.along, F.start,
      P.start_chord.1, sub_self]
  · obtain ⟨rfl, rfl, rfl⟩ := (h.outgoing_eq_arc_iff hs hθ).mp he.symm
    rw [← he, Switch.label_point N h.fan hθ, arcLabel_end, PositiveRun.ShortLabel.along, F.start]

def label : PieceLabel P.sites :=
  (Switch.label N h.fan).glue (P.nativeLabel F) (h.fan_agree F) insert_union.symm

theorem label_fan : EqOn (h.label F).val (Switch.label N h.fan).val
    (insert (apex N) (arc N)) := by
  unfold label
  apply PieceLabel.glue_left

theorem label_entry (i : RunSite) : (h.label F).val (entry N i) = entryLabel N i :=
  (h.label_fan F (entry_mem_fan N i)).trans (Switch.label_entry N h.fan i)

theorem label_site (i : RunSite) (hs : s ∈ Icc P.U.a P.U.g) :
    (h.label F).val (conjPt (P.U.site i s)) = F.along i s := by
  refine Eq.trans ?_ (P.nativeLabel_site F i hs)
  unfold label
  apply PieceLabel.glue_right
  exact mem_image_of_mem _ (mem_iUnion.mpr ⟨i, s, hs, rfl⟩)

theorem label_end (hj : P.Joins τ d κ) (hk : 0 < κ) (i : RunSite) :
    (h.label F).val (conjPt (P.U.site i P.U.g)) =
      F.value P.U.g + κ * (h.label F).val (entry N i) := by
  rw [h.label_entry F, h.label_site F i (right_mem_Icc.mpr P.U.ordered.le)]
  exact F.along_end (hj.end_height hk) i

theorem label_agree_next (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
    {z w : Pt} (hz : z ∈ P.sites) (hw : w ∈ P.sites) (he : z = periodMap τ κ 1 w) :
    (h.label F).val z = F.value P.U.g + κ * (h.label F).val w := by
  obtain ⟨_, i, rfl, rfl⟩ := (h.level_eq_iff_of_lt hk hj (Nat.zero_lt_succ 0) hz hw).mp
    ((periodMap_zero τ κ z).trans he)
  exact h.label_end F hj hk.pos i

end Tests
end UnitPeriod

end DelaunayChains.LabelExtension
