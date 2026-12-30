import DelaunayChains.LabelExtension.CentralClearance
import DelaunayChains.LabelExtension.OppositeArm
import DelaunayChains.LabelExtension.PeriodContacts

noncomputable section

namespace DelaunayChains.LabelExtension

open Set

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {X τ : Pt} {κ : ℝ} {P : UnitPeriod N}
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
include h hk ho

theorem opposite_power {D : Disk} (hD : D ∈ M.rightDisks P τ hk.pos)
    (ha : Disjoint D.openDisk (M.arm P τ κ)) (hX : X ∈ M.arm P τ κ) :
    0 ≤ D.power (starPt X) ∧
      (D.power (starPt X) = 0 ↔ D = M.run.disk M.run.a ∧ X = Central.apex) := by
  rcases eq_or_ne X Central.apex with rfl | hne
  · rw [Central.star_apex]
    simpa using M.right_central_power h hk ho hD (mem_insert Central.apex (Central.arc N))
  have hn : 0 ≤ D.power X := le_of_not_gt fun hl =>
    Set.disjoint_left.mp ha ((Disk.power_neg_iff ..).mp hl) hX
  have hp := hn.trans_lt (power_lt_starPt (M.right_center_signs h hk ho hD).1
    (M.arm_x_pos h hk ho hX hne))
  exact ⟨hp.le, iff_of_false hp.ne' (fun he => hne he.2)⟩

end MainRun

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ d : Pt} {κ s : ℝ} {D : Disk} {C : Set Pt}

theorem UnitPeriod.Tests.incoming_tip_pos (h : P.Tests τ) (hk : PeriodScaleBounds κ)
    {R : PositiveRun} (hr : R.Incoming N) (hs : s ∈ Icc R.a R.g) : 0 < (R.disk s).power τ := by
  have ht : τ ∈ P.forwardSites τ κ := mem_insert ..
  exact (h.later_power_pos hk (mem_insert ..)).trans_le ((h.switch_power_le_end hk hr ht).trans
    ((h.incoming_power_strictAntiOn hk hr ht).antitoneOn hs (right_mem_Icc.mpr R.ordered.le) hs.2))

namespace MainRun

inductive Generator (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) :
    Disk → Set Pt → Prop where
  | central : Generator M P τ hk unitDisk (Central.sites N)
  | main {s : ℝ} (hs : s ∈ Icc M.run.a M.run.g) :
      Generator M P τ hk (M.run.disk s) {M.run.site .short s, M.run.site .long s}
  | period {D : Disk} {C : Set Pt} (l : ℕ) (hg : P.Generator D C) :
      Generator M P τ hk (M.placeDisk (periodDisk τ hk l D)) (M.place '' (periodMap τ κ l '' C))
  | star {D : Disk} {C : Set Pt} (hg : Generator M P τ hk D C) :
      Generator M P τ hk (starDisk D) (starPt '' C)

variable (M : MainRun N)

theorem generator_of_site (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) {X : Pt}
    (hx : X ∈ M.sites P τ κ) (hr : X ≠ M.place τ) (hl : X ≠ starPt (M.place τ)) :
    ∃ D C, M.Generator P τ hk D C ∧ X ∈ C := by
  have hright {Y : Pt} (hy : Y ∈ M.arm P τ κ) (hne : Y ≠ M.place τ) :
      ∃ D C, M.Generator P τ hk D C ∧ Y ∈ C := by
    rcases hy with hy | ⟨z, hz, rfl⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hy
      refine ⟨_, _, .main hs, ?_⟩
      cases i <;> simp
    rcases hz with rfl | hz
    · exact (hne rfl).elim
    obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.mp hz
    rw [UnitPeriod.sites, ← insert_union] at hw
    rcases hw with hf | ⟨z, hu, rfl⟩
    · exact ⟨_, _, .period l .fan, mem_image_of_mem _ (mem_image_of_mem _ hf)⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hu
    refine ⟨_, _, .period l (.run hs), mem_image_of_mem _ (mem_image_of_mem _ ?_)⟩
    cases i <;> simp
  rcases hx with (hc | hx) | ⟨Y, hy, rfl⟩
  · exact ⟨_, _, .central, hc⟩
  · exact hright hx hr
  obtain ⟨D, C, hg, hc⟩ := hright hy (fun he => hl (congrArg starPt he))
  exact ⟨_, _, .star hg, mem_image_of_mem _ hc⟩

theorem placeDisk_inFrame (s : ℝ) :
    M.placeDisk ((M.run.inFrame M.origin M.scale_pos).disk s) = M.run.disk s := by
  simp only [placeDisk, place, PositiveRun.inFrame, smul_inv_smul₀ M.scale_pos.ne',
    add_comm M.origin, sub_add_cancel, mul_inv_cancel_left₀ M.scale_pos.ne']

theorem place_incoming (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    M.place '' ((M.run.inFrame M.origin M.scale_pos).sites ∪ P.forwardSites τ κ) =
      M.arm P τ κ := by
  rw [image_union, M.place_inFrame_sites, arm]

theorem reflected_contacts (hc : Clears D (M.sites P τ κ) C) :
    Clears (starDisk D) (M.sites P τ κ) (starPt '' C) := by
  have hr := hc.image starPt (B := starDisk D) zero_lt_one
    (fun X => by rw [starDisk_power, one_mul])
  rwa [M.star_sites] at hr

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
include h hk ho

theorem right_contacts_of_arm (hD : D ∈ M.rightDisks P τ hk.pos) (hc : Clears D (M.arm P τ κ) C) :
    Clears D (M.sites P τ κ) C := by
  have hsub : D.closedDisk ∩ M.sites P τ κ ⊆ M.arm P τ κ := by
    rintro X ⟨hd, (hx | hx) | ⟨Y, hy, rfl⟩⟩
    · obtain ⟨hn, he⟩ := M.right_central_power h hk ho hD hx
      have hp := (he.mp (le_antisymm ((Disk.power_nonpos_iff ..).mpr hd) hn)).2
      obtain ⟨i, hi⟩ := M.start_site hp
      exact Or.inl (mem_iUnion.mpr ⟨i, _, left_mem_Icc.mpr M.run.ordered.le, hi⟩)
    · exact hx
    · obtain ⟨hn, he⟩ := M.opposite_power h hk ho hD hc.1 hy
      rw [(he.mp (le_antisymm ((Disk.power_nonpos_iff ..).mpr hd) hn)).2, Central.star_apex]
      exact M.apex_mem_arm P τ κ
  refine ⟨Set.disjoint_left.mpr fun _ hd hx => Set.disjoint_left.mp hc.1 hd
    (hsub ⟨Metric.ball_subset_closedBall hd, hx⟩), ?_⟩
  rw [← hc.2]
  exact Subset.antisymm (fun _ hx => ⟨hx.1, hsub hx⟩) fun _ hx => ⟨hx.1, Or.inl (Or.inr hx.2)⟩

theorem main_figure_contacts (hs : s ∈ Icc M.run.a M.run.g) :
    Clears (M.run.disk s) (M.sites P τ κ) {M.run.site .short s, M.run.site .long s} := by
  apply M.right_contacts_of_arm h hk ho (M.main_mem_rightDisks P τ hk.pos hs)
  have hc := Clears.image (h.incoming_run_contacts hk M.incoming hs) M.place
    (pow_pos M.scale_pos 2) (M.placeDisk_power _)
  rwa [place_incoming, placeDisk_inFrame, image_pair, place_inFrame_site, place_inFrame_site] at hc

variable (hj : P.Joins τ d κ)
include hj

theorem period_figure_contacts (l : ℕ) (hg : P.Generator D C) :
    Clears (M.placeDisk (periodDisk τ hk.pos l D)) (M.sites P τ κ)
      (M.place '' (periodMap τ κ l '' C)) := by
  apply M.right_contacts_of_arm h hk ho (M.period_mem_rightDisks τ hk.pos l hg.mem_disks)
  have hc := (h.level_contacts hk hj M.incoming M.start.ge l hg).image M.place
    (pow_pos M.scale_pos 2) (M.placeDisk_power _)
  rwa [place_incoming] at hc

theorem generator_contacts (hg : M.Generator P τ hk.pos D C) : Clears D (M.sites P τ κ) C := by
  induction hg with
  | central => exact M.central_contacts h hk
  | main hs => exact M.main_figure_contacts h hk ho hs
  | period l hg => exact M.period_figure_contacts h hk ho hj l hg
  | star _ ih => exact M.reflected_contacts ih

theorem right_tips (hD : D ∈ M.rightDisks P τ hk.pos) :
    0 < D.power (M.place τ) ∧ 0 < D.power (starPt (M.place τ)) := by
  have hp : 0 < D.power (M.place τ) := by
    rcases hD with ⟨s, hs, rfl⟩ | hl
    · rw [← M.placeDisk_inFrame, M.placeDisk_power_pos_iff]
      exact h.incoming_tip_pos hk M.incoming hs
    obtain ⟨l, B, hB, rfl⟩ := mem_iUnion.mp hl
    rw [M.placeDisk_power_pos_iff]
    suffices hb : 0 < B.power τ by
      simpa only [periodMap_tip] using (periodDisk_power_pos_iff τ hk.pos l B τ).mpr hb
    rcases hB with rfl | ⟨s, hs, rfl⟩
    · exact h.later_power_pos hk (mem_insert ..)
    have hn := P.next_incoming hk.pos hj.short_end hj.long_end
    have hu := (periodDisk_power_pos_iff τ hk.pos 1 _ τ).mpr (h.incoming_tip_pos hk hn hs)
    rwa [periodMap_tip, P.periodDisk_next hk.pos hj.fixed] at hu
  exact ⟨hp, hp.trans (power_lt_starPt (M.right_center_signs h hk ho hD).1
    (lt_trans (by norm_num) (M.tip_bounds ho h.tip).1))⟩

theorem generator_tips (hg : M.Generator P τ hk.pos D C) :
    0 < D.power (M.place τ) ∧ 0 < D.power (starPt (M.place τ)) := by
  induction hg with
  | central =>
    rw [unitDisk_power_starPt, and_self]
    exact M.forward_power_pos h hk (mem_insert ..)
  | main hs => exact M.right_tips h hk ho hj (M.main_mem_rightDisks P τ hk.pos hs)
  | period l hg => exact M.right_tips h hk ho hj (M.period_mem_rightDisks τ hk.pos l hg.mem_disks)
  | star _ ih =>
    rw [starDisk_power, ← starPt_starPt (M.place τ), starDisk_power, starPt_starPt]
    exact ih.symm

end MainRun
end DelaunayChains.LabelExtension
