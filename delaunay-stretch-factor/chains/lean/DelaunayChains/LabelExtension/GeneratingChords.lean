import DelaunayChains.LabelExtension.OpenChord
import DelaunayChains.LabelExtension.FigureContacts
import DelaunayChains.LabelExtension.FigureJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open Set

theorem Clears.emptyChord {D : Disk} {S C : Set Pt} {a b : Pt} (hc : Clears D S C)
    (hne : a ≠ b) (hab : {a, b} ⊆ C) : EmptyChord S D a b := by
  have mem {z : Pt} (hz : z ∈ C) : z ∈ S ∩ D.circle :=
    ⟨(show z ∈ D.closedDisk ∩ S from hc.2.symm ▸ hz).2, hc.on_circle hz⟩
  obtain ⟨ha, hb⟩ := pair_subset_iff.mp hab
  exact ⟨hne, mem ha, mem hb, hc.1⟩

namespace MainRun

variable {N : LimitFigureBounds} {κ : ℝ} {τ d : Pt}

def levelMap (M : MainRun N) (τ : Pt) (κ : ℝ) (l : ℕ) (z : Pt) : Pt :=
  M.place (periodMap τ κ l z)

theorem levelMap_injective (M : MainRun N) (τ : Pt) (hk : 0 < κ) (l : ℕ) :
    Function.Injective (M.levelMap τ κ l) :=
  M.place_injective.comp (periodMap_injective hk τ l)

def switchDisk (M : MainRun N) (τ : Pt) (hk : 0 < κ) (l : ℕ) : Disk :=
  M.placeDisk (periodDisk τ hk l unitDisk)

inductive Chord (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) :
    Disk → Pt → Pt → Prop where
  | central {s : ℝ} (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) :
      Chord M P τ hk unitDisk Central.apex (Central.point s)
  | main {s : ℝ} (hs : s ∈ Icc M.run.a M.run.g) :
      Chord M P τ hk (M.run.disk s) (M.run.site .short s) (M.run.site .long s)
  | switch (l : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (Switch.startAngle N) (Switch.endAngle N)) :
      Chord M P τ hk (M.switchDisk τ hk l)
        (M.levelMap τ κ l (Switch.apex N)) (M.levelMap τ κ l (normal θ))
  | outgoing (l : ℕ) {s : ℝ} (hs : s ∈ Icc P.U.a P.U.g) :
      Chord M P τ hk (M.placeDisk (periodDisk τ hk l (conjDisk (P.U.disk s))))
        (M.levelMap τ κ l (conjPt (P.U.site .short s)))
        (M.levelMap τ κ l (conjPt (P.U.site .long s)))
  | star {D : Disk} {a b : Pt} (hc : Chord M P τ hk D a b) :
      Chord M P τ hk (starDisk D) (starPt a) (starPt b)

def sweptRegion (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) : Set Pt :=
  {z | ∃ D a b, M.Chord P τ hk D a b ∧ z ∈ openSegment ℝ a b}

variable {M : MainRun N} {P : UnitPeriod N} {hk₀ : 0 < κ} {D B : Disk} {C : Set Pt}
  {a b u v z : Pt}

theorem Chord.subset_sweptRegion (hc : M.Chord P τ hk₀ D a b) :
    openSegment ℝ a b ⊆ M.sweptRegion P τ hk₀ :=
  fun _ hz => ⟨D, a, b, hc, hz⟩

theorem star_mem_sweptRegion (hz : z ∈ M.sweptRegion P τ hk₀) :
    starPt z ∈ M.sweptRegion P τ hk₀ := by
  obtain ⟨D, a, b, hc, s, t, hs, ht, hst, rfl⟩ := hz
  exact hc.star.subset_sweptRegion ⟨s, t, hs, ht, hst, by rw [map_add, map_smul, map_smul]⟩

theorem openSegment_eq_of_pair_eq (he : ({a, b} : Set Pt) = {u, v}) :
    openSegment ℝ a b = openSegment ℝ u v := by
  rcases pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ℝ _ _

theorem openSegment_main_start (M : MainRun N) :
    openSegment ℝ (M.run.site .short M.run.a) (M.run.site .long M.run.a) =
      openSegment ℝ Central.apex (Central.endpoint N) := by
  rw [M.short_start, M.long_start, openSegment_symm]

theorem openSegment_main_end (M : MainRun N) (τ : Pt) (κ : ℝ) :
    openSegment ℝ (M.run.site .short M.run.g) (M.run.site .long M.run.g) =
      openSegment ℝ (M.levelMap τ κ 0 (Switch.apex N))
        (M.levelMap τ κ 0 (normal (Switch.startAngle N))) := by
  simp only [M.short_end, M.long_end, levelMap, periodMap_zero]

theorem openSegment_outgoing_start (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (κ : ℝ) (l : ℕ) :
    openSegment ℝ (M.levelMap τ κ l (conjPt (P.U.site .short P.U.a)))
        (M.levelMap τ κ l (conjPt (P.U.site .long P.U.a))) =
      openSegment ℝ (M.levelMap τ κ l (Switch.apex N))
        (M.levelMap τ κ l (normal (Switch.endAngle N))) := by
  rw [P.short_start, P.long_start, openSegment_symm]

theorem openSegment_outgoing_end (M : MainRun N) (hj : P.Joins τ d κ) (l : ℕ) :
    openSegment ℝ (M.levelMap τ κ l (conjPt (P.U.site .short P.U.g)))
        (M.levelMap τ κ l (conjPt (P.U.site .long P.U.g))) =
      openSegment ℝ (M.levelMap τ κ (l + 1) (Switch.apex N))
        (M.levelMap τ κ (l + 1) (normal (Switch.startAngle N))) := by
  have hA := hj.periodMap_one_entry .short
  have hY := hj.periodMap_one_entry .long
  simp only [Switch.entry] at hA hY
  simp only [levelMap, periodMap_add τ κ l 1, hA, hY]

theorem Generator.chord_through (hg : M.Generator P τ hk₀ D C) (hz : z ∈ C) :
    ∃ a b, M.Chord P τ hk₀ D a b ∧ z ∈ ({a, b} : Set Pt) := by
  induction hg generalizing z with
  | central =>
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨s, hs, _⟩ := Central.endpoint_mem_arc N
      exact ⟨_, _, .central hs, mem_insert ..⟩
    · exact ⟨_, _, .central hs, by simp⟩
  | main hs => exact ⟨_, _, .main hs, hz⟩
  | period l hg =>
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    cases hg with
    | fan =>
      rcases hw with rfl | ⟨θ, hθ, rfl⟩
      · obtain ⟨θ, hθ, _⟩ := Switch.end_mem_arc N
        exact ⟨_, _, .switch l hθ, mem_insert ..⟩
      · exact ⟨_, _, .switch l hθ, by simp [levelMap]⟩
    | run hs =>
      refine ⟨_, _, .outgoing l hs, ?_⟩
      rw [← image_pair]
      exact mem_image_of_mem _ hw
  | star _ ih =>
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨a, b, hc, hmem⟩ := ih hw
    exact ⟨_, _, hc.star, image_pair starPt a b ▸ mem_image_of_mem starPt hmem⟩

theorem Generator.exists_chord (hg : M.Generator P τ hk₀ D C) :
    ∃ a b, M.Chord P τ hk₀ D a b := by
  have hC : C.Nonempty := by
    induction hg with
    | central | main => exact ⟨_, mem_insert ..⟩
    | period l hg =>
      apply image_nonempty.mpr
      apply image_nonempty.mpr
      cases hg <;> exact ⟨_, mem_insert ..⟩
    | star _ ih => exact ih.image _
  obtain ⟨z, hz⟩ := hC
  obtain ⟨a, b, hc, _⟩ := hg.chord_through hz
  exact ⟨a, b, hc⟩

theorem Chord.ne (hc : M.Chord P τ hk₀ D a b) (h : P.Tests τ) : a ≠ b := by
  have run_ne (R : PositiveRun) {s : ℝ} (hs : s ∈ Icc R.a R.g) :
      R.site .short s ≠ R.site .long s :=
    fun he => Set.disjoint_left.mp R.disjoint_site_images ⟨s, hs, he⟩ ⟨s, hs, rfl⟩
  induction hc with
  | central hs => exact fun he => Central.apex_notMem_arc N ⟨_, hs, he.symm⟩
  | main hs => exact run_ne M.run hs
  | switch l hθ =>
    exact (M.levelMap_injective τ hk₀ l).ne fun he =>
      Switch.apex_notMem_arc N h.fan ⟨_, hθ, he.symm⟩
  | outgoing l hs =>
    exact (M.levelMap_injective τ hk₀ l).ne (conjPt.injective.ne (run_ne P.U hs))
  | star _ ih => exact starPt.injective.ne ih

inductive FanApex (M : MainRun N) (τ : Pt) (hk : 0 < κ) : Disk → Pt → Prop where
  | central : FanApex M τ hk unitDisk Central.apex
  | right (l : ℕ) : FanApex M τ hk (M.switchDisk τ hk l) (M.levelMap τ κ l (Switch.apex N))
  | left (l : ℕ) : FanApex M τ hk (starDisk (M.switchDisk τ hk l))
      (starPt (M.levelMap τ κ l (Switch.apex N)))

theorem FanApex.star (hf : M.FanApex τ hk₀ D a) : M.FanApex τ hk₀ (starDisk D) (starPt a) := by
  cases hf with
  | central =>
    rw [Central.star_apex, show starDisk unitDisk = unitDisk by simp [starDisk, unitDisk]]
    exact .central
  | right l => exact .left l
  | left l =>
    rw [starPt_starPt, show ∀ B, starDisk (starDisk B) = B by simp [starDisk]]
    exact .right l

theorem Chord.description (hc : M.Chord P τ hk₀ D a b) :
    ∃ C, M.Generator P τ hk₀ D C ∧ {a, b} ⊆ C ∧ (C = {a, b} ∨ M.FanApex τ hk₀ D a) := by
  induction hc with
  | central hs =>
    exact ⟨_, .central, pair_subset (mem_insert ..) (mem_insert_of_mem _ ⟨_, hs, rfl⟩),
      Or.inr .central⟩
  | main hs => exact ⟨_, .main hs, Subset.rfl, Or.inl rfl⟩
  | switch l hθ =>
    refine ⟨_, .period l .fan, ?_, Or.inr (.right l)⟩
    exact pair_subset (mem_image_of_mem _ (mem_image_of_mem _ (mem_insert ..)))
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_insert_of_mem _ ⟨_, hθ, rfl⟩)))
  | outgoing l hs =>
    refine ⟨_, .period l (.run hs), ?_⟩
    rw [image_pair, image_pair]
    exact ⟨Subset.rfl, Or.inl rfl⟩
  | star _ ih =>
    obtain ⟨C, hg, hsub, he | hf⟩ := ih
    · refine ⟨_, .star hg, ?_⟩
      rw [he, image_pair]
      exact ⟨Subset.rfl, Or.inl rfl⟩
    · refine ⟨_, .star hg, ?_, Or.inr hf.star⟩
      rw [← image_pair]
      exact image_mono hsub

theorem switchDisk_radius_injective (M : MainRun N) (τ : Pt) (hk : PeriodScaleBounds κ) :
    Function.Injective (fun l => (M.switchDisk τ hk.pos l).radius) := by
  intro l m he
  change M.scale * (κ ^ l * 1) = M.scale * (κ ^ m * 1) at he
  rw [mul_one, mul_one, mul_right_inj' M.scale_pos.ne'] at he
  exact pow_right_injective₀ hk.pos hk.lt_one.ne he

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
include h hk ho

theorem FanApex.eq_of_disk_eq (hf : M.FanApex τ hk.pos D a) (hg : M.FanApex τ hk.pos B u)
    (he : D = B) : a = u := by
  have pos (l : ℕ) : 0 < x (M.switchDisk τ hk.pos l).center :=
    (M.right_center_signs h hk ho (M.period_mem_rightDisks τ hk.pos l P.unitDisk_mem_disks)).1
  have neg (l : ℕ) : x (starDisk (M.switchDisk τ hk.pos l)).center < 0 :=
    neg_lt_zero.mpr (pos l)
  have hx := congrArg (fun A : Disk => x A.center) he
  have hr := congrArg Disk.radius he
  cases hf with
  | central =>
    cases hg with
    | central => rfl
    | right m => exact ((pos m).ne hx).elim
    | left m => exact ((neg m).ne' hx).elim
  | right l =>
    cases hg with
    | central => exact ((pos l).ne' hx).elim
    | right m => rw [show l = m from M.switchDisk_radius_injective τ hk hr]
    | left m => exact (((neg m).trans (pos l)).ne' hx).elim
  | left l =>
    cases hg with
    | central => exact ((neg l).ne hx).elim
    | right m => exact (((neg l).trans (pos m)).ne hx).elim
    | left m => rw [show l = m from M.switchDisk_radius_injective τ hk hr]

variable (hj : P.Joins τ d κ)
include hj

theorem Chord.emptyChord (hc : M.Chord P τ hk.pos D a b) :
    EmptyChord (M.sites P τ κ) D a b := by
  obtain ⟨C, hg, hsub, _⟩ := hc.description
  exact (M.generator_contacts h hk ho hj hg).emptyChord (hc.ne h) hsub

theorem sweptRegion_disjoint_sites : Disjoint (M.sweptRegion P τ hk.pos) (M.sites P τ κ) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨D, a, b, hc, hz⟩
  exact (hc.emptyChord h hk ho hj).disjoint_sites.notMem_of_mem_left hz

theorem Chord.common_endpoint (hc : M.Chord P τ hk.pos D a b) (hc' : M.Chord P τ hk.pos D u v) :
    (({a, b} : Set Pt) ∩ {u, v}).Nonempty := by
  obtain ⟨C, hg, hab, h₁⟩ := hc.description
  obtain ⟨C', hg', huv, h₂⟩ := hc'.description
  have he : C = C' := (M.generator_contacts h hk ho hj hg).2.symm.trans
    (M.generator_contacts h hk ho hj hg').2
  subst C'
  rcases h₁ with rfl | hf
  · exact ⟨u, (pair_subset_iff.mp huv).1, mem_insert ..⟩
  rcases h₂ with rfl | hf'
  · exact ⟨a, mem_insert .., (pair_subset_iff.mp hab).1⟩
  rw [hf.eq_of_disk_eq h hk ho hf' rfl]
  exact ⟨u, mem_insert .., mem_insert ..⟩

theorem Chord.disjoint_openSegment (hc : M.Chord P τ hk.pos D a b)
    (hc' : M.Chord P τ hk.pos B u v) (hne : ({a, b} : Set Pt) ≠ {u, v}) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ u v) := by
  refine (hc.emptyChord h hk ho hj).disjoint_openSegment (hc'.emptyChord h hk ho hj) hne ?_
  rintro rfl
  exact hc.common_endpoint h hk ho hj hc'

theorem Chord.inter_iff (hc : M.Chord P τ hk.pos D a b) (hc' : M.Chord P τ hk.pos B u v) :
    (openSegment ℝ a b ∩ openSegment ℝ u v).Nonempty ↔ ({a, b} : Set Pt) = {u, v} := by
  constructor
  · exact fun hi => by_contra fun hne => hi.not_disjoint (hc.disjoint_openSegment h hk ho hj hc' hne)
  · intro he
    rw [openSegment_eq_of_pair_eq he, inter_self]
    exact ⟨_, midpoint_mem_openSegment _ _⟩

theorem Chord.openSegment_eq_of_inter (hc : M.Chord P τ hk.pos D a b)
    (hc' : M.Chord P τ hk.pos B u v) (hz : z ∈ openSegment ℝ a b) (hz' : z ∈ openSegment ℝ u v) :
    openSegment ℝ a b = openSegment ℝ u v :=
  openSegment_eq_of_pair_eq ((hc.inter_iff h hk ho hj hc').mp ⟨z, hz, hz'⟩)

end MainRun
end DelaunayChains.LabelExtension
