import DelaunayChains.LabelExtension.IncomingPower

noncomputable section

namespace DelaunayChains.LabelExtension

open Set

variable {N : LimitFigureBounds} {R : PositiveRun} {s t θ κ : ℝ} {τ X : Pt}

theorem PositiveRun.site_eq_site_iff (R : PositiveRun) {i j : RunSite}
    (hs : s ∈ Icc R.a R.g) (ht : t ∈ Icc R.a R.g) :
    R.site i s = R.site j t ↔ i = j ∧ s = t := by
  constructor
  · intro he
    refine ⟨?_, R.time_eq_of_site_eq hs ht he⟩
    cases i <;> cases j
    · rfl
    · exact (Set.disjoint_left.mp R.disjoint_site_images ⟨s, hs, he⟩ ⟨t, ht, rfl⟩).elim
    · exact (Set.disjoint_left.mp R.disjoint_site_images ⟨t, ht, rfl⟩ ⟨s, hs, he⟩).elim
    · rfl
  · rintro ⟨rfl, rfl⟩
    rfl

namespace Switch

variable (N)

def entry : RunSite → Pt
  | .short => apex N
  | .long => normal (startAngle N)

theorem range_entry : range (entry N) = {apex N, normal (startAngle N)} := by
  refine Subset.antisymm (range_subset_iff.mpr ?_) (pair_subset_iff.mpr
    ⟨⟨.short, rfl⟩, ⟨.long, rfl⟩⟩)
  rintro (_ | _) <;> simp [entry]

theorem entry_mem_fan (i : RunSite) : entry N i ∈ insert (apex N) (arc N) := by
  cases i with
  | short => exact mem_insert ..
  | long =>
    exact mem_insert_of_mem _ ⟨_, left_mem_Icc.mpr
      ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le, rfl⟩

theorem fan_power_eq_zero (hX : X ∈ insert (apex N) (arc N)) : unitDisk.power X = 0 := by
  rcases hX with rfl | ⟨θ, _, rfl⟩ <;> exact unitDisk_power_normal _

end Switch

open Switch

theorem PositiveRun.Incoming.end_site (hr : R.Incoming N) (i : RunSite) :
    R.site i R.g = entry N i := by
  cases i
  · exact hr.short_end
  · exact hr.long_end

namespace UnitPeriod

variable (P : UnitPeriod N)

theorem entry_mem_sites (i : RunSite) : entry N i ∈ P.sites := by
  rw [sites, ← insert_union]
  exact Or.inl (entry_mem_fan N i)

theorem outgoing_mem_sites (i : RunSite) (hs : s ∈ Icc P.U.a P.U.g) :
    conjPt (P.U.site i s) ∈ P.sites :=
  mem_insert_of_mem _ (Or.inr (mem_image_of_mem _ (mem_iUnion.mpr ⟨i, s, hs, rfl⟩)))

theorem fan_inter_outgoing :
    insert (apex N) (arc N) ∩ conjPt '' P.U.sites = {normal (endAngle N), apex N} := by
  have hu : conjPt '' P.U.sites ⊆ P.sites := fun _ hx => mem_insert_of_mem _ (Or.inr hx)
  rw [← P.switch_contacts.2, inter_assoc, inter_eq_self_of_subset_right hu, P.outgoing_contacts.2]

theorem outgoing_mem_fan_iff (i : RunSite) (hs : s ∈ Icc P.U.a P.U.g) :
    conjPt (P.U.site i s) ∈ insert (apex N) (arc N) ↔ s = P.U.a := by
  constructor
  · intro hx
    exact (hs.1.eq_or_lt.resolve_right fun hlt =>
      (P.power_pos i ⟨hlt, hs.2⟩).ne' (fan_power_eq_zero N hx)).symm
  · rintro rfl
    cases i with
    | short =>
      rw [P.short_start]
      exact mem_insert_of_mem _ (end_mem_arc N)
    | long =>
      rw [P.long_start]
      exact mem_insert ..

theorem outgoing_eq_apex_iff {i : RunSite} (hs : s ∈ Icc P.U.a P.U.g) :
    conjPt (P.U.site i s) = apex N ↔ i = .long ∧ s = P.U.a := by
  rw [← P.long_start, conjPt.injective.eq_iff, P.U.site_eq_site_iff hs
    (left_mem_Icc.mpr P.U.ordered.le)]

namespace Tests

variable {P} (h : P.Tests τ)
include h

theorem outgoing_eq_arc_iff {i : RunSite} (hs : s ∈ Icc P.U.a P.U.g)
    (hθ : θ ∈ Icc (startAngle N) (endAngle N)) :
    conjPt (P.U.site i s) = normal θ ↔ i = .short ∧ s = P.U.a ∧ θ = endAngle N := by
  constructor
  · intro he
    have ha := (P.outgoing_mem_fan_iff i hs).mp (mem_insert_of_mem _ ⟨θ, hθ, he.symm⟩)
    subst s
    cases i with
    | short =>
      exact ⟨rfl, rfl, arc_injOn N hθ (right_mem_Icc.mpr (hθ.1.trans hθ.2))
        (he.symm.trans P.short_start)⟩
    | long => exact (apex_notMem_arc N h.fan ⟨θ, hθ, he.symm.trans P.long_start⟩).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact P.short_start

variable (hk : PeriodScaleBounds κ)
include hk

theorem incoming_eq_forward_iff (hr : R.Incoming N) (i : RunSite)
    (hs : s ∈ Icc R.a R.g) (hX : X ∈ P.forwardSites τ κ) :
    R.site i s = X ↔ s = R.g ∧ X = entry N i := by
  constructor
  · rintro rfl
    have hg := ((h.incoming_power_eq_zero_iff hk hr hX hs).mp (R.power_self i hs)).1
    exact ⟨hg, hg ▸ hr.end_site i⟩
  · rintro ⟨rfl, rfl⟩
    exact hr.end_site i

theorem incoming_inter_forwardSites (hr : R.Incoming N) :
    R.sites ∩ P.forwardSites τ κ = {apex N, normal (startAngle N)} := by
  rw [← range_entry]
  refine Subset.antisymm ?_ (range_subset_iff.mpr fun i => ?_)
  · rintro X ⟨hx, hf⟩
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.mp hx
    exact ⟨i, ((h.incoming_eq_forward_iff hk hr i hs hf).mp he).2.symm⟩
  · rw [forwardSites_eq]
    exact ⟨mem_iUnion.mpr ⟨i, _, right_mem_Icc.mpr R.ordered.le, hr.end_site i⟩,
      Or.inl (P.entry_mem_sites i)⟩

theorem fan_disjoint_laterSites : Disjoint (insert (apex N) (arc N)) (P.laterSites τ κ) :=
  Set.disjoint_left.mpr fun _ hf hl => (h.later_power_pos hk hl).ne' (fan_power_eq_zero N hf)

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
