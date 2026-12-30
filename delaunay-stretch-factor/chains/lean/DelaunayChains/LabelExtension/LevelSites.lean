import DelaunayChains.LabelExtension.MainRun
import DelaunayChains.LabelExtension.FutureSwitch

noncomputable section

namespace DelaunayChains.LabelExtension

open Set

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ z : Pt} {κ : ℝ}

namespace UnitPeriod

theorem sites_subset_forwardSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    P.sites ⊆ P.forwardSites τ κ := by
  rw [P.forwardSites_eq]
  exact subset_union_left

theorem periodMap_mem_forwardSites (l : ℕ) (hz : z ∈ P.sites) :
    periodMap τ κ l z ∈ P.forwardSites τ κ :=
  mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, mem_image_of_mem _ hz⟩)

theorem mapsTo_periodMap_forwardSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) (i : ℕ) :
    MapsTo (periodMap τ κ i) (P.forwardSites τ κ) (P.forwardSites τ κ) := by
  rintro _ (rfl | hz)
  · rw [periodMap_tip]
    exact mem_insert ..
  obtain ⟨l, z, hu, rfl⟩ := mem_iUnion.mp hz
  rw [← periodMap_add]
  exact periodMap_mem_forwardSites _ hu

end UnitPeriod

namespace MainRun

variable (M : MainRun N)

def levelSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) (l : ℕ) : Set Pt :=
  (M.place ∘ periodMap τ κ l) '' P.sites

def tailSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) : Set Pt :=
  insert (M.place τ) (⋃ l ≥ 4, M.levelSites P τ κ l)

theorem levelSites_zero (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    M.levelSites P τ κ 0 = M.place '' P.sites := by
  simp only [levelSites, Function.comp_def, periodMap_zero]

theorem levelSites_subset (P : UnitPeriod N) (τ : Pt) (κ : ℝ) (i : ℕ) :
    M.levelSites P τ κ i ⊆ M.place '' P.forwardSites τ κ := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_image_of_mem M.place (UnitPeriod.periodMap_mem_forwardSites i hz)

theorem place_forwardSites_levels (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    M.place '' P.forwardSites τ κ = (⋃ i, M.levelSites P τ κ i) ∪ {M.place τ} := by
  rw [UnitPeriod.forwardSites, image_insert_eq, image_iUnion, union_singleton]
  simp only [levelSites, image_comp]

theorem place_forwardSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    M.place '' P.forwardSites τ κ =
      (⋃ l : Fin 4, M.levelSites P τ κ l) ∪ M.tailSites P τ κ := by
  rw [M.place_forwardSites_levels, union_singleton, tailSites, union_insert]
  refine congrArg (insert (M.place τ)) ?_
  ext X
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    rcases lt_or_ge l 4 with hlt | hge
    · exact Or.inl ⟨⟨l, hlt⟩, hl⟩
    · exact Or.inr ⟨l, hge, hl⟩
  · rintro (⟨l, hl⟩ | ⟨l, _, hl⟩)
    · exact ⟨l.val, hl⟩
    · exact ⟨l, hl⟩

end MainRun
end DelaunayChains.LabelExtension
