import DelaunayChains.LabelExtension.LevelSites
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.MollifiedExtension

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def ComparesOn (f : Pt → ℝ) (A B : Set Pt) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, dist (f X) (f Y) ≤ K₀ * dist X Y

section Products

variable {f : Pt → ℝ} {A B C D : Set Pt} {ι : Type*} {S : ι → Set Pt}

theorem ComparesOn.symm (h : ComparesOn f A B) : ComparesOn f B A := by
  intro X hX Y hY
  rw [dist_comm, dist_comm X]
  exact h Y hY X hX

theorem ComparesOn.mono (h : ComparesOn f A B) (hC : C ⊆ A) (hD : D ⊆ B) :
    ComparesOn f C D :=
  fun X hX Y hY => h X (hC hX) Y (hD hY)

theorem comparesOn_self : ComparesOn f A A ↔ LipschitzOnWith K₀ f A :=
  lipschitzOnWith_iff_dist_le_mul.symm

theorem comparesOn_union_left :
    ComparesOn f (A ∪ B) C ↔ ComparesOn f A C ∧ ComparesOn f B C :=
  forall_mem_union

theorem comparesOn_union_right :
    ComparesOn f A (B ∪ C) ↔ ComparesOn f A B ∧ ComparesOn f A C := by
  constructor
  · intro h
    exact ⟨h.mono Subset.rfl subset_union_left, h.mono Subset.rfl subset_union_right⟩
  · rintro ⟨hB, hC⟩
    exact (comparesOn_union_left.mpr ⟨hB.symm, hC.symm⟩).symm

theorem comparesOn_iUnion_left :
    ComparesOn f (⋃ i, S i) B ↔ ∀ i, ComparesOn f (S i) B :=
  forall_mem_iUnion

theorem comparesOn_iUnion_right :
    ComparesOn f A (⋃ i, S i) ↔ ∀ i, ComparesOn f A (S i) :=
  ⟨fun h i => h.mono Subset.rfl (subset_iUnion S i),
    fun h => (comparesOn_iUnion_left.mpr fun i => (h i).symm).symm⟩

end Products

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ d z w : Pt} {κ : ℝ} {i l : ℕ}

namespace UnitPeriod

theorem Tests.forwardLabel_periodMap (h : P.Tests τ)
    (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
    (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ) (i : ℕ) (hz : z ∈ P.forwardSites τ κ) :
    (h.forwardLabel G hk hj).val (periodMap τ κ i z) =
      periodLabel (P.tipLabel G κ) κ i ((h.forwardLabel G hk hj).val z) := by
  rcases hz with rfl | hz
  · rw [periodMap_tip, h.forwardLabel_tip, periodLabel_tip]
  obtain ⟨l, z, hu, rfl⟩ := mem_iUnion.mp hz
  rw [← periodMap_add, h.forwardLabel_level G hk hj _ hu, h.forwardLabel_level G hk hj l hu,
    periodLabel_add]

end UnitPeriod

namespace MainRun

variable (M : MainRun N)

theorem comparesOn_forward_iff (f : Pt → ℝ) (A : Set Pt) :
    ComparesOn f A (M.place '' P.forwardSites τ κ) ↔
      (∀ l : Fin 4, ComparesOn f A (M.levelSites P τ κ l)) ∧
      ComparesOn f A (M.tailSites P τ κ) := by
  rw [M.place_forwardSites, comparesOn_union_right, comparesOn_iUnion_right]

variable (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
  (ho : PlacementBounds M.origin M.scale)

local notation "Φ" => PieceLabel.val (label M F G h hk hj ho)

include hk in
theorem dist_place_periodMap (i : ℕ) (z w : Pt) :
    dist (M.place (periodMap τ κ i z)) (M.place (periodMap τ κ i w)) =
      κ ^ i * dist (M.place z) (M.place w) := by
  rw [M.dist_place, dist_periodMap hk.pos.le, M.dist_place, mul_left_comm]

theorem dist_label_place (hz : z ∈ P.forwardSites τ κ) (hw : w ∈ P.forwardSites τ κ) :
    dist (Φ (M.place z)) (Φ (M.place w)) =
      M.scale * dist ((h.forwardLabel G hk hj).val z) ((h.forwardLabel G hk hj).val w) := by
  rw [M.label_place F G h hk hj ho hz, M.label_place F G h hk hj ho hw, Real.dist_eq,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos M.scale_pos, Real.dist_eq]

theorem dist_label_place_periodMap (i : ℕ) (hz : z ∈ P.forwardSites τ κ)
    (hw : w ∈ P.forwardSites τ κ) :
    dist (Φ (M.place (periodMap τ κ i z))) (Φ (M.place (periodMap τ κ i w))) =
      κ ^ i * dist (Φ (M.place z)) (Φ (M.place w)) := by
  have hm := P.mapsTo_periodMap_forwardSites τ κ i
  rw [M.dist_label_place F G h hk hj ho (hm hz) (hm hw), h.forwardLabel_periodMap G hk hj i hz,
    h.forwardLabel_periodMap G hk hj i hw, dist_periodLabel hk.pos.le,
    M.dist_label_place F G h hk hj ho hz hw, mul_left_comm]

theorem comparison_periodMap_iff (i : ℕ) (hz : z ∈ P.forwardSites τ κ)
    (hw : w ∈ P.forwardSites τ κ) :
    dist (Φ (M.place (periodMap τ κ i z))) (Φ (M.place (periodMap τ κ i w))) ≤
        K₀ * dist (M.place (periodMap τ κ i z)) (M.place (periodMap τ κ i w)) ↔
      dist (Φ (M.place z)) (Φ (M.place w)) ≤ K₀ * dist (M.place z) (M.place w) := by
  rw [M.dist_label_place_periodMap F G h hk hj ho i hz hw, M.dist_place_periodMap hk,
    mul_left_comm (K₀ : ℝ), mul_le_mul_iff_right₀ (pow_pos hk.pos i)]

theorem comparison_levels_iff (hil : i ≤ l) (hz : z ∈ P.sites) (hw : w ∈ P.sites) :
    |Φ (M.place (periodMap τ κ i z)) - Φ (M.place (periodMap τ κ l w))| ≤
        K₀ * dist (M.place (periodMap τ κ i z)) (M.place (periodMap τ κ l w)) ↔
      |Φ (M.place z) - Φ (M.place (periodMap τ κ (l - i) w))| ≤
        K₀ * dist (M.place z) (M.place (periodMap τ κ (l - i) w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hil
  rw [Nat.add_sub_cancel_left, periodMap_add, ← Real.dist_eq, ← Real.dist_eq]
  exact M.comparison_periodMap_iff F G h hk hj ho i (P.sites_subset_forwardSites τ κ hz)
    (UnitPeriod.periodMap_mem_forwardSites m hw)

theorem comparison_tip_iff (i : ℕ) (hz : z ∈ P.sites) :
    |Φ (M.place (periodMap τ κ i z)) - M.tipLabel F G κ| ≤
        K₀ * dist (M.place (periodMap τ κ i z)) (M.place τ) ↔
      |Φ (M.place z) - M.tipLabel F G κ| ≤ K₀ * dist (M.place z) (M.place τ) := by
  simpa only [periodMap_tip, M.label_tip, Real.dist_eq] using
    M.comparison_periodMap_iff F G h hk hj ho i (P.sites_subset_forwardSites τ κ hz)
      (show τ ∈ P.forwardSites τ κ from mem_insert ..)

theorem comparesOn_levels_iff (hil : i ≤ l) :
    ComparesOn Φ (M.levelSites P τ κ i) (M.levelSites P τ κ l) ↔
      ComparesOn Φ (M.levelSites P τ κ 0) (M.levelSites P τ κ (l - i)) := by
  simp only [ComparesOn, levelSites, forall_mem_image, Function.comp_apply,
    periodMap_zero, Real.dist_eq]
  exact forall₂_congr fun z hz => forall₂_congr fun w hw =>
    M.comparison_levels_iff F G h hk hj ho hil hz hw

theorem comparesOn_level_tip_iff (i : ℕ) :
    ComparesOn Φ (M.levelSites P τ κ i) {M.place τ} ↔
      ComparesOn Φ (M.levelSites P τ κ 0) {M.place τ} := by
  simp only [ComparesOn, levelSites, forall_mem_image, Function.comp_apply, periodMap_zero,
    forall_mem_singleton, M.label_tip, Real.dist_eq]
  exact forall₂_congr fun z hz => M.comparison_tip_iff F G h hk hj ho i hz

theorem lipschitzOnWith_forward_iff_level_zero :
    LipschitzOnWith K₀ Φ (M.place '' P.forwardSites τ κ) ↔
      ComparesOn Φ (M.levelSites P τ κ 0) (M.place '' P.forwardSites τ κ) := by
  rw [← comparesOn_self]
  refine ⟨fun hc => hc.mono (M.levelSites_subset P τ κ 0) Subset.rfl, fun h₀ => ?_⟩
  have hle {i l : ℕ} (hil : i ≤ l) :
      ComparesOn Φ (M.levelSites P τ κ i) (M.levelSites P τ κ l) :=
    (M.comparesOn_levels_iff F G h hk hj ho hil).mpr
      (h₀.mono Subset.rfl (M.levelSites_subset P τ κ _))
  have htip : ComparesOn Φ (⋃ i, M.levelSites P τ κ i) {M.place τ} := by
    refine comparesOn_iUnion_left.mpr fun i => (M.comparesOn_level_tip_iff F G h hk hj ho i).mpr ?_
    exact h₀.mono Subset.rfl (singleton_subset_iff.mpr (mem_image_of_mem M.place (mem_insert ..)))
  have hpair : ComparesOn Φ (⋃ i, M.levelSites P τ κ i) (⋃ l, M.levelSites P τ κ l) := by
    refine comparesOn_iUnion_left.mpr fun i => comparesOn_iUnion_right.mpr fun l => ?_
    exact (le_total i l).elim hle fun hli => (hle hli).symm
  rw [M.place_forwardSites_levels, comparesOn_union_left, comparesOn_union_right,
    comparesOn_union_right]
  exact ⟨⟨hpair, htip⟩, htip.symm, by simp [ComparesOn]⟩

theorem lipschitzOnWith_forward_iff :
    LipschitzOnWith K₀ Φ (M.place '' P.forwardSites τ κ) ↔
      (∀ l : Fin 4, ComparesOn Φ (M.levelSites P τ κ 0) (M.levelSites P τ κ l)) ∧
      ComparesOn Φ (M.levelSites P τ κ 0) (M.tailSites P τ κ) := by
  rw [M.lipschitzOnWith_forward_iff_level_zero F G h hk hj ho, M.comparesOn_forward_iff]

end MainRun
end DelaunayChains.LabelExtension
