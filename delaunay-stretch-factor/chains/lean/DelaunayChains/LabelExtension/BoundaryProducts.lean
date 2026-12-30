import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.LevelComparison

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

section Products

variable {f g : Pt → ℝ} {A B : Set Pt}

theorem comparesOn_congr (ha : EqOn f g A) (hb : EqOn f g B) :
    ComparesOn f A B ↔ ComparesOn g A B :=
  forall₂_congr fun X hX => forall₂_congr fun Y hY => by rw [ha hX, hb hY]

theorem comparesOn_union_self :
    ComparesOn f (A ∪ B) (A ∪ B) ↔
      (ComparesOn f A A ∧ ComparesOn f A B) ∧ ComparesOn f B B := by
  rw [comparesOn_union_left, comparesOn_union_right, comparesOn_union_right]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.2.symm, h.2⟩⟩

variable {n : ℕ} (f : Pt → ℝ) (C : Fin 3 → Set Pt) (D : Fin n → Fin 3 → Set Pt) (T : Set Pt)

def FamilyProduct.check : FamilyProduct n → Prop
  | .inl ij => ComparesOn f (C ij.val.1) (C ij.val.2)
  | .inr (.inl (i, l, j)) => ComparesOn f (C i) (D l j)
  | .inr (.inr i) => ComparesOn f (C i) T

theorem FamilyProduct.check_iff :
    (∀ t, FamilyProduct.check f C D T t) ↔
      ComparesOn f (⋃ i, C i) (⋃ i, C i) ∧
      (∀ l, ComparesOn f (⋃ i, C i) (⋃ j, D l j)) ∧ ComparesOn f (⋃ i, C i) T := by
  simp only [comparesOn_iUnion_left]
  simp only [comparesOn_iUnion_right]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun l i j => h (.inr (.inl (i, l, j))), fun i => h (.inr (.inr i))⟩
    rcases le_total i j with hij | hji
    · exact h (.inl ⟨(i, j), hij⟩)
    · exact (h (.inl ⟨(j, i), hji⟩)).symm
  · rintro ⟨hc, hd, ht⟩ (⟨⟨i, j⟩, _⟩ | ⟨i, l, j⟩ | i)
    · exact hc i j
    · exact hd l i j
    · exact ht i

end Products

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (κ : ℝ)

def rootProduct (f : Pt → ℝ) : FamilyProduct 4 → Prop :=
  FamilyProduct.check f M.rootCurve (fun l => M.levelCurve P τ κ l) (M.tailSites P τ κ)

def levelZeroProduct (f : Pt → ℝ) : FamilyProduct 3 → Prop :=
  FamilyProduct.check f (M.levelCurve P τ κ 0) (fun l => M.levelCurve P τ κ l.succ)
    (M.tailSites P τ κ)

def productCheck (f : Pt → ℝ) : BoundaryProduct → Prop
  | .inl t => M.rootProduct P τ κ f t
  | .inr (.inl t) => M.levelZeroProduct P τ κ f t
  | .inr (.inr c) => ComparesOn f (M.curveSites P τ κ c) axialRays

theorem productCheck_iff (f : Pt → ℝ) :
    (∀ t, M.productCheck P τ κ f t) ↔
      (∀ t, M.rootProduct P τ κ f t) ∧ (∀ t, M.levelZeroProduct P τ κ f t) ∧
      ∀ c, ComparesOn f (M.curveSites P τ κ c) axialRays :=
  Sum.forall.trans (and_congr Iff.rfl Sum.forall)

theorem rootProduct_iff (f : Pt → ℝ) :
    (∀ t, M.rootProduct P τ κ f t) ↔
      ComparesOn f (⋃ i, M.rootCurve i) (⋃ i, M.rootCurve i) ∧
      ComparesOn f (⋃ i, M.rootCurve i) (M.place '' P.forwardSites τ κ) := by
  rw [rootProduct, FamilyProduct.check_iff, M.comparesOn_forward_iff]
  simp only [M.iUnion_levelCurve]

variable {P τ κ} {d : Pt} (F : M.run.ShortLabel (2 * N.H))
  (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (h : P.Tests τ)
  (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)

local notation "Ψ" => boundaryLabel M F G h hk hj ho

theorem boundaryLabel_rays : EqOn Ψ 0 axialRays := by
  intro X hx
  by_cases hs : X ∈ M.sites P τ κ
  · rw [M.boundaryLabel_sites F G h hk hj ho hs]
    have hp : X ∈ M.sites P τ κ ∩ axialRays := ⟨hs, hx⟩
    rw [M.sites_inter_rays h hk ho] at hp
    rcases hp with rfl | rfl
    · rw [M.label_central F G h hk hj ho (mem_insert ..), Central.label_apex, Pi.zero_apply]
    · have ht := Central.zero_mem_interval N
      rw [M.label_central F G h hk hj ho (mem_insert_of_mem _ (mem_image_of_mem _ ht)),
        Central.label_point N ht, Pi.zero_apply]
  · exact indicator_of_notMem hs _

theorem boundaryLabel_star (X : Pt) : Ψ (starPt X) = -Ψ X := by
  by_cases hx : X ∈ M.sites P τ κ
  · rw [M.boundaryLabel_sites F G h hk hj ho (M.star_mem_sites hx),
      M.boundaryLabel_sites F G h hk hj ho hx, M.label_star F G h hk hj ho hx]
  · have hy : starPt X ∉ M.sites P τ κ := by
      intro hy
      exact hx (by simpa only [starPt_starPt] using M.star_mem_sites hy)
    rw [boundaryLabel, indicator_of_notMem hy, indicator_of_notMem hx, neg_zero]

theorem levelZeroProduct_iff :
    (∀ t, M.levelZeroProduct P τ κ Ψ t) ↔
      ComparesOn Ψ (M.place '' P.forwardSites τ κ) (M.place '' P.forwardSites τ κ) := by
  have he := (M.boundaryLabel_sites F G h hk hj ho).mono
    (show M.place '' P.forwardSites τ κ ⊆ M.sites P τ κ from
      fun _ hx => Or.inl (Or.inr (Or.inr hx)))
  have he₀ := he.mono (M.levelSites_subset P τ κ 0)
  rw [levelZeroProduct, FamilyProduct.check_iff, comparesOn_congr he he,
    comparesOn_self (A := M.place '' P.forwardSites τ κ), M.lipschitzOnWith_forward_iff,
    ← M.comparesOn_forward_iff, ← comparesOn_congr he₀ he, M.comparesOn_forward_iff,
    Fin.forall_fin_succ (n := 3)]
  simp only [M.iUnion_levelCurve, Fin.val_zero, and_assoc]

include h hk ho in
theorem comparesOn_right_rays_iff (f : Pt → ℝ) :
    ComparesOn f (M.rightSites P τ κ) axialRays ↔
      (∀ c, ComparesOn f (M.curveSites P τ κ c) axialRays) ∧
      ComparesOn f (M.tailSites P τ κ) axialRays := by
  rw [M.rightSites_eq_curves_tail h hk ho, comparesOn_union_left, comparesOn_iUnion_left]

theorem lipschitzOnWith_right_iff :
    LipschitzOnWith K₀ Ψ (M.rightSites P τ κ ∪ axialRays) ↔
      (∀ t, M.productCheck P τ κ Ψ t) ∧ ComparesOn Ψ (M.tailSites P τ κ) axialRays := by
  have hz := M.boundaryLabel_rays F G h hk hj ho
  have hrr : ComparesOn Ψ axialRays axialRays := by
    rw [comparesOn_congr hz hz]
    intro X _ Y _
    rw [Pi.zero_apply, Pi.zero_apply, dist_self]
    exact mul_nonneg K₀.coe_nonneg dist_nonneg
  rw [← comparesOn_self, comparesOn_union_self, and_iff_left hrr,
    M.comparesOn_right_rays_iff h hk ho, M.rightSites_eq_curves h hk ho, comparesOn_union_self,
    ← M.rootProduct_iff, ← M.levelZeroProduct_iff F G h hk hj ho, M.productCheck_iff]
  simp only [and_assoc]

theorem lipschitzOnWith_left_of_right (hr : LipschitzOnWith K₀ Ψ (M.rightSites P τ κ ∪ axialRays)) :
    LipschitzOnWith K₀ Ψ ((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays) := by
  have hm : MapsTo starPt ((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays)
      (M.rightSites P τ κ ∪ axialRays) := by
    rintro X (⟨hs, hx⟩ | ⟨hx, hy⟩)
    · exact Or.inl ⟨M.star_mem_sites hs, neg_nonneg.mpr (show x X ≤ 0 from hx)⟩
    · exact Or.inr ⟨by rw [x_starPt, hx, neg_zero], by rwa [y_starPt]⟩
  rw [← comparesOn_self] at hr ⊢
  intro X hX Y hY
  simpa only [M.boundaryLabel_star, dist_neg_neg, starPt.dist_map] using
    hr _ (hm hX) _ (hm hY)

end MainRun
end DelaunayChains.LabelExtension
