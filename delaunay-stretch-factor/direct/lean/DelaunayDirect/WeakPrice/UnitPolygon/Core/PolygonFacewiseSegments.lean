module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonFirstHits

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

section Endpoints

variable {α β : Type*} {n : ℕ}

def withEndpoints (a : α) (z : Fin n → α) (b : α) : Fin (n + 2) → α :=
  Fin.cons a (Fin.snoc z b)

variable (a : α) (z : Fin n → α) (b : α)

@[simp] theorem withEndpoints_zero : withEndpoints a z b 0 = a :=
  Fin.cons_zero _ _

@[simp] theorem withEndpoints_last : withEndpoints a z b (Fin.last (n + 1)) = b := by
  rw [withEndpoints, Fin.cons_last, Fin.snoc_last]

@[simp] theorem withEndpoints_castSucc_succ (i : Fin n) :
    withEndpoints a z b i.castSucc.succ = z i := by
  rw [withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]

theorem comp_withEndpoints (f : α → β) :
    f ∘ withEndpoints a z b = withEndpoints (f a) (f ∘ z) (f b) := by
  rw [withEndpoints, Fin.comp_cons, Fin.comp_snoc, withEndpoints]

theorem continuous_withEndpoints [TopologicalSpace α] :
    Continuous (fun w : Fin n → α => withEndpoints a w b) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [withEndpoints_zero]; exact continuous_const
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp only [Fin.succ_last, withEndpoints_last]; exact continuous_const
    | cast j => simp only [withEndpoints_castSucc_succ]; exact continuous_apply j

theorem monotone_withEndpoints {τ : Fin n → I} (hτ : Monotone τ) :
    Monotone (withEndpoints 0 τ 1) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
  · rw [Fin.castSucc_zero, withEndpoints_zero]
    exact unitInterval.nonneg'
  rw [Fin.castSucc_succ, withEndpoints_castSucc_succ]
  obtain ⟨k, hk⟩ | hk := j.succ.eq_castSucc_or_eq_last
  · rw [hk, withEndpoints_castSucc_succ]
    exact hτ (Fin.succ_le_castSucc_iff.mp hk.le).le
  · rw [hk, Fin.succ_last, withEndpoints_last]
    exact unitInterval.le_one'

end Endpoints

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {u v : P.faces}
  {p : P.dual.Walk u v} {x y : P.vertices → ℝ} {z : Fin p.darts.length → P.vertices → ℝ}
  {q : Fin (p.darts.length + 2) → P.vertices → ℝ}

def hingeChoices (p : P.dual.Walk u v) : Set (Fin p.darts.length → P.vertices → ℝ) :=
  Set.univ.pi fun i => closedHinge (p.darts.get i)

theorem mem_hingeChoices : z ∈ hingeChoices p ↔ ∀ i, z i ∈ closedHinge (p.darts.get i) :=
  Set.mem_univ_pi

theorem hingeChoices_nonempty (p : P.dual.Walk u v) : (hingeChoices p).Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun _ => closedHinge_nonempty _

theorem isCompact_hingeChoices (p : P.dual.Walk u v) : IsCompact (hingeChoices p) :=
  isCompact_univ_pi fun _ => isCompact_closedHinge _

theorem closedHinge_get_eq_inter (p : P.dual.Walk u v) (i : Fin p.darts.length) :
    closedHinge (p.darts.get i) =
      P.simplex (p.getVert i.val).val ∩ P.simplex (p.getVert (i.val + 1)).val := by
  rw [closedHinge_eq_inter, List.get_eq_getElem, SimpleGraph.Walk.darts_getElem_eq_getVert]

def Facewise (p : P.dual.Walk u v) (q : Fin (p.darts.length + 2) → P.vertices → ℝ) : Prop :=
  ∀ i : Fin (p.darts.length + 1), q i.castSucc ∈ P.simplex (p.getVert i.val).val ∧
    q i.succ ∈ P.simplex (p.getVert i.val).val

theorem Facewise.segment_subset (hq : Facewise p q) (i : Fin (p.darts.length + 1)) :
    segment ℝ (q i.castSucc) (q i.succ) ⊆ P.simplex (p.getVert i.val).val :=
  (P.convex_simplex _).segment_subset (hq i).1 (hq i).2

theorem Facewise.segment_subset_realization (hq : Facewise p q) (i : Fin (p.darts.length + 1)) :
    segment ℝ (q i.castSucc) (q i.succ) ⊆ P.realization :=
  (hq.segment_subset i).trans (face_subset_realization _)

theorem facewise_iff : Facewise p q ↔ q 0 ∈ P.simplex u.val ∧
    (fun i : Fin p.darts.length => q i.castSucc.succ) ∈ hingeChoices p ∧
    q (Fin.last (p.darts.length + 1)) ∈ P.simplex v.val := by
  have hend : p.getVert p.darts.length = v := by rw [p.length_darts, p.getVert_length]
  rw [Facewise, forall_and]
  refine (and_congr Fin.forall_fin_succ Fin.forall_fin_succ').trans ?_
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, Fin.val_zero, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, p.getVert_zero, hend, mem_hingeChoices,
    closedHinge_get_eq_inter, Set.mem_inter_iff, forall_and]
  tauto

theorem facewise_withEndpoints_iff : Facewise p (withEndpoints x z y) ↔
    x ∈ P.simplex u.val ∧ z ∈ hingeChoices p ∧ y ∈ P.simplex v.val := by
  rw [facewise_iff]
  simp only [withEndpoints_zero, withEndpoints_last, withEndpoints_castSucc_succ]

theorem facewise_withEndpoints (hx : x ∈ P.simplex u.val) (hz : z ∈ hingeChoices p)
    (hy : y ∈ P.simplex v.val) : Facewise p (withEndpoints x z y) :=
  facewise_withEndpoints_iff.mpr ⟨hx, hz, hy⟩

variable {γ : I → P.vertices → ℝ}

noncomputable def firstHitTimes (p : P.dual.Walk u v) (γ : I → P.vertices → ℝ) :
    Fin (p.darts.length + 2) → I :=
  withEndpoints 0 (fun i => firstHit γ (p.darts.get i)) 1

@[simp] theorem firstHitTimes_zero (p : P.dual.Walk u v) (γ : I → P.vertices → ℝ) :
    firstHitTimes p γ 0 = 0 :=
  withEndpoints_zero ..

@[simp] theorem firstHitTimes_last (p : P.dual.Walk u v) (γ : I → P.vertices → ℝ) :
    firstHitTimes p γ (Fin.last (p.darts.length + 1)) = 1 :=
  withEndpoints_last ..

@[simp] theorem firstHitTimes_castSucc_succ (p : P.dual.Walk u v) (γ : I → P.vertices → ℝ)
    (i : Fin p.darts.length) :
    firstHitTimes p γ i.castSucc.succ = firstHit γ (p.darts.get i) :=
  withEndpoints_castSucc_succ ..

theorem monotone_firstHitTimes (hp : p.IsPath) (γ : I → P.vertices → ℝ) :
    Monotone (firstHitTimes p γ) :=
  monotone_withEndpoints (monotone_firstHit hp γ)

theorem facewise_firstHitTimes (hp : p.IsPath) (hγ : Continuous γ)
    (hmem : ∀ t, γ t ∈ P.realization) (h₀ : γ 0 ∈ P.simplex u.val) (h₁ : γ 1 ∈ P.simplex v.val) :
    Facewise p (γ ∘ firstHitTimes p γ) := by
  rw [firstHitTimes, comp_withEndpoints]
  exact facewise_withEndpoints h₀ (mem_hingeChoices.mpr fun i =>
    firstHit_mem_closedHinge hp (p.darts.get_mem i) hγ hmem h₀ h₁) h₁

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
