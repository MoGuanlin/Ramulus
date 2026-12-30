module

public import DelaunayChains.MeshLimit.LiftingWeights
public import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Ring
import Mathlib.Topology.GDelta.Basic

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

variable {S V : Finset Pt} {p z : Pt} {w d : Pt → ℝ} {a : Pt →ᵃ[ℝ] ℝ}

def pairLines (S : Finset Pt) : Set Pt :=
  ⋃ xy ∈ S.offDiag, (line[ℝ, xy.1, xy.2] : Set Pt)

theorem three_le_card_of_notMem_pairLines (hn : ¬Collinear ℝ (S : Set Pt))
    (hs : V ⊆ S) (hp : p ∈ convexHull ℝ (V : Set Pt)) (hoff : p ∉ pairLines S) :
    3 ≤ V.card := by
  classical
  have hS : 2 ≤ S.card := by
    by_contra! h
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ h)
    exact hn ((collinear_singleton ℝ x).subset (by
      rw [← Finset.coe_singleton]
      exact Finset.coe_subset.mpr hx))
  by_contra! h
  obtain ⟨U, hVU, hUS, hc⟩ := Finset.exists_subsuperset_card_eq hs (Nat.le_of_lt_succ h) hS
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  have hpair : (x, y) ∈ S.offDiag :=
    Finset.mem_offDiag.mpr ⟨hUS (by simp), hUS (by simp), hxy⟩
  apply hoff
  refine mem_iUnion₂.mpr ⟨(x, y), hpair, ?_⟩
  have hmem := convexHull_subset_affineSpan _ (convexHull_mono (Finset.coe_subset.mpr hVU) hp)
  rwa [Finset.coe_insert, Finset.coe_singleton] at hmem

theorem MinimalLift.triple (h : MinimalLift S V p w) (hn : ¬Collinear ℝ (S : Set Pt))
    (hoff : p ∉ pairLines S) : V.card = 3 ∧ ¬Collinear ℝ (V : Set Pt) := by
  have hc := h.card_le_three.antisymm
    (three_le_card_of_notMem_pairLines hn h.subset h.mem_convexHull hoff)
  refine ⟨hc, fun hcol => ?_⟩
  have hdim := h.independent.card_le_finrank_succ
  rw [Fintype.card_coe, hc, Subtype.range_coe_subtype, Finset.setOfPred_mem] at hdim
  exact (by decide : ¬3 ≤ 1 + 1) (hdim.trans (Nat.add_le_add_right hcol.finrank_le_one 1))

theorem exists_affine_weights (hz : z ∈ affineSpan ℝ (V : Set Pt)) :
    ∃ d : Pt → ℝ, ∑ y ∈ V, d y = 1 ∧ ∑ y ∈ V, d y • y = z := by
  classical
  rw [← image_id (V : Set Pt)] at hz
  obtain ⟨U, u, hU, hmass, he⟩ := eq_affineCombination_of_mem_affineSpan_image hz
  have hs := Finset.coe_subset.mp hU
  refine ⟨(U : Set Pt).indicator u, (Finset.sum_indicator_subset u hs).trans hmass, ?_⟩
  rw [U.affineCombination_eq_linear_combination id u hmass] at he
  exact (Finset.sum_indicator_subset_of_eq_zero u (fun y r => r • y) hs
    (fun _ => zero_smul ℝ _)).trans he.symm

theorem liftCost_eq_interpolant (ha : EqOn a J₂ (V : Set Pt))
    (hmass : ∑ y ∈ V, d y = 1) (hmoment : ∑ y ∈ V, d y • y = z) :
    liftCost V d = a z := by
  have he := V.map_affineCombination id d hmass a
  rw [V.affineCombination_eq_linear_combination id d hmass,
    V.affineCombination_eq_linear_combination _ d hmass] at he
  simp only [id_eq, Function.comp_apply, smul_eq_mul, hmoment] at he
  exact (Finset.sum_congr rfl fun y hy => congrArg (d y * ·) (ha hy).symm).trans he.symm

theorem exists_positive_step (hw : ∀ y ∈ V, 0 < w y) (hmass : ∑ y ∈ V, d y = 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ V, 0 < (w - t • d) y := by
  have hd : ∃ y ∈ V, 0 < d y :=
    Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt (hmass.symm ▸ zero_lt_one))
  obtain ⟨t, ht, hnonneg, _⟩ := exists_step_to_zero hw hd
  refine ⟨t / 2, half_pos ht, fun y hy => ?_⟩
  calc
    0 < (w y + (w - t • d) y) / 2 :=
      half_pos (add_pos_of_pos_of_nonneg (hw y hy) (hnonneg y hy))
    _ = (w - (t / 2) • d) y := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

open scoped Classical in
private theorem sum_insert_weight {E : Type*} [AddCommMonoid E] (f : Pt → ℝ → E)
    (hz : z ∉ V) (u : Pt → ℝ) (t : ℝ) :
    ∑ y ∈ insert z V, f y (Function.update u z t y) = f z t + ∑ y ∈ V, f y (u y) := by
  rw [Finset.sum_insert hz, Function.update_self]
  refine congrArg (f z t + ·) (Finset.sum_congr rfl fun y hy => ?_)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hz)]

open scoped Classical in
theorem ConvexWeights.insert_step (hw : ConvexWeights V p w) (hz : z ∉ V)
    (hmass : ∑ y ∈ V, d y = 1) (hmoment : ∑ y ∈ V, d y • y = z)
    {t : ℝ} (ht : 0 ≤ t) (hstep : ∀ y ∈ V, 0 ≤ (w - t • d) y) :
    ∃ u, ConvexWeights (insert z V) p u ∧
      liftCost (insert z V) u = liftCost V w + t * (J₂ z - liftCost V d) := by
  refine ⟨Function.update (w - t • d) z t, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hz)]
      exact hstep y hy
  · rw [Finset.sum_insert hz, Function.update_self, Finset.sum_update_of_notMem hz,
      weightSum_sub_smul, hw.mass, hmass, mul_one, add_sub_cancel]
  · rw [sum_insert_weight (fun y r => r • y) hz, moment_sub_smul, hw.barycenter, hmoment,
      add_sub_cancel]
  · rw [liftCost, sum_insert_weight (fun y r => r * J₂ y) hz]
    change t * J₂ z + liftCost V (w - t • d) = _
    rw [liftCost_sub_smul]
    ring

theorem MinimalLift.interpolant_le (h : MinimalLift S V p w) (hc : V.card = 3)
    (hn : ¬Collinear ℝ (V : Set Pt)) (ha : EqOn a J₂ (V : Set Pt)) :
    ∀ z ∈ S, a z ≤ J₂ z := by
  classical
  intro z hz
  by_contra! hlt
  have hnew : z ∉ V := fun hV => hlt.ne (ha hV).symm
  have hspan : z ∈ affineSpan ℝ (V : Set Pt) := by
    rw [triple_spans hc hn]
    exact AffineSubspace.mem_top ℝ Pt z
  obtain ⟨d, hmass, hmoment⟩ := exists_affine_weights hspan
  obtain ⟨t, ht, hstep⟩ := exists_positive_step h.pos hmass
  obtain ⟨u, hu, he⟩ := h.insert_step hnew hmass hmoment ht.le (fun y hy => (hstep y hy).le)
  apply (h.cost_le (Finset.insert_subset_iff.mpr ⟨hz, h.subset⟩) hu).not_gt
  rw [he, liftCost_eq_interpolant ha hmass hmoment, add_lt_iff_neg_left]
  exact mul_neg_of_pos_of_neg ht (sub_neg.mpr hlt)

theorem exists_retained_face_of_notMem_pairLines (hn : ¬Collinear ℝ (S : Set Pt))
    (hp : p ∈ convexHull ℝ (S : Set Pt)) (hoff : p ∉ pairLines S) :
    ∃ O ∈ retainedDisks S, p ∈ O.face S := by
  obtain ⟨V, w, h⟩ := exists_minimalLift hp
  obtain ⟨hc, hV⟩ := h.triple hn hoff
  have ha : EqOn (liftPlane (tripleDisk hc hV)) J₂ (V : Set Pt) :=
    (interpolant_iff hc hV).mpr rfl
  have hs : (V : Set Pt) ⊆ (tripleDisk hc hV).boundarySites S :=
    fun _ hy => ⟨h.subset hy, subset_tripleDisk_circle hc hV hy⟩
  exact ⟨_, tripleDisk_retained h.subset hc hV (h.interpolant_le hc hV ha),
    convexHull_mono hs h.mem_convexHull⟩

theorem affineSpan_eq_top_iff_not_collinear (s : Set Pt) :
    affineSpan ℝ s = ⊤ ↔ ¬Collinear ℝ s := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial,
    collinear_iff_finrank_le_one]
  constructor
  · intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin]
    decide
  · intro h
    by_contra hne
    have hlt := Submodule.finrank_lt hne
    rw [finrank_euclideanSpace_fin] at hlt
    exact h (Nat.le_of_lt_succ hlt)

theorem dense_compl_pairLines (S : Finset Pt) : Dense (pairLines S)ᶜ := by
  have h : IsNowhereDense (pairLines S) := by
    refine IsNowhereDense.biUnion fun xy _ => ?_
    rw [line[ℝ, xy.1, xy.2].isClosed_of_finiteDimensional.isNowhereDense_iff,
      ← not_nonempty_iff_eq_empty, line[ℝ, xy.1, xy.2].convex.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_coe, affineSpan_eq_top_iff_not_collinear]
    exact not_not_intro (collinear_pair ℝ _ _)
  exact (interior_eq_empty_iff_dense_compl.mp h).mono (compl_subset_compl.mpr subset_closure)

theorem closure_hull_sdiff_pairLines (hn : ¬Collinear ℝ (S : Set Pt)) :
    closure (convexHull ℝ (S : Set Pt) \ pairLines S) = convexHull ℝ (S : Set Pt) := by
  have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    ((affineSpan_eq_top_iff_not_collinear _).mpr hn)
  have hd := (dense_compl_pairLines S).open_subset_closure_inter
    (isOpen_interior (s := convexHull ℝ (S : Set Pt)))
  refine (closure_minimal sdiff_subset (S.finite_toSet.isClosed_convexHull ℝ)).antisymm ?_
  calc
    _ ⊆ closure (interior (convexHull ℝ (S : Set Pt))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure
    _ ⊆ _ := closure_minimal
      (hd.trans (closure_mono (inter_subset_inter_left _ interior_subset))) isClosed_closure

theorem retained_union_eq_convexHull (hn : ¬Collinear ℝ (S : Set Pt)) :
    (⋃ O ∈ retainedDisks S, O.face S) = convexHull ℝ (S : Set Pt) := by
  refine Set.Subset.antisymm (iUnion₂_subset fun O _ => O.face_subset_hull S) ?_
  rw [← closure_hull_sdiff_pairLines hn]
  refine closure_minimal ?_ (isClosed_retained_union S)
  intro p hp
  obtain ⟨O, hO, hmem⟩ := exists_retained_face_of_notMem_pairLines hn hp.1 hp.2
  exact mem_biUnion hO hmem

theorem exists_retained_face (hn : ¬Collinear ℝ (S : Set Pt))
    (hp : p ∈ convexHull ℝ (S : Set Pt)) : ∃ O ∈ retainedDisks S, p ∈ O.face S := by
  rw [← retained_union_eq_convexHull hn] at hp
  simpa only [mem_iUnion, exists_prop] using hp

theorem FiniteMesh.retained_union {D : MeshData} (M : FiniteMesh D) (n : ℕ) :
    (⋃ O ∈ retainedDisks (M.sites n), O.face (M.sites n)) = frameBox :=
  (retained_union_eq_convexHull (M.noncollinear n)).trans (M.hull n)

end DelaunayChains.MeshLimit
