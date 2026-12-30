module

public import DelaunayChains.LabelExtension.LocalSweep
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension.LocalSweep.Motion

open Set
open scoped InnerProductSpace

variable {A B n : ℝ → Pt} {S : Set ℝ}

theorem similarity (h : Motion A B n S) (e : Pt ≃ₗᵢ[ℝ] Pt) {r : ℝ} (hr : 0 < r) (T τ : Pt) :
    Motion (fun s => T + r • e (A s - τ)) (fun s => T + r • e (B s - τ)) (e ∘ n) S := by
  have cont {C : ℝ → Pt} (hc : ContinuousOn C S) :
      ContinuousOn (fun s => T + r • e (C s - τ)) S :=
    continuousOn_const.add ((e.continuous.comp_continuousOn
      (hc.sub continuousOn_const)).const_smul r)
  refine ⟨⟨cont h.first, cont h.second, e.continuous.comp_continuousOn h.normal,
    fun s hs => (e.norm_map _).trans (h.unit s hs), ?_⟩, ?_, ?_⟩
  · intro s hs
    rw [Function.comp_apply, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right, real_inner_smul_right, e.inner_map_map,
      h.orthogonal s hs, mul_zero]
  · intro s hs he
    rw [add_right_inj, smul_right_inj hr.ne', e.injective.eq_iff, sub_left_inj] at he
    exact h.ne s hs he
  · intro s hs
    obtain ⟨v, w, hv, hw, hp⟩ := h.velocity s hs
    have deriv {C : ℝ → Pt} {u : Pt} (hd : HasDerivWithinAt C u S s) :
        HasDerivWithinAt (fun t => T + r • e (C t - τ)) (r • e u) S s :=
      ((e.hasFDerivAt.comp_hasDerivWithinAt s (hd.sub_const τ)).fun_const_smul r).const_add T
    refine ⟨_, _, deriv hv, deriv hw, ?_⟩
    simpa only [Function.comp_apply, real_inner_smul_left, e.inner_map_map,
      mul_pos_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr] using hp

theorem isometry (h : Motion A B n S) (e : Pt ≃ₗᵢ[ℝ] Pt) :
    Motion (e ∘ A) (e ∘ B) (e ∘ n) S := by
  simpa only [sub_zero, one_smul, zero_add, Function.comp_def] using
    h.similarity e zero_lt_one 0 0

variable {a b : ℝ} (h : Motion A B n (Icc a b))
include h

theorem reverse :
    Motion (fun s => A (-s)) (fun s => B (-s)) (fun s => -n (-s)) (Icc (-b) (-a)) := by
  have hm : MapsTo (fun s => -s) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hs => ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  have hc : ContinuousOn (fun s => -s) (Icc (-b) (-a)) := continuous_neg.continuousOn
  refine ⟨⟨h.first.comp hc hm, h.second.comp hc hm, (h.normal.comp hc hm).neg,
    fun s hs => (norm_neg _).trans (h.unit _ (hm hs)), ?_⟩,
    fun _ hs => h.ne _ (hm hs), ?_⟩
  · intro s hs
    rw [inner_neg_left, h.orthogonal _ (hm hs), neg_zero]
  · intro s hs
    obtain ⟨v, w, hv, hw, hp⟩ := h.velocity _ (hm hs)
    have hd : HasDerivWithinAt (fun t => -t) (-1) (Icc (-b) (-a)) s :=
      hasDerivWithinAt_neg _ _
    refine ⟨-v, -w, (hv.scomp s hd hm).congr_deriv (neg_one_smul ℝ v),
      (hw.scomp s hd hm).congr_deriv (neg_one_smul ℝ w), ?_⟩
    simpa only [inner_neg_left, inner_neg_right, neg_neg] using hp

variable {G : Set Pt}

theorem join {C D m : ℝ → Pt} {c d : ℝ} (k : Motion C D m (Icc c d))
    (hab : a < b) (hcd : c < d) (hn : n b = m c)
    (he : openSegment ℝ (A b) (B b) = openSegment ℝ (C c) (D c))
    (hG : ∀ s ∈ Icc a b, openSegment ℝ (A s) (B s) ⊆ G)
    (hG' : ∀ s ∈ Icc c d, openSegment ℝ (C s) (D s) ⊆ G) :
    openSegment ℝ (A b) (B b) ⊆ interior G ∧ openSegment ℝ (C c) (D c) ⊆ interior G := by
  have hl := h.openSegment_subset_interior_of_join k (Icc_mem_nhdsLE hab)
    (Icc_mem_nhdsGE hcd) hn he hG hG'
  exact ⟨hl, he ▸ hl⟩

theorem interior_on_Icc (hG : ∀ t ∈ Icc a b, openSegment ℝ (A t) (B t) ⊆ G)
    (ha : openSegment ℝ (A a) (B a) ⊆ interior G)
    (hb : openSegment ℝ (A b) (B b) ⊆ interior G) {s : ℝ} (hs : s ∈ Icc a b) :
    openSegment ℝ (A s) (B s) ⊆ interior G := by
  rcases hs.1.eq_or_lt with rfl | hl
  · exact ha
  rcases hs.2.eq_or_lt with rfl | hr
  · exact hb
  exact h.openSegment_subset_interior (Icc_mem_nhds hl hr) hG

end DelaunayChains.LabelExtension.LocalSweep.Motion
