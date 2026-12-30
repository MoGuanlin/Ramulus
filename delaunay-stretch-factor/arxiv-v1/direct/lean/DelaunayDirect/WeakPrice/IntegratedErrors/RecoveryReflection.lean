module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryMeasures
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open Set MeasureTheory

variable {n : ℕ}

theorem edgeDensity_rev (i : Fin n) (x : ℝ) :
    edgeDensity i.rev (1 - x) = edgeDensity i x := by
  have hi : i.val ≤ n - 1 := by omega
  have hr : i.rev.val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  rw [edgeDensity, edgeDensity, hr, Nat.choose_symm hi, Nat.sub_sub_self hi,
    sub_sub_cancel, mul_comm ((1 - x) ^ _)]

private theorem measurePreserving_reflect_unit :
    MeasurePreserving (fun x : ℝ => 1 - x)
      (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) := by
  simpa only [preimage_const_sub_Icc, sub_self, sub_zero] using
    (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Icc (a := 0) (b := 1))

theorem map_reflect_edgeLaw (i : Fin n) :
    (edgeLaw i).map (fun x => 1 - x) = edgeLaw i.rev := by
  have hr := measurePreserving_reflect_unit
  ext s hs
  rw [Measure.map_apply hr.measurable hs, edgeLaw, edgeLaw,
    withDensity_apply _ (hr.measurable hs), withDensity_apply _ hs,
    ← hr.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft 1) _ s]
  simp only [edgeDensity_rev]

theorem map_reflect_nodeLaw (hn : 0 < n) (j : Fin (n + 1)) :
    (nodeLaw j).map (fun x => 1 - x) = nodeLaw j.rev := by
  have hr : j.rev.val = n - j.val := by rw [Fin.val_rev]; omega
  unfold nodeLaw
  split
  · rw [dite_eq_left (by omega : 0 < j.rev.val ∧ j.rev.val < n), map_reflect_edgeLaw]
    apply congrArg edgeLaw
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · rw [dite_eq_right (by omega), Measure.map_dirac, unitNode_rev hn]

theorem measurePreserving_reflect_nodeLaw (hn : 0 < n) (j : Fin (n + 1)) :
    MeasurePreserving (fun x => 1 - x) (nodeLaw j) (nodeLaw j.rev) :=
  ⟨measurePreserving_reflect_unit.measurable, map_reflect_nodeLaw hn j⟩

section Transverse

variable (hn : 0 < n) (ρ : Measure ℝ) [SFinite ρ] (j h : Fin (n + 1))

theorem measurableEmbedding_reflect_transverse :
    MeasurableEmbedding (fun u : ℝ × ℝ × ℝ => (u.1, 1 - u.2.1, 1 - u.2.2)) :=
  let r := MeasurableEquiv.subLeft (1 : ℝ)
  ((MeasurableEquiv.refl ℝ).prodCongr (r.prodCongr r)).measurableEmbedding

include hn

theorem measurePreserving_reflect_transverse :
    MeasurePreserving (fun u : ℝ × ℝ × ℝ => (u.1, 1 - u.2.1, 1 - u.2.2))
      (ρ.prod ((nodeLaw j).prod (nodeLaw h)))
      (ρ.prod ((nodeLaw j.rev).prod (nodeLaw h.rev))) :=
  (MeasurePreserving.id ρ).prod
    ((measurePreserving_reflect_nodeLaw hn j).prod (measurePreserving_reflect_nodeLaw hn h))

theorem integral_reflect_transverse (g : ℝ × ℝ × ℝ → ℝ) :
    ∫ u, g (u.1, 1 - u.2.1, 1 - u.2.2) ∂ρ.prod ((nodeLaw j).prod (nodeLaw h)) =
      ∫ u, g u ∂ρ.prod ((nodeLaw j.rev).prod (nodeLaw h.rev)) :=
  (measurePreserving_reflect_transverse hn ρ j h).integral_comp
    measurableEmbedding_reflect_transverse g

theorem integral_reverse_transverse (f : Params → ℝ) :
    ∫ u, f (u.1, -(2 * u.2.1 - 1), 1 - u.2.2) ∂ρ.prod ((nodeLaw j).prod (nodeLaw h)) =
      ∫ u, f (u.1, 2 * u.2.1 - 1, u.2.2) ∂ρ.prod ((nodeLaw j.rev).prod (nodeLaw h.rev)) := by
  have hlabel (y : ℝ) : 2 * (1 - y) - 1 = -(2 * y - 1) := by ring
  simpa only [hlabel] using integral_reflect_transverse hn ρ j h
    (fun u => f (u.1, 2 * u.2.1 - 1, u.2.2))

end Transverse

theorem tvDist_map_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {e : α → β} (he : MeasurableEmbedding e) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have ht : IsHahnDecomposition (μ.map e) (ν.map e) (e '' s) := by
    refine ⟨he.measurableSet_image' hs.measurableSet, ?_, ?_⟩
    · rw [he.restrict_map, he.restrict_map, preimage_image_eq _ he.injective]
      exact Measure.map_mono hs.le_on he.measurable
    · rw [he.restrict_map, he.restrict_map, preimage_compl, preimage_image_eq _ he.injective]
      exact Measure.map_mono hs.ge_on_compl he.measurable
  rw [ht.tvDist_eq, hs.tvDist_eq]
  simp only [measureReal_def, he.map_apply, preimage_compl, preimage_image_eq _ he.injective]

theorem tvDist_edgeLaw_nodeLaw_rev (i : Fin n) (j : Fin (n + 1)) :
    tvDist (edgeLaw i.rev) (nodeLaw j.rev) = tvDist (edgeLaw i) (nodeLaw j) := by
  rw [← map_reflect_edgeLaw, ← map_reflect_nodeLaw i.pos]
  exact tvDist_map_embedding _ _ (measurableEmbedding_subLeft 1)

theorem tvDist_edgeLaw_nodeLaw_succ (i : Fin n) :
    tvDist (edgeLaw i) (nodeLaw i.succ) = tvDist (edgeLaw i.rev) (nodeLaw i.rev.castSucc) := by
  rw [← Fin.rev_succ, tvDist_edgeLaw_nodeLaw_rev]

theorem tvDist_edgeLaw_nodeLaw_zero (i : Fin n) :
    tvDist (edgeLaw i) (nodeLaw (0 : Fin (n + 1))) = 2 := by
  have h := mutuallySingular_dirac_of_measure_eq_zero
    (edgeLaw_absolutelyContinuous i (measure_singleton (0 : ℝ)))
  rw [nodeLaw_zero, tvDist_of_mutuallySingular h.symm, probReal_univ, probReal_univ,
    one_add_one_eq_two]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
