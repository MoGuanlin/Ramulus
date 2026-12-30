module

public import DelaunayDirect.GPMotion.LowerEnvelope

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {ι : Type*} [Fintype ι] {p : ι → Pt} {x : Pt} {w : ι → ℝ}

namespace LiftPlane

variable {L : LiftPlane}

theorem eval_sum (L : LiftPlane) (p : ι → Pt) (hs : ∑ i, w i = 1) :
    L.eval (∑ i, w i • p i) = ∑ i, w i * L.eval (p i) := by
  simp only [eval, inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hs, one_mul, Finset.mul_sum]
  exact congrArg (· + L.a) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem compare_liftCost (hL : L.Below (Set.range p)) (hw : w ∈ feasibleWeights p x) :
    L.eval x ≤ liftCost p w ∧
      (L.eval x = liftCost p w ↔ ∀ i, 0 < w i → p i ∈ L.contacts (Set.range p)) := by
  have hle (i) (_ : i ∈ Finset.univ) : w i * L.eval (p i) ≤ w i * height (p i) :=
    mul_le_mul_of_nonneg_left (hL _ (Set.mem_range_self i)) (hw.1 i)
  rw [← hw.2.2, eval_sum _ _ hw.2.1, liftCost]
  refine ⟨Finset.sum_le_sum hle, (Finset.sum_eq_sum_iff_of_le hle).trans ?_⟩
  constructor
  · exact fun he i hi => ⟨Set.mem_range_self i, mul_left_cancel₀ hi.ne' (he i (Finset.mem_univ i))⟩
  · intro h i _
    rcases (hw.1 i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    · rw [(h i hi).2]

theorem le_lowerEnvelope (hL : L.Below (Set.range p)) (hx : x ∈ convexHull ℝ (Set.range p)) :
    L.eval x ≤ lowerEnvelope p x := by
  obtain ⟨w, hw, he⟩ := (isLeast_lowerEnvelope hx).1
  exact (compare_liftCost hL hw).1.trans_eq he

theorem lowerEnvelope_eq_of_mem (hL : L.Below (Set.range p))
    (hx : x ∈ convexHull ℝ (L.contacts (Set.range p))) :
    lowerEnvelope p x = L.eval x := by
  obtain ⟨w, hw, hc⟩ := exists_feasibleWeights_on (contacts_subset _ _) hx
  exact ((lowerEnvelope_le hw).trans_eq ((compare_liftCost hL hw).2.mpr hc).symm).antisymm
    (le_lowerEnvelope hL (convexHull_mono (contacts_subset _ _) hx))

theorem lowerEnvelope_eq_iff (hL : L.Below (Set.range p)) (hx : x ∈ convexHull ℝ (Set.range p)) :
    lowerEnvelope p x = L.eval x ↔ x ∈ convexHull ℝ (L.contacts (Set.range p)) := by
  refine ⟨fun he => ?_, lowerEnvelope_eq_of_mem hL⟩
  obtain ⟨w, hw, hc⟩ := (isLeast_lowerEnvelope hx).1
  exact mem_convexHull_of_feasibleWeights hw ((compare_liftCost hL hw).2.mp (hc.trans he).symm)

end LiftPlane

open LiftPlane

theorem lowerEnvelope_site (p : ι → Pt) (i : ι) : lowerEnvelope p (p i) = height (p i) := by
  obtain ⟨hL, he⟩ := tangent (Set.range p) (Set.mem_range_self i)
  have hi : p i ∈ (radial (p i) 0).contacts (Set.range p) := by rw [he]; exact rfl
  exact (lowerEnvelope_eq_of_mem hL (subset_convexHull ℝ _ hi)).trans hi.2

theorem minimizing_weights_site (hp : Function.Injective p) {i : ι}
    (hw : w ∈ feasibleWeights p (p i)) (hc : liftCost p w = lowerEnvelope p (p i)) :
    w i = 1 ∧ ∀ j, j ≠ i → w j = 0 := by
  obtain ⟨hL, he⟩ := tangent (Set.range p) (Set.mem_range_self i)
  have hi : p i ∈ (radial (p i) 0).contacts (Set.range p) := by rw [he]; exact rfl
  have h := (compare_liftCost hL hw).2.mp (hi.2.trans (hc.trans (lowerEnvelope_site p i)).symm)
  rw [he] at h
  have hz (j) (hj : j ≠ i) : w j = 0 :=
    (le_of_not_gt fun hpos => hj (hp (h j hpos))).antisymm (hw.1 j)
  refine ⟨?_, hz⟩
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => hz j hj)).symm.trans hw.2.1

end DelaunayDirect.GPMotion
