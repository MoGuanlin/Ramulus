import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.DirectionDerivatives
import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.SuffixPrices
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceMoments
import DelaunayDirect.MinimalFailure.FaceDifferential
import DelaunayDirect.MinimalFailure.TightGuard
import DelaunayDirect.MinimalFailure.FaceInterpolation
import DelaunayDirect.MinimalFailure.TightResidual
import DelaunayDirect.MinimalFailure.JumpPropagation
import DelaunayDirect.MinimalFailure.JumpPolar
import DelaunayDirect.MinimalFailure.JumpReconstruction
import DelaunayDirect.MinimalFailure.JumpGroups
import DelaunayDirect.MinimalFailure.JumpLabels
import DelaunayDirect.MinimalFailure.JumpFeasibility

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace JumpPropagation

variable {p : List Bool} {u : Row p} {ξ : Xi p} {g : FaceGroup u} {i : Fin p.length}

def boundary (u : Row p) (g : FaceGroup u) : Xi p →ₗ[ℝ] ℝ :=
  prescribed u (groupEnd u g) - prescribed u (groupStart u g)

def groupResidual (u : Row p) (g : FaceGroup u) (ξ : Xi p) : ℝ :=
  (∑ i ∈ groupFaces u g, weightedInc u ξ i) + boundary u g ξ

def faceResidual (u : Row p) (ξ : Xi p) (i : Fin p.length) : ℝ :=
  weightedInc u ξ i + (scaledLabel u ξ i.succ - scaledLabel u ξ i.castSucc)

theorem label_telescope (u : Row p) (ξ : Xi p) (g : FaceGroup u) :
    (∑ i ∈ groupFaces u g, (scaledLabel u ξ i.succ - scaledLabel u ξ i.castSucc)) =
      scaledLabel u ξ (groupEnd u g) - scaledLabel u ξ (groupStart u g) := by
  let s := groupStart u g
  let e := groupEnd u g
  have se : s ≤ e := (groupStart_spec u g).2 _ (groupOf_end u g)
  let F (a) := scaledLabel u ξ (max s (min a e))
  have left (a) (ha : a ≤ s) : F a = scaledLabel u ξ s := by
    simp only [F, min_eq_left (ha.trans se), max_eq_left ha]
  have right (a) (ha : e ≤ a) : F a = scaledLabel u ξ e := by
    simp only [F, min_eq_right ha, max_eq_right se]
  have inside (i : Fin p.length) (lo : s ≤ i.castSucc) (hi : i.succ ≤ e) :
      F i.succ - F i.castSucc = scaledLabel u ξ i.succ - scaledLabel u ξ i.castSucc := by
    simp only [F, min_eq_left hi, min_eq_left (i.castSucc_le_succ.trans hi),
      max_eq_right lo, max_eq_right (lo.trans i.castSucc_le_succ)]
  calc
    _ = ∑ i ∈ groupFaces u g, (F i.succ - F i.castSucc) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨_, lo, up⟩ := groupFaces_iff.mp hi
      exact (inside i lo up).symm
    _ = ∑ i : Fin p.length, (F i.succ - F i.castSucc) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hn => ?_
      rcases Fin.succ_le_or_le_castSucc s i with lo | lo
      · rw [left _ lo, left _ (i.castSucc_le_succ.trans lo), sub_self]
      rcases Fin.succ_le_or_le_castSucc e i with up | up
      · have ht := Bool.eq_false_of_not_eq_true fun h => hn (groupFaces_iff.mpr ⟨h, lo, up⟩)
        rw [inside i lo up, label_trial u ξ ⟨i, ht⟩, sub_self]
      · rw [right _ (up.trans i.castSucc_le_succ), right _ up, sub_self]
    _ = F (Fin.last p.length) - F 0 := by
      rw [Finset.sum_sub_distrib]
      linear_combination (Fin.sum_univ_castSucc F) - (Fin.sum_univ_succ F)
    _ = _ := by rw [right _ (Fin.le_last _), left _ (Fin.zero_le _)]

theorem faceResidual_zero (ξ : Xi p) (hi : i ∈ groupFaces u g) (he : i.succ ≠ groupEnd u g) :
    faceResidual u ξ i = 0 := by
  obtain ⟨hf, hg⟩ := mem_groupFaces.mp hi
  rw [faceResidual, label_face u ξ hf, hg, ite_eq_right (Ne.symm he)]
  ring

theorem faceResidual_eq (hr : Reconstructed u ξ (labeled u ξ)) (hi : p[i] = true) :
    let r := labeled u ξ
    faceResidual u ξ i =
      (r i.castSucc).1 * ((decode (r i.succ)).2.alpha - (decode (r i.castSucc)).2.alpha) := by
  have hd (a) : D (decode (labeled u ξ a)) = scaledLabel u ξ a :=
    labeled_D (u := u) (ξ := ξ) (a := a) (hr.bounds.weight a)
  have hw := (hr.face i hi).1
  rw [faceResidual, ← hd, ← hd]
  simp only [weightedInc, Variations.base, PhysState.alpha, D, decode, labeled] at hw ⊢
  have orient (a) : (recover u ξ a).2.1 = (u a).2.1 := hr.orient a
  rw [← hw, orient, orient]
  ring

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem residual_sum (ξ : Xi p) (g : FaceGroup u) :
    (∑ i ∈ groupFaces u g, faceResidual u ξ i) = groupResidual u g ξ := by
  simp only [faceResidual, Finset.sum_add_distrib, label_telescope, h.label_end, h.label_start,
    groupResidual, boundary, LinearMap.sub_apply]

theorem last_residual (ξ : Xi p) (g : FaceGroup u) :
    ∃ i ∈ groupFaces u g, i.succ = groupEnd u g ∧ faceResidual u ξ i = groupResidual u g ξ ∧
      (∑ j ∈ groupFaces u g, |faceResidual u ξ j|) = |groupResidual u g ξ| := by
  obtain ⟨i, hi, he, _⟩ := h.group_last g
  have hz (j) (hj : j ∈ groupFaces u g) (ne : j ≠ i) : faceResidual u ξ j = 0 :=
    faceResidual_zero ξ hj (by rw [← he]; exact mt Fin.succ_inj.mp ne)
  have eq := (Finset.sum_eq_single_of_mem i hi hz).symm.trans (h.residual_sum ξ g)
  refine ⟨i, hi, he, eq, ?_⟩
  rw [Finset.sum_eq_single_of_mem i hi, eq]
  exact fun j hj ne => by rw [hz j hj ne, abs_zero]

theorem residual_base (hV : 159 / 100 ≤ V) (g : FaceGroup u) :
    groupResidual u g (base u) = 0 := by
  have hr := ((h.labeled_near hV).self_of_nhds h.jump_constraints).1
  rw [← h.residual_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hf := (mem_groupFaces.mp hi).1
  rw [faceResidual_eq hr hf, h.labeled_base hV, h.face_alpha_at hV hf, sub_self, mul_zero]

end ProjectedMaximum

namespace JumpPropagation

variable {p : List Bool} {u : Row p} {ξ : Xi p} {i : Fin p.length}

def groupDecrease (u : Row p) (g : FaceGroup u) (ξ : Xi p) : ℝ :=
  ∑ i ∈ groupFaces u g, decrease u i * (recover u ξ i.castSucc).1

def branchSign (b : Bool) : ℝ := if b then 1 else -1

def branch (V : ℝ) (u : Row p) (η : FaceGroup u → Bool) (ξ : Xi p) : ℝ :=
  (∑ g, ((∑ i ∈ groupFaces u g,
    (decrease u i + branchSign (η g) * (Variations.base p u).inc i) * (recover u ξ i.castSucc).1) +
      branchSign (η g) * boundary u g ξ)) - V * directionSum u sin ξ

theorem branch_eq (V : ℝ) (u : Row p) (η : FaceGroup u → Bool) (ξ : Xi p) :
    branch V u η ξ = (∑ g, (groupDecrease u g ξ + branchSign (η g) * groupResidual u g ξ)) -
      V * directionSum u sin ξ := by
  unfold branch groupDecrease groupResidual
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold weightedInc; ring

theorem faceContrib_eq (hr : Reconstructed u ξ (labeled u ξ)) (hi : p[i] = true) :
    (AngleVariation.moveAt (labeled u ξ) i).faceContrib =
      decrease u i * (recover u ξ i.castSucc).1 - |faceResidual u ξ i| := by
  rw [AngleVariation.moveAt, hi, step, MoveStep.faceContrib, faceGain, (hr.face i hi).2.2.1,
    mul_sub, faceResidual_eq hr hi, abs_mul, abs_of_pos (hr.bounds.weight _),
    mul_comm (decrease u i)]
  rfl

theorem total_faces (r : Row p) : totalFaceGain (moves p r) =
    ∑ i : Fin p.length with p[i] = true, (AngleVariation.moveAt r i).faceContrib := by
  have eq := AngleVariation.sum_from MoveStep.faceContrib totalFaceGain rfl
    (fun _ _ => rfl) r 0
  simp only [Nat.zero_le, ite_true, List.drop_zero] at eq
  rw [← eq]
  symm
  refine Finset.sum_filter_of_ne fun i _ hn => Bool.eq_true_of_not_eq_false fun ht => hn ?_
  rw [AngleVariation.moveAt, ht, step, MoveStep.faceContrib]

theorem least_branch (V : ℝ) (u : Row p) (ξ : Xi p) :
    IsLeast (Set.range fun η => branch V u η ξ)
      ((∑ g, (groupDecrease u g ξ - |groupResidual u g ξ|)) - V * directionSum u sin ξ) := by
  refine ⟨⟨fun g => decide (groupResidual u g ξ ≤ 0), ?_⟩, ?_⟩
  · simp only [branch_eq]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [branchSign, decide_eq_true_eq]
    split
    · rename_i hn
      rw [one_mul, abs_of_nonpos hn, sub_neg_eq_add]
    · rename_i hp
      rw [neg_one_mul, abs_of_pos (lt_of_not_ge hp), sub_eq_add_neg]
  · rintro _ ⟨η, rfl⟩
    simp only [branch_eq]
    refine sub_le_sub (Finset.sum_le_sum fun g _ => ?_) le_rfl
    rw [sub_eq_add_neg]
    refine add_le_add le_rfl ?_
    cases η g with
    | true =>
      rw [show branchSign true = 1 from rfl, one_mul]
      exact (abs_le.mp le_rfl).1
    | false =>
      rw [show branchSign false = -1 from rfl, neg_one_mul]
      exact neg_le_neg (le_abs_self _)

end JumpPropagation

namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem excess_groups {ξ : Xi p} (hr : Reconstructed u ξ (labeled u ξ)) :
    let r := labeled u ξ
    E V (start r) (moves p r) (finish r) =
      (∑ g, (groupDecrease u g ξ - |groupResidual u g ξ|)) - V * directionSum u sin ξ := by
  dsimp only [E, X]
  rw [hr.moment_eq, total_faces, ← sum_groups u]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨_, _, _, _, hpen⟩ := h.last_residual ξ g
  rw [groupDecrease, ← hpen, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ hi => faceContrib_eq hr (mem_groupFaces.mp hi).1

variable (hV : 159 / 100 ≤ V)
include hV

theorem branch_base (η : FaceGroup u → Bool) :
    branch V u η (base u) = E V (start u) (moves p u) (finish u) := by
  have eq := h.excess_groups ((h.labeled_near hV).self_of_nhds h.jump_constraints).1
  rw [h.labeled_base hV] at eq
  simp only [eq, branch_eq, h.residual_base hV, abs_zero, sub_zero, mul_zero, add_zero]

theorem jump_minimum_near :
    ∀ᶠ ξ in 𝓝 (base u), constraints u ξ = (0, 0, 1) →
      let r := labeled u ξ
      NormalizedWord p (start r) (moves p r) (finish r) ∧
      xiSq (start r) (moves p r) = sumSquares ξ ∧
      X (start r) (moves p r) (finish r) = directionSum u sin ξ ∧
      IsLeast (Set.range fun η => branch V u η ξ) (E V (start r) (moves p r) (finish r)) := by
  filter_upwards [h.labeled_near hV] with ξ hc eq
  obtain ⟨hr, _, hn⟩ := hc eq
  refine ⟨hn, hr.xiSq_eq, hr.moment_eq sin, ?_⟩
  rw [h.excess_groups hr]
  exact least_branch V u ξ

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
