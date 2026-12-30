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

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace JumpPropagation

variable {p : List Bool}

def prescribed (u : Row p) (a : Fin (p.length + 1)) : Xi p →ₗ[ℝ] ℝ :=
  (Variations.base p u).ratio a • (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (propagate u a)

theorem prescribed_apply (u : Row p) (a : Fin (p.length + 1)) (ξ : Xi p) :
    prescribed u a ξ = (Variations.base p u).ratio a * (propagate u a ξ).1 := rfl

def weightedInc (u : Row p) (ξ : Xi p) (i : Fin p.length) : ℝ :=
  (recover u ξ i.castSucc).1 * (Variations.base p u).inc i

def scaledLabel (u : Row p) (ξ : Xi p) : Fin (p.length + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 fun i d =>
    if p[i] then
      if groupEnd u (groupOf u i.succ) = i.succ then prescribed u i.succ ξ
      else d - weightedInc u ξ i
    else d

theorem label_entry (u : Row p) (ξ : Xi p) : scaledLabel u ξ 0 = 0 := rfl

theorem label_trial (u : Row p) (ξ : Xi p) (j : Trial p) :
    scaledLabel u ξ j.1.succ = scaledLabel u ξ j.1.castSucc := by
  simp only [scaledLabel, Fin.induction_succ, j.2, Bool.false_eq_true, ite_false]

theorem label_face (u : Row p) (ξ : Xi p) {i : Fin p.length} (hi : p[i] = true) :
    scaledLabel u ξ i.succ =
      if groupEnd u (groupOf u i.succ) = i.succ then prescribed u i.succ ξ
      else scaledLabel u ξ i.castSucc - weightedInc u ξ i := by
  simp only [scaledLabel, Fin.induction_succ, hi, ite_true]

theorem continuous_scaledLabel (u : Row p) (a : Fin (p.length + 1)) :
    Continuous (fun ξ => scaledLabel u ξ a) := by
  induction a using Fin.induction with
  | zero => exact continuous_const
  | succ i ih =>
    cases hi : p[i] with
    | false =>
      have he (ξ) : scaledLabel u ξ i.succ = scaledLabel u ξ i.castSucc :=
        label_trial u ξ ⟨i, hi⟩
      simpa only [he] using ih
    | true =>
      simp only [label_face u _ hi]
      by_cases he : groupEnd u (groupOf u i.succ) = i.succ
      · simp only [he, ite_true]
        exact (prescribed u i.succ).continuous_of_finiteDimensional
      · simp only [he, ite_false]
        have hw := continuous_radius.comp (continuous_propagate u i.castSucc)
        exact ih.sub (hw.mul continuous_const)

def labeled (u : Row p) (ξ : Xi p) : Row p := fun a =>
  let r := recover u ξ a
  (r.1, r.2.1, r.2.2.1, scaledLabel u ξ a / r.1, r.2.2.2.2)

theorem labeled_D {u : Row p} {ξ : Xi p} {a : Fin (p.length + 1)}
    (hw : 0 < (recover u ξ a).1) :
    D (decode (labeled u ξ a)) = scaledLabel u ξ a :=
  mul_div_cancel₀ _ hw.ne'

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem saturated_trial_iff (j : Trial p) :
    |(Variations.base p u).ratio j.1.castSucc| = 1 ↔
      (decode (u j.1.castSucc)).2.IsSaturated ∧ (decode (u j.1.succ)).2.IsSaturated := by
  have test (a) (ha : a ≠ 0) (hb : a ≠ Fin.last p.length) :
      |(Variations.base p u).ratio a| = 1 ↔ (decode (u a)).2.IsSaturated := by
    have hs := h.interior_at a ha hb
    have hp := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
    change |(decode (u a)).2.e / sin (decode (u a)).2.t| = 1 ↔ _
    rw [abs_div, abs_of_pos hp, div_eq_iff hp.ne', one_mul, PhysState.IsSaturated, and_iff_right hs]
  obtain ⟨ha, hb, _⟩ := h.trial_cuts j
  rw [← test _ ha j.1.castSucc_ne_last, ← test _ j.1.succ_ne_zero hb,
    h.base_allowed.common _ j.2, and_self]

theorem label_end (ξ : Xi p) (g : FaceGroup u) :
    scaledLabel u ξ (groupEnd u g) = prescribed u (groupEnd u g) ξ := by
  obtain ⟨i, hm, he, _⟩ := h.group_last g
  rw [← he, label_face u ξ (mem_groupFaces.mp hm).1, he, groupOf_end, ite_eq_left rfl]

theorem label_apices (ξ : Xi p) :
    scaledLabel u ξ 0 = 0 ∧ scaledLabel u ξ (Fin.last p.length) = 0 := by
  refine ⟨label_entry .., (h.label_end ξ none).trans ?_⟩
  rw [prescribed_apply, groupEnd, h.base_allowed.apices.2, zero_mul]

theorem label_saturated (ξ : Xi p) (j : Saturated u) :
    let i := j.1.1
    let σ := (Variations.base p u).ratio i.castSucc
    (σ = 1 ∨ σ = -1) ∧
      scaledLabel u ξ i.castSucc = σ * (propagate u i.castSucc ξ).1 ∧
      scaledLabel u ξ i.succ = σ * (propagate u i.succ ξ).1 ∧
      scaledLabel u ξ i.succ = prescribed u i.succ ξ := by
  have left : scaledLabel u ξ j.1.1.castSucc = prescribed u j.1.1.castSucc ξ :=
    h.label_end ξ (some j)
  refine ⟨(abs_eq zero_le_one).mp j.2, left, ?_, ?_⟩
  · rw [label_trial u ξ j.1, trial u ξ j.1]
    exact left
  · rw [label_trial u ξ j.1, left, prescribed_apply, prescribed_apply,
      h.base_allowed.common _ j.1.2, trial u ξ j.1]

theorem label_start (ξ : Xi p) (g : FaceGroup u) :
    scaledLabel u ξ (groupStart u g) = prescribed u (groupStart u g) ξ := by
  rcases groupStart_cases u g with e | ⟨j, e⟩
  · rw [e, label_entry, prescribed_apply, h.base_allowed.apices.1, zero_mul]
  · rw [e]
    exact (h.label_saturated ξ j).2.2.2

theorem prescribed_base (a : Fin (p.length + 1)) :
    prescribed u a (base u) = D (decode (u a)) := by
  rw [prescribed_apply, h.propagate_base]
  change (Variations.base p u).ratio a * ((u a).1 * sin ((Variations.base p u).t a)) = _
  rw [mul_left_comm, (h.ratio_at a).2]
  rfl

variable (hV : 159 / 100 ≤ V)
include hV

theorem label_base (a : Fin (p.length + 1)) :
    scaledLabel u (base u) a = D (decode (u a)) := by
  induction a using Fin.induction with
  | zero =>
    change 0 = (start u).1 * (start u).2.e
    rw [h.isEntry.2.2.2.1, mul_zero]
  | succ i ih =>
    obtain ⟨hm, hd⟩ := step_at h.path i
    cases hi : p[i] with
    | false =>
      rw [hi, step] at hm
      rw [label_trial u _ ⟨i, hi⟩, ih]
      exact (ClosedTrial.equations (h.shortest.move hm).1).label
    | true =>
      rw [label_face u _ hi]
      split
      · exact h.prescribed_base _
      rw [hi, step] at hd
      have hw : (u i.castSucc).1 = (u i.succ).1 := congrArg (fun a : Endpoint => a.1) hd
      have ha := h.face_alpha_at hV hi
      rw [ih, weightedInc, h.recover_base]
      dsimp only [D, decode, Variations.base, PhysState.alpha] at ha ⊢
      rw [← hw, ← mul_sub]
      exact congrArg ((u i.castSucc).1 * ·) (by linarith only [ha])

theorem labeled_base : labeled u (base u) = u := by
  funext a
  simp only [labeled, h.recover_base, h.label_base hV, D, decode,
    mul_div_cancel_left₀ _ (h.cut_weight_pos a).ne']

theorem labeled_limit : Tendsto (labeled u) (𝓝 (base u)) (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun a => ?_
  have hr := h.recover_limit.apply_nhds a
  have he := ((continuous_scaledLabel u a).tendsto (base u)).div hr.fst_nhds
    (h.cut_weight_pos a).ne'
  rw [h.label_base hV, D, decode, mul_div_cancel_left₀ _ (h.cut_weight_pos a).ne'] at he
  exact hr.fst_nhds.prodMk_nhds (hr.snd_nhds.fst_nhds.prodMk_nhds
    (hr.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds
      (he.prodMk_nhds hr.snd_nhds.snd_nhds.snd_nhds.snd_nhds)))

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
