import DelaunayChains.LimitFigure
import DelaunayChains.MeshLimit.RegularArcs

noncomputable section

namespace DelaunayChains.FigureMesh

open Set LimitFigure
open MeshLimit (RegularArc)

def onArm (left : Bool) (z : ℂ) : ℂ := bif left then pointStar z else z

variable {N : LimitFigureBounds} (p : RunTemplates N)

section Projection

variable {a b : ℝ} {z v : ℝ → ℂ} {F d : ℝ → ℝ}

def projectedArc (left : Bool) (h : IsArclengthLabel a b z F v d) : RegularArc where
  a := a
  b := b
  point t := toPt (onArm left (z t))
  velocity t := toPt (onArm left (v t))
  hasDeriv t ht := by
    cases left
    · exact hasDerivWithinAt_toPt (h.velocity t ht)
    · exact hasDerivWithinAt_toPt (h.reflected ht).1
  continuous_velocity := by
    apply toPt.continuous.comp_continuousOn
    cases left
    · exact h.continuous_velocity
    · exact (Complex.continuous_conj.comp_continuousOn h.continuous_velocity).neg
  regular t ht := by
    apply norm_pos_iff.mp
    rw [toPt.norm_map]
    cases left
    · exact h.speed_pos ht
    · exact (h.reflected ht).2.2.2

theorem projectedArc_labelBound (hinj : InjOn Prod.fst p.figureSites) (left : Bool)
    (h : IsArclengthLabel a b z F v d) (hF : ∀ t ∈ Icc a b, p.F (toPt (z t)) = F t) :
    (projectedArc left h).LabelBound p.F := by
  intro s t hst hsub
  have hs : s ∈ Icc a b := hsub (left_mem_Icc.mpr hst)
  have ht : t ∈ Icc a b := hsub (right_mem_Icc.mpr hst)
  apply le_of_eq
  cases left
  · have hle := h.strictMonoOn.monotoneOn hs ht hst
    simp only [projectedArc, onArm, Bool.cond_false, toPt.norm_map,
      hF s hs, hF t ht, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.label_sub_eq_integral hs ht hst
  · have href (u : ℝ) (hu : u ∈ Icc a b) : p.F (toPt (pointStar (z u))) = -F u := by
      rw [← mapPt_toPt, p.F_reflection hinj, hF u hu]
    simp only [projectedArc, onArm, Bool.cond_true, toPt.norm_map, href s hs, href t ht]
    exact h.reflected_arclength hs ht hst

end Projection

def shortArc (i : Bool × Option ℕ) : RegularArc :=
  match i.2 with
  | none => projectedArc i.1 p.isRun_M.short_speed
  | some l => projectedArc i.1 (p.placedAU_speed l)

def longArc (i : Bool × Option ℕ) : RegularArc :=
  match i.2 with
  | none => projectedArc i.1 p.isRun_M.long_speed
  | some l => projectedArc i.1 (p.placedYU_speed l)

def fanArc : Option (Bool × ℕ) → RegularArc
  | none => projectedArc false (central_speed N)
  | some (left, l) => projectedArc left (p.placedSwitch_speed l)

def fanApex : Option (Bool × ℕ) → Pt
  | none => toPt Qf
  | some (left, l) => toPt (onArm left (p.place l p.E))

variable (hinj : InjOn Prod.fst p.figureSites)
include hinj

theorem shortArc_bound (i : Bool × Option ℕ) : (shortArc p i).LabelBound p.F := by
  rcases i with ⟨left, _ | l⟩
  · exact projectedArc_labelBound p hinj left p.isRun_M.short_speed
      (fun _ hx => (p.F_M hinj hx).1)
  · exact projectedArc_labelBound p hinj left (p.placedAU_speed l)
      (fun _ hx => (p.F_placedU hinj l hx).1)

theorem longArc_bound (i : Bool × Option ℕ) : (longArc p i).LabelBound p.F := by
  rcases i with ⟨left, _ | l⟩
  · exact projectedArc_labelBound p hinj left p.isRun_M.long_speed
      (fun _ hx => (p.F_M hinj hx).2)
  · exact projectedArc_labelBound p hinj left (p.placedYU_speed l)
      (fun _ hx => (p.F_placedU hinj l hx).2)

theorem fanArc_bound (i : Option (Bool × ℕ)) : (fanArc p i).LabelBound p.F := by
  rcases i with _ | ⟨left, l⟩
  · exact projectedArc_labelBound p hinj false (central_speed N)
      (fun _ hs => (p.F_central hinj hs).2)
  · exact projectedArc_labelBound p hinj left (p.placedSwitch_speed l)
      (fun _ hθ => (p.F_placedSwitch hinj l hθ).2)

end DelaunayChains.FigureMesh
