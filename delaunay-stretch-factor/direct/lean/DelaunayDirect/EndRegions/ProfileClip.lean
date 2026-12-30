import DelaunayDirect.EndRegions.ProfileTimeBounds
import DelaunayDirect.EndRegions.StationaryCoordinates

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {a b c r : ℝ} {V : ℝ → ℝ}

lemma stripG_eq_comp_max (he : V (r0_of a) = c * cos (r0_of a) - 1) :
    stripG a c V = G_of c V ∘ (fun x => max (r0_of a) x) := by
  funext x
  rw [stripG, Function.comp_apply]
  rcases lt_or_ge x (r0_of a) with hx | hx
  · rw [ite_eq_left hx, max_eq_left hx.le, G_of, he]
    ring
  rw [ite_eq_right hx.not_gt, max_eq_right hx]

lemma stripG_slope_within (hV : IsRegularODE a c (Icc (r0_of a) b) V)
    (hr : r ∈ Icc (r0_of a) b) :
    HasDerivWithinAt (stripG a c V) (c * sin r + odeRHS c r (V r)) (Icc (r0_of a) b) r :=
  (profileG_slope_within (hV.2 r hr).2).congr_of_mem
    (fun _ hx => ite_eq_right hx.1.not_gt) hr

theorem stripG_pos_lipschitz (hb : r0_of a ≤ b) (hV : IsRegularODE a c (Icc (r0_of a) b) V)
    (hg : ∀ x ∈ Icc (r0_of a) b, c * sin x + odeRHS c x (V x) ∈ Ioo (0.95 : ℝ) 1.6) :
    (∀ x ∈ Ioc (r0_of a) b, 0 < stripG a c V x) ∧
    LipschitzOnWith (16 / 10) (stripG a c V) (Iic b) := by
  have hd (x : ℝ) (hx : x ∈ Icc (r0_of a) b) := profileG_slope_within (hV.2 x hx).2
  rw [stripG_eq_comp_max hV.1]
  constructor
  · have hm : StrictMonoOn (G_of c V) (Icc (r0_of a) b) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun x hx => (hd x hx).continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
        (fun x hx => lt_trans (by norm_num) (hg x (interior_subset hx)).1)
    intro x hx
    have hz : G_of c V (r0_of a) = 0 := by rw [G_of, hV.1]; ring
    rw [Function.comp_apply, max_eq_right hx.1.le, ← hz]
    exact hm (left_mem_Icc.mpr hb) (Ioc_subset_Icc_self hx) hx.1
  · have hl : LipschitzOnWith (16 / 10) (G_of c V) (Icc (r0_of a) b) := by
      refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd fun x hx => ?_
      rw [← NNReal.coe_le_coe]
      norm_num [Real.norm_eq_abs, abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 0.95) (hg x hx).1)]
      linarith [(hg x hx).2]
    have hm : MapsTo (fun x => max (r0_of a) x) (Iic b) (Icc (r0_of a) b) :=
      fun _ hx => ⟨le_max_left _ _, max_le hb hx⟩
    simpa only [mul_one, id_eq] using
      hl.comp (LipschitzWith.id.const_max (r0_of a)).lipschitzOnWith hm

end DelaunayDirect.EndRegions
