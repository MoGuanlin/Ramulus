module

public import DelaunayChains.LabelExtension.CurveMotion
public import DelaunayChains.LabelExtension.MollifiedExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set
open scoped InnerProductSpace

structure ProjectionTest (v : ℝ → Pt) (l r : ℝ) (d : Pt) : Prop where
  pos : 0 < ‖d‖
  margin : ‖d‖ < K₀ * (⟪v ((l + r) / 2), d⟫_ℝ - ‖d‖ * (r - l))

def projectionGap (d X : Pt) (a : ℝ) : ℝ := K₀ * ⟪X, d⟫_ℝ - ‖d‖ * a

theorem dist_le_of_projectionGap {d X Y : Pt} {a b : ℝ} (hd : 0 < ‖d‖) (hab : a ≤ b)
    (hp : projectionGap d X a ≤ projectionGap d Y b) :
    dist a b ≤ K₀ * dist X Y := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab), dist_comm X Y,
    dist_eq_norm, ← mul_le_mul_iff_left₀ hd, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (real_inner_le_norm (Y - X) d) K₀.coe_nonneg)
  rw [inner_sub_left]
  unfold projectionGap at hp
  linarith only [hp]

namespace CurveMotion

variable {z v : ℝ → Pt} {b speed : ℝ → ℝ} (h : CurveMotion z b v speed)
  {l r s t : ℝ} {d : Pt}
include h

theorem tangent_midpoint_bound (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hs : s ∈ Icc l r) :
    ‖v ((l + r) / 2) - v s‖ ≤ r - l := by
  have hm : (l + r) / 2 ∈ Icc l r := by
    constructor <;> linarith only [hs.1, hs.2]
  rw [← dist_eq_norm]
  refine (h.lipschitzOnWith_tangent.dist_le_mul _ (hI hm) _ (hI hs)).trans ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, ← le_div_iff₀' zero_lt_two, abs_le]
  constructor <;> linarith only [hs.1, hs.2]

theorem tangent_projection (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hp : ProjectionTest v l r d)
    (hs : s ∈ Icc l r) : ‖d‖ < K₀ * ⟪v s, d⟫_ℝ := by
  have he := (real_inner_le_norm (v ((l + r) / 2) - v s) d).trans
    (mul_le_mul_of_nonneg_right (h.tangent_midpoint_bound hI hs) (norm_nonneg d))
  rw [inner_sub_left, mul_comm (r - l)] at he
  exact hp.margin.trans_le (mul_le_mul_of_nonneg_left (sub_le_comm.mp he) K₀.coe_nonneg)

theorem strictMonoOn_projectionGap (hI : Icc l r ⊆ Icc (0 : ℝ) 1)
    (hp : ProjectionTest v l r d) :
    StrictMonoOn (fun s => projectionGap d (z s) (b s)) (Icc l r) := by
  have hd (s : ℝ) (hs : s ∈ Icc l r) :
      HasDerivWithinAt (fun t => projectionGap d (z t) (b t))
        (speed s * (K₀ * ⟪v s, d⟫_ℝ - ‖d‖)) (Icc l r) s := by
    have hm := h s (hI hs)
    have hz := hm.point_deriv.inner ℝ (hasDerivWithinAt_const s (Icc 0 1) d)
    refine (((hz.const_mul (K₀ : ℝ)).fun_sub (hm.value_deriv.const_mul ‖d‖)).mono hI).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left]
    ring
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs => mul_pos (h s (hI (interior_subset hs))).speed_pos
      (sub_pos.mpr (h.tangent_projection hI hp (interior_subset hs))))

theorem dist_le_of_projection (hI : Icc l r ⊆ Icc (0 : ℝ) 1) (hp : ProjectionTest v l r d)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) : dist (b s) (b t) ≤ K₀ * dist (z s) (z t) := by
  have hgap := (h.strictMonoOn_projectionGap hI hp).monotoneOn
  have hb := h.strictMonoOn_value.monotoneOn.mono hI
  rcases le_total s t with hst | hts
  · exact dist_le_of_projectionGap hp.pos (hb hs ht hst) (hgap hs ht hst)
  · rw [dist_comm, dist_comm (z s)]
    exact dist_le_of_projectionGap hp.pos (hb ht hs hts) (hgap ht hs hts)

theorem dist_le_of_join_projection {z' v' : ℝ → Pt} {b' speed' : ℝ → ℝ}
    (h' : CurveMotion z' b' v' speed') (hz : z 1 = z' 0) (hb : b 1 = b' 0)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hp : ProjectionTest v l 1 d) (hq : ProjectionTest v' 0 r d)
    (hs : s ∈ Icc l 1) (ht : t ∈ Icc 0 r) : dist (b s) (b' t) ≤ K₀ * dist (z s) (z' t) := by
  have hI := Icc_subset_Icc hl (le_refl (1 : ℝ))
  have hJ := Icc_subset_Icc (le_refl (0 : ℝ)) hr
  have he := right_mem_Icc.mpr (hs.1.trans hs.2)
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h₁ := (h.strictMonoOn_projectionGap hI hp).monotoneOn hs he hs.2
  have h₂ := (h'.strictMonoOn_projectionGap hJ hq).monotoneOn ha ht ht.1
  rw [hz, hb] at h₁
  refine dist_le_of_projectionGap hp.pos ?_ (h₁.trans h₂)
  exact (h.strictMonoOn_value.monotoneOn (hI hs) (hI he) hs.2).trans
    (hb.trans_le (h'.strictMonoOn_value.monotoneOn (hJ ha) (hJ ht) ht.1))

end CurveMotion
end DelaunayChains.LabelExtension
