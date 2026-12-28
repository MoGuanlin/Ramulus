module

public import DelaunayStretch.Criticality.DetourMinimizer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open AffineMap Ladder NormedSpace Side Set
open scoped InnerProductSpace

variable {n : ℕ} {z : Fin (n + 2) → Pt} {j k : Fin n} {s : Side}

def visitDirection (z : Fin (n + 2) → Pt) (i : Fin (n + 1)) : Pt :=
  NormedSpace.normalize (z i.succ - z i.castSucc)

theorem norm_visitDirection {i : Fin (n + 1)} (hi : 0 < dist (z i.castSucc) (z i.succ)) :
    ‖visitDirection z i‖ = 1 :=
  norm_normalize (sub_ne_zero.mpr (dist_pos.mp hi).symm)

theorem dist_smul_visitDirection (z : Fin (n + 2) → Pt) (i : Fin (n + 1)) :
    dist (z i.castSucc) (z i.succ) • visitDirection z i = z i.succ - z i.castSucc := by
  rw [visitDirection, dist_eq_norm', norm_smul_normalize]

theorem inner_visitDirection (z : Fin (n + 2) → Pt) (i : Fin (n + 1)) (u : Pt) :
    ⟪u, visitDirection z i⟫_ℝ =
      (dist (z i.castSucc) (z i.succ))⁻¹ * ⟪u, z i.succ - z i.castSucc⟫_ℝ := by
  rw [visitDirection, NormedSpace.normalize, real_inner_smul_right, dist_eq_norm']

theorem hasDerivAt_dist {f g : ℝ → Pt} {v w : Pt} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) (hd : 0 < dist (f t) (g t)) :
    HasDerivAt (fun r => dist (f r) (g r)) ⟪NormedSpace.normalize (g t - f t), w - v⟫_ℝ t := by
  rw [dist_eq_norm'] at hd
  have h := (hg.fun_sub hf).norm_sq.sqrt (pow_ne_zero 2 hd.ne')
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    div_eq_inv_mul, NormedSpace.normalize, real_inner_smul_left, dist_eq_norm'] using h

variable (C : DiskChain n)

theorem hasDerivAt_incidentLength (hz : z ∈ C.gateVisits)
    (ho : z j.castSucc.succ ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)))
    {f : ℝ → Pt} {v : Pt} {t : ℝ} (hf : HasDerivAt f v t) (he : f t = z j.castSucc.succ) :
    HasDerivAt (incidentLength z j ∘ f)
      (⟪visitDirection z j.castSucc, v⟫_ℝ - ⟪visitDirection z j.succ, v⟫_ℝ) t := by
  obtain ⟨hl, hr⟩ := C.incident_dist_pos hz ho
  rw [← he] at hl hr
  have h₁ := hasDerivAt_dist (hasDerivAt_const t (z j.castSucc.castSucc)) hf hl
  have h₂ := hasDerivAt_dist hf (hasDerivAt_const t (z j.succ.succ)) hr
  simpa only [Function.comp_def, incidentLength, visitDirection, Fin.castSucc_succ, he,
    sub_zero, zero_sub, inner_neg_right, ← sub_eq_add_neg] using h₁.fun_add h₂

theorem normal_visitDirection_nonneg (hz : z ∈ C.gateVisits) (j : Fin n) :
    0 ≤ ⟪C.normal j.castSucc.succ, visitDirection z j.castSucc⟫_ℝ ∧
    0 ≤ ⟪C.normal j.castSucc.succ, visitDirection z j.succ⟫_ℝ := by
  rw [inner_visitDirection, inner_visitDirection, Fin.castSucc_succ]
  exact ⟨mul_nonneg (inv_nonneg.mpr dist_nonneg) (C.normal_incoming j (hz _) (hz _)).1,
    mul_nonneg (inv_nonneg.mpr dist_nonneg) (C.normal_outgoing j (hz _) (hz _)).1⟩

theorem inner_normal_eq_zero_iff (j : Fin n) (v : Pt) :
    ⟪C.normal j.castSucc.succ, v⟫_ℝ = 0 ↔
      ∃ r : ℝ, r • (C.pos (.gate j lower) - C.pos (.gate j upper)) = v := by
  let a := C.pos (.gate j upper)
  have ha : C.gateOffset j a = 0 := by
    simpa only [a, tag_gate] using C.gateOffset_eq_zero_of_mem_gate j (C.tag_mem_G _ upper)
  have h := C.gateOffset_sub j (v + a) a
  rw [ha, sub_zero, add_sub_cancel_right] at h
  rw [← h, ← C.mem_gate_line_iff]
  exact vadd_left_mem_affineSpan_pair

theorem eq_smul_normal_of_inner_chord_eq_zero (j : Fin n) {v : Pt}
    (hv : ⟪v, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ = 0) :
    v = ⟪C.normal j.castSucc.succ, v⟫_ℝ • C.normal j.castSucc.succ := by
  let ν := C.normal j.castSucc.succ
  let w := v - ⟪ν, v⟫_ℝ • ν
  have hn : ⟪ν, w⟫_ℝ = 0 := by
    unfold w
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖ν‖ = 1 from C.norm_normal j, one_pow, mul_one, sub_self]
  obtain ⟨r, hr⟩ := (C.inner_normal_eq_zero_iff j w).mp hn
  have hw : ⟪v, w⟫_ℝ = 0 := by rw [← hr, real_inner_smul_right, hv, mul_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪v - ⟪ν, v⟫_ℝ • ν, w⟫_ℝ = 0
  rw [inner_sub_left, real_inner_smul_left, hw, hn, mul_zero, sub_zero]

theorem eq_of_inner_chord_eq (j : Fin n) {u v : Pt} (huv : ‖u‖ = ‖v‖)
    (hu : 0 ≤ ⟪C.normal j.castSucc.succ, u⟫_ℝ)
    (hv : 0 ≤ ⟪C.normal j.castSucc.succ, v⟫_ℝ)
    (ht : ⟪u, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ =
      ⟪v, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ) : u = v := by
  have hd := C.eq_smul_normal_of_inner_chord_eq_zero j (v := u - v)
    (by rw [inner_sub_left, ht, sub_self])
  have h := (real_inner_add_sub_eq_zero_iff u v).mpr huv
  rw [hd, real_inner_smul_right, real_inner_comm _ (u + v), inner_add_right, inner_sub_right,
    mul_comm, ← sq_sub_sq, sub_eq_zero, sq_eq_sq₀ hu hv] at h
  apply sub_eq_zero.mp
  rw [hd, inner_sub_right, h, sub_self, zero_smul]

namespace IsDetourMinimizer

variable {C : DiskChain n} (h : C.IsDetourMinimizer k s z)
  (ho : z j.castSucc.succ ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)))
include h ho

theorem tangential_variation :
    ⟪visitDirection z j.castSucc, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ =
      ⟪visitDirection z j.succ, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ := by
  have hmin := h.isMinOn_incidentLength (h.ne_fixed_of_interior ho)
  have hp := ho
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, he⟩ := hp
  have hm : MapsTo (lineMap (C.pos (.gate j upper)) (C.pos (.gate j lower)))
      (Icc (0 : ℝ) 1) (C.G j.castSucc.succ) := by
    rw [G, tag_gate, tag_gate]
    exact fun _ hr => lineMap_mem_segment ℝ _ _ hr
  have hl := (hmin.comp_of_mapsTo hm he).isLocalMin (Icc_mem_nhds ht.1 ht.2)
  exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero
    (C.hasDerivAt_incidentLength h.mem.1 ho hasDerivAt_lineMap he))

theorem visitDirection_eq : visitDirection z j.castSucc = visitDirection z j.succ := by
  obtain ⟨hl, hr⟩ := C.incident_dist_pos h.mem.1 ho
  obtain ⟨hu, hv⟩ := C.normal_visitDirection_nonneg h.mem.1 j
  exact C.eq_of_inner_chord_eq j
    ((norm_visitDirection hl).trans (norm_visitDirection (i := j.succ) hr).symm)
    hu hv (h.tangential_variation ho)

theorem sbtw_of_interior : Sbtw ℝ (z j.castSucc.castSucc) (z j.castSucc.succ) (z j.succ.succ) := by
  obtain ⟨hl, hr⟩ := C.incident_dist_pos h.mem.1 ho
  refine ⟨wbtw_iff_sameRay_vsub.mpr ?_, (dist_pos.mp hl).symm, dist_pos.mp hr⟩
  exact SameRay.of_normalize_eq (h.visitDirection_eq ho)

theorem incidentLength_eq_dist :
    incidentLength z j (z j.castSucc.succ) = dist (z j.castSucc.castSucc) (z j.succ.succ) :=
  (h.sbtw_of_interior ho).wbtw.dist_add_dist

theorem neighbors_ne_endpoint (t : Side) :
    z j.castSucc.castSucc ≠ C.pos (.gate j t) ∧ z j.succ.succ ≠ C.pos (.gate j t) := by
  have hlt := h.incidentLength_lt_endpoint ho t
  rw [h.incidentLength_eq_dist ho, incidentLength] at hlt
  constructor <;> intro he <;> simp [← he] at hlt

theorem normal_displacements_pos :
    0 < ⟪C.normal j.castSucc.succ, z j.castSucc.succ - z j.castSucc.castSucc⟫_ℝ ∧
    0 < ⟪C.normal j.castSucc.succ, z j.succ.succ - z j.castSucc.succ⟫_ℝ := by
  obtain ⟨hl, hl'⟩ := C.normal_incoming j (h.mem.1 _) (h.mem.1 _)
  obtain ⟨hr, hr'⟩ := C.normal_outgoing j (h.mem.1 _) (h.mem.1 _)
  refine ⟨hl.lt_of_ne fun he => ?_, hr.lt_of_ne fun he => ?_⟩
  · obtain ⟨t, _, ht⟩ := hl'.mp he.symm
    exact (h.neighbors_ne_endpoint ho t).1 (by simpa only [tag_gate] using ht)
  · obtain ⟨t, ht, _⟩ := hr'.mp he.symm
    exact (h.neighbors_ne_endpoint ho t).2 (by simpa only [Fin.castSucc_succ, tag_gate] using ht)

theorem strict_transversality :
    0 < ⟪C.normal j.castSucc.succ, visitDirection z j.castSucc⟫_ℝ ∧
    0 < ⟪C.normal j.castSucc.succ, visitDirection z j.succ⟫_ℝ := by
  obtain ⟨hl, hr⟩ := C.incident_dist_pos h.mem.1 ho
  obtain ⟨hu, hv⟩ := h.normal_displacements_pos ho
  rw [inner_visitDirection, inner_visitDirection, Fin.castSucc_succ]
  exact ⟨mul_pos (inv_pos.mpr hl) hu, mul_pos (inv_pos.mpr hr) hv⟩

end IsDetourMinimizer

end DelaunayStretch.DiskChain
