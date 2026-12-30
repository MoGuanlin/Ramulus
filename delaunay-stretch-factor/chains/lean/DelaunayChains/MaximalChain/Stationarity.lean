module

public import DelaunayChains.MaximalChain.InteriorVisits
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set NormedSpace
open scoped InnerProductSpace

private theorem hasDerivAt_norm_normalize {f : ℝ → Pt} {w : Pt} {r : ℝ}
    (hf : HasDerivAt f w r) (hne : f r ≠ 0) :
    HasDerivAt (fun u => ‖f u‖) ⟪w, normalize (f r)⟫_ℝ r := by
  rw [real_inner_comm, NormedSpace.normalize, real_inner_smul_left]
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    div_eq_inv_mul] using hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

private theorem tangent_of_incident_min {a b z l r : Pt}
    (hz : z ∈ openSegment ℝ a b)
    (hm : IsMinOn (fun w => dist l w + dist w r) (segment ℝ a b) z)
    (hl : z - l ≠ 0) (hr : r - z ≠ 0) :
    ⟪b - a, normalize (z - l)⟫_ℝ = ⟪b - a, normalize (r - z)⟫_ℝ := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  let f : ℝ →ᵃ[ℝ] Pt := AffineMap.lineMap a b
  have hmap : MapsTo f (Icc 0 1) (segment ℝ a b) := fun _ ht => lineMap_mem_segment ℝ a b ht
  have hloc := (hm.comp_of_mapsTo hmap (b := u) rfl).isLocalMin (Icc_mem_nhds hu.1 hu.2)
  have hf : HasDerivAt f (b - a) u := AffineMap.hasDerivAt_lineMap
  have hd := (hasDerivAt_norm_normalize (hf.sub_const l) hl).fun_add
    (hasDerivAt_norm_normalize (hf.const_sub r) hr)
  simp only [Function.comp_def, dist_eq_norm'] at hloc
  have hzero := hloc.hasDerivAt_eq_zero hd
  rw [inner_neg_left, ← sub_eq_add_neg] at hzero
  exact sub_eq_zero.mp hzero

private theorem eq_of_forward_tangent {τ N u w : Pt} (hτ : τ ≠ 0) (ho : ⟪τ, N⟫_ℝ = 0)
    (ht : ⟪τ, u⟫_ℝ = ⟪τ, w⟫_ℝ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hnu : 0 < ⟪N, u⟫_ℝ) (hnw : 0 < ⟪N, w⟫_ℝ) : u = w := by
  let : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  by_contra hne
  have hd : ⟪τ, u - w⟫_ℝ = 0 := by rw [inner_sub_right, ht, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      hτ (sub_ne_zero.mpr hne) ho hd)
  have hpos : 0 < ⟪N, u + w⟫_ℝ := by
    rw [inner_add_right]
    exact add_pos hnu hnw
  rw [← hc, real_inner_smul_left, real_inner_comm,
    (real_inner_add_sub_eq_zero_iff u w).mpr (hu.trans hw.symm), mul_zero] at hpos
  exact lt_irrefl _ hpos

variable {n : ℕ} {p q : Fin (n + 2)} {j : Fin n} {C : DiskChain n} {s t : Side}
  {v : Fin (n + 2) → Pt}

theorem stripDisks_at_gate (hj : j.castSucc.succ ∈ Ioo p q) :
    j.castSucc ∈ stripDisks p q ∧ j.succ ∈ stripDisks p q :=
  ⟨(mem_stripDisks ..).mpr ⟨Fin.le_castSucc_iff.mpr hj.1, hj.2.le⟩,
    (mem_stripDisks ..).mpr ⟨hj.1.le, Fin.castSucc_lt_iff_succ_le.mp hj.2⟩⟩

theorem gate_orthogonal (C : DiskChain n) (j : Fin n) :
    ⟪C.pos (.gate j lower) - C.pos (.gate j upper),
      (C.disk j.succ).center - (C.disk j.castSucc).center⟫_ℝ = 0 := by
  have hd := gateSide_sub C j (C.pos (.gate j lower)) (C.pos (.gate j upper))
  rw [gateSide_endpoint, gateSide_endpoint, sub_self] at hd
  rw [real_inner_comm]
  exact (mul_eq_zero.mp hd.symm).resolve_left two_ne_zero

theorem inner_normalize_pos {N w : Pt} (hw : w ≠ 0) (h : 0 < ⟪N, w⟫_ℝ) :
    0 < ⟪N, normalize w⟫_ℝ := by
  rw [NormedSpace.normalize, real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) h

namespace InteriorStripMin

variable (h : InteriorStripMin p q C s t v) (hj : j.castSucc.succ ∈ Ioo p q)
include h hj

theorem incidentSteps_ne_zero :
    visitStep v j.castSucc ≠ 0 ∧ visitStep v j.succ ≠ 0 := by
  have hk : 2 ≤ q.val - p.val := by
    obtain ⟨hp, hq⟩ := hj
    omega
  obtain ⟨hl, hr⟩ := stripDisks_at_gate hj
  exact ⟨h.visitStep_ne_zero hk hl, h.visitStep_ne_zero hk hr⟩

theorem tangential :
    ⟪C.pos (.gate j lower) - C.pos (.gate j upper), normalize (visitStep v j.castSucc)⟫_ℝ =
    ⟪C.pos (.gate j lower) - C.pos (.gate j upper), normalize (visitStep v j.succ)⟫_ℝ := by
  have hz := h.interior _ hj
  have hm := incidentLength_isMinOn h.visits h.length_eq hj
  rw [tag_gate, tag_gate] at hz
  rw [DiskChain.G, tag_gate, tag_gate] at hm
  obtain ⟨hl, hr⟩ := h.incidentSteps_ne_zero hj
  exact tangent_of_incident_min hz hm hl hr

theorem unitStep_eq :
    normalize (visitStep v j.castSucc) = normalize (visitStep v j.succ) := by
  have hτ : C.pos (.gate j lower) - C.pos (.gate j upper) ≠ 0 :=
    sub_ne_zero.mpr fun he => ((C.straddle j).2.trans (C.straddle j).1).ne (congrArg y he)
  obtain ⟨ha, hb⟩ := h.incidentSteps_ne_zero hj
  obtain ⟨hfa, hfb⟩ := h.forward hj
  exact eq_of_forward_tangent hτ (gate_orthogonal C j) (h.tangential hj)
    (norm_normalize ha) (norm_normalize hb)
    (inner_normalize_pos ha hfa) (inner_normalize_pos hb hfb)

end InteriorStripMin
end DelaunayChains.MaximalChain
