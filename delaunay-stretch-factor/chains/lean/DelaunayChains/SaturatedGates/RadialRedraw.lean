module

public import DelaunayChains.SaturatedGates.MovingCircumdisk
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

def radialPoint (a b : Pt) (t : ℝ) : Pt := a + t • NormedSpace.normalize (b - a)

theorem continuous_radialPoint (a b : Pt) : Continuous (radialPoint a b) := by
  unfold radialPoint
  fun_prop

@[simp] theorem radialPoint_initial (a b : Pt) : radialPoint a b (dist a b) = b := by
  rw [radialPoint, dist_comm, dist_eq_norm, NormedSpace.norm_smul_normalize, add_comm,
    sub_add_cancel]

theorem radialPoint_sub (a b : Pt) (t : ℝ) :
    radialPoint a b t - a = (t / dist a b) • (b - a) := by
  rw [radialPoint, add_sub_cancel_left, NormedSpace.normalize, smul_smul,
    ← dist_eq_norm, dist_comm b a, div_eq_mul_inv]

variable {a b : Pt} {t : ℝ}

theorem dist_radialPoint (hab : a ≠ b) (ht : 0 ≤ t) : dist a (radialPoint a b t) = t := by
  rw [dist_comm, dist_eq_norm, radialPoint, add_sub_cancel_left, norm_smul_of_nonneg ht,
    NormedSpace.norm_normalize (sub_ne_zero.mpr hab.symm), mul_one]

theorem sameRay_radialPoint (a b : Pt) (ht : 0 ≤ t) :
    SameRay ℝ (radialPoint a b t - a) (b - a) := by
  rw [radialPoint_sub]
  exact SameRay.sameRay_nonneg_smul_left _ (div_nonneg ht dist_nonneg)

theorem line_radialPoint (hab : a ≠ b) (ht : 0 < t) :
    line[ℝ, a, radialPoint a b t] = line[ℝ, a, b] := by
  have hd : 0 < dist a (radialPoint a b t) := (dist_radialPoint hab ht.le).symm ▸ ht
  apply affineSpan_pair_eq_of_right_mem_of_ne _ (dist_pos.mp hd).symm
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t / dist a b, ?_⟩
  rw [AffineMap.lineMap_apply_module', ← radialPoint_sub, sub_add_cancel]

theorem axisCrossing_radialPoint (hy : y b < y a) (ht : 0 < t) :
    axisCrossing a (radialPoint a b t) = axisCrossing a b := by
  have hd : 0 < t / dist a b := div_pos ht (dist_pos.mpr fun h => hy.ne' (congrArg y h))
  have he : y (radialPoint a b t) - y a = t / dist a b * (y b - y a) :=
    congrArg y (radialPoint_sub a b t)
  have hv : y a - y (radialPoint a b t) = (y a - y b) * (t / dist a b) := by
    linarith only [he]
  rw [axisCrossing, axisCrossing, radialPoint_sub, smul_smul, hv, ← div_div,
    div_mul_cancel₀ _ hd.ne']

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def radialEnd : ℝ → Pt := radialPoint (C.pos (.gate j upper)) (C.pos (.gate j lower))

@[simp] theorem radialEnd_initial : radialEnd C j (C.g j.castSucc.succ) = C.pos (.gate j lower) := by
  rw [radialEnd, DiskChain.g, tag_gate, tag_gate, radialPoint_initial]

theorem tendsto_radialEnd :
    Tendsto (radialEnd C j) (𝓝 (C.g j.castSucc.succ)) (𝓝 (C.pos (.gate j lower))) := by
  have hc : Continuous (radialEnd C j) := continuous_radialPoint _ _
  simpa only [radialEnd_initial] using hc.tendsto (C.g j.castSucc.succ)

theorem eventually_radialEnd :
    ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), 0 < t ∧ y (radialEnd C j t) < 0 ∧
      dist (C.pos (.gate j upper)) (radialEnd C j t) = t ∧
      axisCrossing (C.pos (.gate j upper)) (radialEnd C j t) = C.contact j.castSucc.succ := by
  obtain ⟨hu, hl⟩ := C.straddle j
  filter_upwards [lt_mem_nhds (C.g_pos j), (tendsto_y (tendsto_radialEnd C j)).eventually_lt_const hl]
    with t ht hy
  refine ⟨ht, hy, dist_radialPoint (fun h => (hl.trans hu).ne' (congrArg y h)) ht.le, ?_⟩
  rw [contact_eq_axisCrossing, tag_gate, tag_gate]
  exact axisCrossing_radialPoint (hl.trans hu) ht

def radialLeftDisk (t : ℝ) : Disk :=
  redrawDisk (C.disk j.castSucc) (C.pos (.gate j upper))
    (C.pos (tag j.castSucc.castSucc lower)) (radialEnd C j t)

def radialRightDisk (t : ℝ) : Disk :=
  redrawDisk (C.disk j.succ) (C.pos (.gate j upper))
    (C.pos (tag j.succ.succ lower)) (radialEnd C j t)

variable {C j}

theorem Wedge.exit_triple {s : Side} (h : Wedge C j.castSucc s) :
    InscribedTriple (C.disk j.castSucc) (C.pos (.gate j s))
      (C.pos (tag j.castSucc.castSucc (opposite s))) (C.pos (.gate j (opposite s))) := by
  simpa only [h.apex_eq, tag_gate] using h.inscribed

theorem Wedge.entrance_triple {s : Side} (h : Wedge C j.succ s) :
    InscribedTriple (C.disk j.succ) (C.pos (.gate j s))
      (C.pos (tag j.succ.succ (opposite s))) (C.pos (.gate j (opposite s))) := by
  simpa only [Fin.castSucc_succ, tag_gate] using h.inscribed.swap

theorem Wedge.radialLeft_initial (h : Wedge C j.castSucc upper) :
    radialLeftDisk C j (C.g j.castSucc.succ) = C.disk j.castSucc := by
  rw [radialLeftDisk, radialEnd_initial]
  exact h.exit_triple.initial

theorem Wedge.radialRight_initial (h : Wedge C j.succ upper) :
    radialRightDisk C j (C.g j.castSucc.succ) = C.disk j.succ := by
  rw [radialRightDisk, radialEnd_initial]
  exact h.entrance_triple.initial

theorem Wedge.radialLeft_spec (h : Wedge C j.castSucc upper) :
    DiskTendsto (radialLeftDisk C j) (𝓝 (C.g j.castSucc.succ)) (C.disk j.castSucc) ∧
      ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), InscribedTriple (radialLeftDisk C j t)
        (C.pos (.gate j upper)) (C.pos (tag j.castSucc.castSucc lower)) (radialEnd C j t) :=
  h.exit_triple.redraw (tendsto_radialEnd C j)

theorem Wedge.radialRight_spec (h : Wedge C j.succ upper) :
    DiskTendsto (radialRightDisk C j) (𝓝 (C.g j.castSucc.succ)) (C.disk j.succ) ∧
      ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), InscribedTriple (radialRightDisk C j t)
        (C.pos (.gate j upper)) (C.pos (tag j.succ.succ lower)) (radialEnd C j t) :=
  h.entrance_triple.redraw (tendsto_radialEnd C j)

theorem eventually_radial_intersection (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper) :
    ∀ᶠ t in 𝓝 (C.g j.castSucc.succ),
      (radialLeftDisk C j t).circle ∩ (radialRightDisk C j t).circle =
        {C.pos (.gate j upper), radialEnd C j t} := by
  obtain ⟨hL, h₁⟩ := hl.radialLeft_spec
  obtain ⟨hR, h₂⟩ := hr.radialRight_spec
  have both := h₁.and h₂
  exact eventually_circle_inter_prescribed hL.center hR.center (gate_transverse C j).centers_ne
    tendsto_const_nhds (tendsto_radialEnd C j) (ne₁₃_of_not_collinear hl.exit_triple.noncollinear)
    (both.mono fun _ h => ⟨h.1.apex, h.2.apex⟩) (both.mono fun _ h => ⟨h.1.moving, h.2.moving⟩)

end DelaunayChains.SaturatedGates
