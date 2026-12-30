module

public import DelaunayChains.MaximalChain.StraightStrip
public import DelaunayChains.ChainReduction.RigidMotion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set NormedSpace
open scoped InnerProductSpace

def quarterTurn (w : Pt) : Pt := !₂[-y w, x w]

private theorem projection_sq (w d : Pt) :
    ⟪w, d⟫_ℝ ^ 2 + ⟪w, quarterTurn d⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ‖d‖ ^ 2 := by
  simp [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, quarterTurn, x, y]
  ring

variable {d : Pt} (hd : ‖d‖ = 1)

def rotateToAxis : Pt ≃ₗᵢ[ℝ] Pt :=
  let R : Pt →ₗᵢ[ℝ] Pt :=
    { toFun := fun w => !₂[⟪w, d⟫_ℝ, ⟪w, quarterTurn d⟫_ℝ]
      map_add' := by
        intro a b
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> exact inner_add_left ..
      map_smul' := by
        intro c w
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> exact real_inner_smul_left ..
      norm_map' := by
        intro w
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact (projection_sq w d).trans (by rw [hd, one_pow, mul_one]) }
  R.toLinearIsometryEquiv rfl

theorem rotateToAxis_dir : rotateToAxis hd d = !₂[1, 0] := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact inner_self_eq_one_of_norm_eq_one hd
  · change ⟪d, quarterTurn d⟫_ℝ = 0
    simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y]
    ring

theorem rotateToAxis_quarter (w : Pt) :
    rotateToAxis hd (quarterTurn w) = quarterTurn (rotateToAxis hd w) := by
  change (!₂[⟪quarterTurn w, d⟫_ℝ, ⟪quarterTurn w, quarterTurn d⟫_ℝ] : Pt) =
    !₂[-⟪w, quarterTurn d⟫_ℝ, ⟪w, d⟫_ℝ]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y]
  ring

def directAlign (S : Pt) : Pt ≃ᵃⁱ[ℝ] Pt :=
  (AffineIsometryEquiv.vaddConst ℝ S).symm.trans (rotateToAxis hd).toAffineIsometryEquiv

theorem directAlign_apply (S w : Pt) : directAlign hd S w = rotateToAxis hd (w - S) := rfl

theorem directAlign_sub (S a b : Pt) :
    directAlign hd S a - directAlign hd S b = rotateToAxis hd (a - b) := by
  rw [directAlign_apply, directAlign_apply, ← map_sub, sub_sub_sub_cancel_right]

theorem directAlign_x_sub (S a b : Pt) :
    x (directAlign hd S a) - x (directAlign hd S b) = ⟪a - b, d⟫_ℝ :=
  congrArg x (directAlign_sub hd S a b)

theorem directAlign_quarter (S a b u w : Pt) {c : ℝ} (he : a - b = c • quarterTurn (u - w)) :
    directAlign hd S a - directAlign hd S b =
      c • quarterTurn (directAlign hd S u - directAlign hd S w) := by
  rw [directAlign_sub, directAlign_sub, he, map_smul, rotateToAxis_quarter]

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem gate_quarterTurn :
    ∃ c : ℝ, 0 < c ∧ C.pos (.gate j upper) - C.pos (.gate j lower) =
      c • quarterTurn ((C.disk j.succ).center - (C.disk j.castSucc).center) := by
  let w := (C.disk j.succ).center - (C.disk j.castSucc).center
  let z := C.pos (.gate j upper) - C.pos (.gate j lower)
  have hx : 0 < x w := sub_pos.mpr (C.centers j.castSucc_lt_succ)
  have hy : 0 < y z := sub_pos.mpr ((C.straddle j).2.trans (C.straddle j).1)
  have ho : ⟪-z, w⟫_ℝ = 0 := by
    rw [show -z = C.pos (.gate j lower) - C.pos (.gate j upper) from neg_sub ..]
    exact gate_orthogonal C j
  rw [inner_neg_left, neg_eq_zero, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, Real.inner_apply] at ho
  refine ⟨y z / x w, div_pos hy hx, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · change x z = y z / x w * -y w
    rw [div_mul_eq_mul_div, eq_div_iff hx.ne', mul_neg]
    exact add_eq_zero_iff_eq_neg.mp (by simpa [x, y, mul_comm] using ho)
  · exact (div_mul_cancel₀ _ hx.ne').symm

theorem map_crossing (e : Pt ≃ᵃⁱ[ℝ] Pt) :
    ((C.disk j.castSucc).map e).circle ∩ ((C.disk j.succ).map e).circle =
      {e (C.pos (.gate j upper)), e (C.pos (.gate j lower))} := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [mem_inter_iff, Disk.mem_circle_map, Disk.mem_circle_map, ← mem_inter_iff, C.crossing]
  simp only [mem_insert_iff, mem_singleton_iff, e.map_eq_iff]

namespace InteriorStripMin

variable {C j} {p q : Fin (n + 2)} {s t : Side} {v : Fin (n + 2) → Pt}
  (h : InteriorStripMin p q C s t v) (hk : 2 ≤ q.val - p.val)

def motion : Pt ≃ᵃⁱ[ℝ] Pt := directAlign (h.straight hk).1 (v p)

theorem motion_visit {k : Fin (n + 2)} (hmem : k ∈ Icc p q) :
    h.motion hk (v k) = !₂[dist (v p) (v k), 0] := by
  have hn : v p ≠ v q := by
    rw [h.visits.2.1, h.visits.2.2]
    exact h.boundary_ne hk
  have hr := congrArg (rotateToAxis (h.straight hk).1) (norm_smul_normalize (v q - v p))
  rw [map_smul, rotateToAxis_dir, ← dist_eq_norm'] at hr
  refine (congrArg (h.motion hk) (h.visit_eq_lineMap hk hmem)).trans ?_
  rw [motion, directAlign_apply, AffineMap.lineMap_apply_module',
    add_sub_cancel_right, map_smul, ← hr, smul_smul, div_mul_cancel₀ _ (dist_pos.mpr hn).ne']
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp

theorem motion_centers_lt (hj : j.castSucc.succ ∈ Ioo p q) :
    x (h.motion hk (C.disk j.castSucc).center) < x (h.motion hk (C.disk j.succ).center) := by
  rw [← sub_pos, motion, directAlign_x_sub]
  exact h.forward_direction hk hj

theorem motion_contact_mem (hj : j.castSucc.succ ∈ Ioo p q) :
    h.motion hk (v j.castSucc.succ) ∈ openSegment ℝ
      (h.motion hk (C.pos (.gate j upper))) (h.motion hk (C.pos (.gate j lower))) := by
  have hz := h.interior _ hj
  rw [tag_gate, tag_gate] at hz
  let e := h.motion hk
  exact (image_openSegment ℝ e.toAffineEquiv.toAffineMap _ _).subset (mem_image_of_mem e hz)

theorem motion_gate_quarterTurn (j : Fin n) :
    ∃ c : ℝ, 0 < c ∧
      C.pos (.gate j upper) - C.pos (.gate j lower) =
        c • quarterTurn ((C.disk j.succ).center - (C.disk j.castSucc).center) ∧
      h.motion hk (C.pos (.gate j upper)) - h.motion hk (C.pos (.gate j lower)) =
        c • quarterTurn (h.motion hk (C.disk j.succ).center -
          h.motion hk (C.disk j.castSucc).center) := by
  obtain ⟨c, hc, he⟩ := gate_quarterTurn C j
  exact ⟨c, hc, he, directAlign_quarter (h.straight hk).1 (v p) _ _ _ _ he⟩

theorem motion_straddle (hj : j.castSucc.succ ∈ Ioo p q) :
    0 < y (h.motion hk (C.pos (.gate j upper))) ∧ y (h.motion hk (C.pos (.gate j lower))) < 0 := by
  obtain ⟨c, hc, _, he⟩ := h.motion_gate_quarterTurn hk j
  have hy : y (h.motion hk (C.pos (.gate j lower))) < y (h.motion hk (C.pos (.gate j upper))) :=
    sub_pos.mp ((mul_pos hc (sub_pos.mpr (h.motion_centers_lt hk hj))).trans_eq
      (congrArg y he).symm)
  have hz : y (h.motion hk (v j.castSucc.succ)) = 0 := by
    rw [h.motion_visit hk ⟨hj.1.le, hj.2.le⟩]
    rfl
  have hi : (0 : ℝ) ∈ openSegment ℝ (y (h.motion hk (C.pos (.gate j lower))))
      (y (h.motion hk (C.pos (.gate j upper)))) := by
    rw [openSegment_symm]
    obtain ⟨a, b, ha, hb, hab, habz⟩ := h.motion_contact_mem hk hj
    exact ⟨a, b, ha, hb, hab, (congrArg y habz).trans hz⟩
  rw [openSegment_eq_Ioo hy] at hi
  exact ⟨hi.2, hi.1⟩

end InteriorStripMin
end DelaunayChains.MaximalChain
