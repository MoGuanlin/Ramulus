module

public import DelaunayStretch.Criticality.DetourBlocks
public import DelaunayStretch.Transfer.RigidMotion
public import Mathlib.Analysis.Complex.Isometry

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped ComplexConjugate InnerProductSpace

def quarterTurn (d : Pt) : Pt := !₂[-y d, x d]

theorem inner_quarterTurn_self (d : Pt) : ⟪d, quarterTurn d⟫_ℝ = 0 := by
  simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two, x, y]
  ring

theorem inner_quarterTurn_quarterTurn (u v : Pt) :
    ⟪quarterTurn u, quarterTurn v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two, x, y, add_comm]

section

variable (o : Pt) {d : Pt}

def queryRotation (hd : ‖d‖ = 1) : Circle :=
  ⟨conj (Complex.orthonormalBasisOneI.repr.symm d),
    mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_conj, LinearIsometryEquiv.norm_map, hd])⟩

variable (hd : ‖d‖ = 1)

def queryAxis : Pt ≃ᵃⁱ[ℝ] Pt :=
  let e := Complex.orthonormalBasisOneI.repr
  (AffineIsometryEquiv.vaddConst ℝ o).symm.trans
    ((e.symm.trans (rotation (queryRotation hd))).trans e).toAffineIsometryEquiv

theorem det_queryAxis : LinearEquiv.det (queryAxis o hd).linear = 1 :=
  (LinearEquiv.det_conj (rotation (queryRotation hd)).toLinearEquiv
    Complex.orthonormalBasisOneI.repr.toLinearEquiv).trans (linearEquiv_det_rotation _)

theorem queryAxis_apply (p : Pt) :
    queryAxis o hd p = Complex.orthonormalBasisOneI.repr
      (conj (Complex.orthonormalBasisOneI.repr.symm d) *
        Complex.orthonormalBasisOneI.repr.symm (p - o)) := rfl

theorem x_queryAxis (p : Pt) : x (queryAxis o hd p) = ⟪p - o, d⟫_ℝ := by
  rw [queryAxis_apply]
  simp [x, PiLp.inner_apply, Fin.sum_univ_two]

theorem y_queryAxis (p : Pt) : y (queryAxis o hd p) = ⟪p - o, quarterTurn d⟫_ℝ := by
  rw [queryAxis_apply]
  simp [quarterTurn, x, y, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem x_queryAxis_sub (p q : Pt) :
    x (queryAxis o hd p) - x (queryAxis o hd q) = ⟪p - q, d⟫_ℝ := by
  rw [x_queryAxis, x_queryAxis, ← inner_sub_left, sub_sub_sub_cancel_right]

theorem y_queryAxis_sub (p q : Pt) :
    y (queryAxis o hd p) - y (queryAxis o hd q) = ⟪p - q, quarterTurn d⟫_ℝ := by
  rw [y_queryAxis, y_queryAxis, ← inner_sub_left, sub_sub_sub_cancel_right]

theorem queryAxis_of_sub_eq_smul {p : Pt} {t : ℝ} (hp : p - o = t • d) :
    queryAxis o hd p = !₂[t, 0] := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (queryAxis o hd p) = t
    rw [x_queryAxis, hp, real_inner_smul_left, real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
  · change y (queryAxis o hd p) = 0
    rw [y_queryAxis, hp, real_inner_smul_left, inner_quarterTurn_self, mul_zero]

end

theorem Disk.circle_map (O : Disk) (e : Pt ≃ᵃⁱ[ℝ] Pt) :
    (O.map e).circle = e '' O.circle := by
  ext p
  obtain ⟨p, rfl⟩ := e.surjective p
  simp only [Disk.mem_circle_map, mem_image, e.injective.eq_iff, exists_eq_right]

namespace DiskChain

variable {n m : ℕ}

theorem chord_eq_smul_quarterTurn_normal (C : DiskChain n) (j : Fin n) :
    C.pos (.gate j upper) - C.pos (.gate j lower) =
      C.g j.castSucc.succ • quarterTurn (C.normal j.castSucc.succ) := by
  rw [normal, tag_gate, tag_gate]
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp [quarterTurn, x, y, mul_inv_cancel_left₀ (C.g_pos j).ne', ← mul_neg]

theorem queryAxis_center_sub (C : DiskChain n) (o : Pt) {d : Pt} (hd : ‖d‖ = 1) (j : Fin n) :
    x (queryAxis o hd (C.disk j.succ).center) - x (queryAxis o hd (C.disk j.castSucc).center) =
      dist (C.disk j.succ).center (C.disk j.castSucc).center * ⟪C.normal j.castSucc.succ, d⟫_ℝ := by
  rw [x_queryAxis_sub, C.center_sub_eq_dist_smul_normal, real_inner_smul_left]

theorem queryAxis_height_sub (C : DiskChain n) (o : Pt) {d : Pt} (hd : ‖d‖ = 1) (j : Fin n) :
    y (queryAxis o hd (C.pos (.gate j upper))) - y (queryAxis o hd (C.pos (.gate j lower))) =
      C.g j.castSucc.succ * ⟪C.normal j.castSucc.succ, d⟫_ℝ := by
  rw [y_queryAxis_sub, C.chord_eq_smul_quarterTurn_normal, real_inner_smul_left,
    inner_quarterTurn_quarterTurn]

namespace DetourBlock

variable {C : DiskChain n} {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}
  (B : C.DetourBlock z m) (h : C.IsDetourMinimizer k s z)
  (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1)))

def align : Pt ≃ᵃⁱ[ℝ] Pt := queryAxis (B.visit 0) (B.norm_direction h hne)

def alignedDisk (i : Fin (m + 1)) : Disk := (C.disk (B.diskIdx i)).map (B.align h hne)

def alignedContact (i : Fin (m + 2)) : Pt := B.align h hne (B.visit i)

def alignedPos : Tag m → Pt
  | .source => B.alignedContact h hne 0
  | .gate j t => B.align h hne (C.pos (.gate (B.gateIdx j) t))
  | .sink => B.alignedContact h hne (Fin.last (m + 1))

theorem aligned_start : B.alignedContact h hne 0 = B.alignedPos h hne .source := rfl

theorem aligned_finish :
    B.alignedContact h hne (Fin.last (m + 1)) = B.alignedPos h hne .sink := rfl

theorem alignedContact_eq (i : Fin (m + 2)) :
    B.alignedContact h hne i = !₂[dist (B.visit 0) (B.visit i), 0] :=
  queryAxis_of_sub_eq_smul _ (B.norm_direction h hne) (B.dist_smul_direction h (Fin.zero_le i)).symm

theorem aligned_axis (i : Fin (m + 2)) : y (B.alignedContact h hne i) = 0 := by
  rw [B.alignedContact_eq]
  rfl

theorem aligned_contacts : StrictMono fun i => x (B.alignedContact h hne i) := by
  intro i j hij
  simp only [B.alignedContact_eq]
  exact B.strictMono_dist h hne hij

theorem aligned_source_on : B.alignedPos h hne .source ∈ (B.alignedDisk h hne 0).circle :=
  (Disk.mem_circle_map _ _ _).mpr B.first_on

theorem aligned_sink_on :
    B.alignedPos h hne .sink ∈ (B.alignedDisk h hne (Fin.last m)).circle :=
  (Disk.mem_circle_map _ _ _).mpr B.last_on

theorem aligned_crossing (j : Fin m) :
    (B.alignedDisk h hne j.castSucc).circle ∩ (B.alignedDisk h hne j.succ).circle =
      {B.alignedPos h hne (.gate j upper), B.alignedPos h hne (.gate j lower)} := by
  rw [alignedDisk, alignedDisk, B.diskIdx_castSucc, B.diskIdx_succ, Disk.circle_map,
    Disk.circle_map, ← image_inter (B.align h hne).injective, C.crossing, image_pair]
  rfl

theorem aligned_contact_mem (j : Fin m) :
    B.alignedContact h hne j.castSucc.succ ∈ openSegment ℝ
      (B.alignedPos h hne (.gate j upper)) (B.alignedPos h hne (.gate j lower)) := by
  let e := B.align h hne
  have hseg (a b : Pt) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ e.toAffineEquiv.toAffineMap a b
  rw [alignedPos, alignedPos, ← hseg]
  exact mem_image_of_mem e (B.interior h.mem.1 j)

theorem aligned_contact_interior (j : Fin m) :
    B.alignedContact h hne j.castSucc.succ ∈
      (B.alignedDisk h hne j.castSucc).openDisk ∩ (B.alignedDisk h hne j.succ).openDisk := by
  simp only [alignedDisk, alignedContact, B.diskIdx_castSucc, B.diskIdx_succ, mem_inter_iff,
    Disk.mem_openDisk_map]
  exact C.open_gate_subset_openDisks (B.gateIdx j) (B.interior h.mem.1 j)

theorem aligned_centers : StrictMono fun i => x (B.alignedDisk h hne i).center := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => sub_pos.mp ?_
  simp only [alignedDisk, B.diskIdx_succ, B.diskIdx_castSucc, Disk.map, align,
    C.queryAxis_center_sub]
  exact mul_pos (C.center_dist_pos _) (B.forward h j)

theorem aligned_height_lt (j : Fin m) :
    y (B.alignedPos h hne (.gate j lower)) < y (B.alignedPos h hne (.gate j upper)) := by
  rw [← sub_pos, alignedPos, alignedPos, align, C.queryAxis_height_sub]
  exact mul_pos (C.g_pos _) (B.forward h j)

theorem aligned_straddle (j : Fin m) :
    0 < y (B.alignedPos h hne (.gate j upper)) ∧ y (B.alignedPos h hne (.gate j lower)) < 0 := by
  have hz : (0 : ℝ) ∈ openSegment ℝ (y (B.alignedPos h hne (.gate j lower)))
      (y (B.alignedPos h hne (.gate j upper))) := by
    rw [openSegment_symm]
    obtain ⟨a, b, ha, hb, hab, he⟩ := B.aligned_contact_mem h hne j
    exact ⟨a, b, ha, hb, hab, (congrArg y he).trans (B.aligned_axis h hne _)⟩
  rw [openSegment_eq_Ioo (B.aligned_height_lt h hne j)] at hz
  exact ⟨hz.2, hz.1⟩

end DetourBlock
end DiskChain
end DelaunayStretch
