module

public import DelaunayChains.DiskChain
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

variable {n : ℕ} (C : DiskChain n)

structure IsNormalized : Prop where
  source : C.pos .source = 0
  sink : C.pos .sink = !₂[1, 0]

namespace IsNormalized

variable {C} (h : IsNormalized C)
include h

theorem source_x : x (C.pos .source) = 0 := by rw [h.source]; rfl

theorem sink_x : x (C.pos .sink) = 1 := by rw [h.sink]; rfl

theorem L_eq_one : C.L = 1 := by rw [C.L_eq, h.source_x, h.sink_x, sub_zero]

end IsNormalized

def normalization : Pt ≃ᵃ[ℝ] Pt :=
  (AffineEquiv.vaddConst ℝ (C.pos .source)).symm.trans
    (LinearEquiv.smulOfNeZero ℝ Pt C.L⁻¹ (inv_ne_zero C.L_pos.ne')).toAffineEquiv

theorem normalization_apply (p : Pt) :
    normalization C p = C.L⁻¹ • (p - C.pos .source) := rfl

theorem normalization_dist (p q : Pt) :
    dist (normalization C p) (normalization C q) = dist p q / C.L := by
  rw [normalization_apply, normalization_apply, dist_smul₀, dist_sub_right,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr C.L_pos), inv_mul_eq_div]

theorem normalization_x (p : Pt) :
    x (normalization C p) = C.L⁻¹ * (x p - x (C.pos .source)) := rfl

theorem normalization_y (p : Pt) : y (normalization C p) = C.L⁻¹ * y p := by
  change C.L⁻¹ * (y p - y (C.pos .source)) = _
  rw [← C.start, C.axis, sub_zero]

theorem normalization_x_lt {p q : Pt} (h : x p < x q) :
    x (normalization C p) < x (normalization C q) := by
  rw [normalization_x, normalization_x]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (inv_pos.mpr C.L_pos)

def normalizedDisk (O : Disk) : Disk where
  center := normalization C O.center
  radius := O.radius / C.L
  radius_pos := div_pos O.radius_pos C.L_pos

theorem normalization_mem_circle (O : Disk) (p : Pt) :
    normalization C p ∈ (normalizedDisk C O).circle ↔ p ∈ O.circle := by
  rw [Disk.mem_circle, Disk.mem_circle]
  change dist (normalization C p) (normalization C O.center) = O.radius / C.L ↔ _
  rw [normalization_dist, div_left_inj₀ C.L_pos.ne']

theorem normalized_crossing (j : Fin n) :
    (normalizedDisk C (C.disk j.castSucc)).circle ∩ (normalizedDisk C (C.disk j.succ)).circle =
      {normalization C (C.pos (.gate j upper)), normalization C (C.pos (.gate j lower))} := by
  ext z
  obtain ⟨p, rfl⟩ := (normalization C).surjective z
  rw [mem_inter_iff, normalization_mem_circle, normalization_mem_circle, ← mem_inter_iff,
    C.crossing]
  simp only [mem_insert_iff, mem_singleton_iff, AffineEquiv.apply_eq_iff_eq]

theorem normalizedDisk_arcPos (O : Disk) (s : Side) (p : Pt) :
    (normalizedDisk C O).arcPos s (normalization C p) = O.arcPos s p := by
  have hr : (normalizedDisk C O).radial s (normalization C p) =
      (C.L⁻¹ : ℝ) * O.radial s p := by
    cases s <;> apply Complex.ext <;>
      simp [Disk.radial, normalizedDisk, normalization_x, normalization_y] <;> ring
  rw [Disk.arcPos, hr, Complex.arg_ofReal_mul (inv_pos.mpr C.L_pos)]
  rfl

def normalizedChain : DiskChain n where
  disk i := normalizedDisk C (C.disk i)
  pos v := normalization C (C.pos v)
  contact i := normalization C (C.contact i)
  start := congrArg (normalization C) C.start
  finish := congrArg (normalization C) C.finish
  axis i := by rw [normalization_y, C.axis, mul_zero]
  source_on := (normalization_mem_circle C _ _).mpr C.source_on
  sink_on := (normalization_mem_circle C _ _).mpr C.sink_on
  crossing := normalized_crossing C
  straddle j := by
    rw [normalization_y, normalization_y]
    exact ⟨mul_pos (inv_pos.mpr C.L_pos) (C.straddle j).1,
      mul_neg_of_pos_of_neg (inv_pos.mpr C.L_pos) (C.straddle j).2⟩
  contact_mem j := (image_openSegment ℝ (normalization C).toAffineMap _ _).subset
    (mem_image_of_mem _ (C.contact_mem j))
  centers _ _ h := normalization_x_lt C (C.centers h)
  contacts _ _ h := normalization_x_lt C (C.contacts h)
  ordered i s := by
    rw [normalizedDisk_arcPos, normalizedDisk_arcPos]
    exact C.ordered i s

theorem normalizedChain_isNormalized : IsNormalized (normalizedChain C) := by
  constructor
  · change normalization C (C.pos .source) = 0
    rw [normalization_apply, sub_self, smul_zero]
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change x (normalization C (C.pos .sink)) = 1
      rw [normalization_x, ← C.L_eq, inv_mul_cancel₀ C.L_pos.ne']
    · change y (normalization C (C.pos .sink)) = 0
      rw [normalization_y, ← C.finish, C.axis, mul_zero]

theorem normalizedChain_L : (normalizedChain C).L = 1 :=
  (normalizedChain_isNormalized C).L_eq_one

theorem normalizedChain_g (i : Fin (n + 2)) : (normalizedChain C).g i = C.g i / C.L :=
  normalization_dist C _ _

theorem normalizedChain_rail (i : Fin (n + 1)) (s : Side) :
    (normalizedChain C).rail i s = C.rail i s / C.L := by
  simp only [DiskChain.rail, normalizedChain, normalizedDisk_arcPos]
  exact div_mul_eq_mul_div _ _ _

theorem normalizedChain_weight (e : Edge n) :
    (normalizedChain C).weight e = C.weight e / C.L := by
  cases e with
  | rail i s => exact normalizedChain_rail C i s
  | rung j => exact normalizedChain_g C _

theorem normalizedChain_cost (a b : Node n) :
    cost (normalizedChain C).weight a b = cost C.weight a b / C.L := by
  cases a <;> cases b <;> simp only [cost, normalizedChain_weight, zero_div] <;>
    exact div_right_comm _ _ _

theorem normalizedChain_walkCost {a b : Node n} (p : (graph n).Walk a b) :
    walkCost (cost (normalizedChain C).weight) p = walkCost (cost C.weight) p / C.L := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [walkCost_cons, walkCost_cons, normalizedChain_cost, ih, add_div]

theorem normalizedChain_P : (normalizedChain C).P = C.P / C.L := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_shortest _ C.weight_nonneg
    refine (pathDist_le_walkCost _ (cost_nonneg _ (normalizedChain C).weight_nonneg)
      p.val).trans_eq ?_
    rw [normalizedChain_walkCost, hp]
    rfl
  · obtain ⟨p, hp⟩ := exists_shortest _ (normalizedChain C).weight_nonneg
    rw [normalizedChain_walkCost] at hp
    exact ((div_le_div_iff_of_pos_right C.L_pos).mpr
      (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val)).trans_eq hp

end DelaunayChains.MaximalChain
