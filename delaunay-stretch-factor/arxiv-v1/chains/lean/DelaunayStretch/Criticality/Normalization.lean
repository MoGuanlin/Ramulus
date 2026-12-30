module

public import DelaunayStretch.Criticality.MotionRailOrder
public import DelaunayStretch.Criticality.WedgeCurvature

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set

variable {n : ℕ}

namespace Ladder

variable {w w' : Edge n → ℝ} {a : ℝ}

theorem cost_scale (h : ∀ e, w' e = a * w e) (u v : Node n) :
    cost w' u v = a * cost w u v := by
  cases u <;> cases v <;> simp only [cost, h, mul_zero, mul_div_assoc]

theorem walkCost_scale (h : ∀ e, w' e = a * w e) {u v : Node n} (p : (graph n).Walk u v) :
    walkCost (cost w') p = a * walkCost (cost w) p := by
  induction p with
  | nil => rw [walkCost_nil, walkCost_nil, mul_zero]
  | cons _ _ ih => rw [walkCost_cons, walkCost_cons, cost_scale h, ih, mul_add]

theorem P_scale (hw : ∀ e, 0 ≤ w e) (ha : 0 ≤ a) (h : ∀ e, w' e = a * w e) :
    P w' = a * P w := by
  have hw' (e : Edge n) : 0 ≤ w' e := (h e).symm ▸ mul_nonneg ha (hw e)
  obtain ⟨p, hp⟩ := exists_shortest w hw
  obtain ⟨q, hq⟩ := exists_shortest w' hw'
  apply le_antisymm
  · rw [← hp, ← walkCost_scale h]
    exact pathDist_le_walkCost _ (cost_nonneg w' hw') p.val
  · rw [← hq, walkCost_scale h]
    exact mul_le_mul_of_nonneg_left (pathDist_le_walkCost _ (cost_nonneg w hw) q.val) ha

end Ladder

namespace DiskChain

variable (C : DiskChain n)

def normalizePoint : Pt ≃ᵃ[ℝ] Pt :=
  (AffineEquiv.vaddConst ℝ (C.pos .source)).symm.trans
    (LinearEquiv.smulOfNeZero ℝ Pt C.L⁻¹ (inv_pos.mpr C.L_pos).ne').toAffineEquiv

theorem normalizePoint_apply (p : Pt) :
    C.normalizePoint p = C.L⁻¹ • (p - C.pos .source) := rfl

theorem x_normalizePoint (p : Pt) :
    x (C.normalizePoint p) = C.L⁻¹ * (x p - x (C.pos .source)) := rfl

theorem y_normalizePoint (p : Pt) : y (C.normalizePoint p) = C.L⁻¹ * y p := by
  change C.L⁻¹ * (y p - y (C.pos .source)) = _
  rw [C.source_axis, sub_zero]

theorem x_normalizePoint_lt_iff (p q : Pt) :
    x (C.normalizePoint p) < x (C.normalizePoint q) ↔ x p < x q := by
  rw [C.x_normalizePoint, C.x_normalizePoint, mul_lt_mul_iff_right₀ (inv_pos.mpr C.L_pos),
    sub_lt_sub_iff_right]

theorem dist_normalizePoint (p q : Pt) :
    dist (C.normalizePoint p) (C.normalizePoint q) = C.L⁻¹ * dist p q := by
  rw [C.normalizePoint_apply, C.normalizePoint_apply, dist_smul₀, dist_sub_right,
    Real.norm_of_nonneg (inv_pos.mpr C.L_pos).le]

@[simp] theorem normalizePoint_source : C.normalizePoint (C.pos .source) = 0 := by
  rw [C.normalizePoint_apply, sub_self, smul_zero]

@[simp] theorem normalizePoint_sink : C.normalizePoint (C.pos .sink) = !₂[1, 0] := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (C.normalizePoint (C.pos .sink)) = 1
    rw [C.x_normalizePoint, ← C.L_eq, inv_mul_cancel₀ C.L_pos.ne']
  · change y (C.normalizePoint (C.pos .sink)) = 0
    rw [C.y_normalizePoint, C.sink_axis, mul_zero]

def normalizeDisk (O : Disk) : Disk :=
  ⟨C.normalizePoint O.center, C.L⁻¹ * O.radius, mul_pos (inv_pos.mpr C.L_pos) O.radius_pos⟩

@[simp] theorem normalizeDisk_center (O : Disk) :
    (C.normalizeDisk O).center = C.normalizePoint O.center := rfl

@[simp] theorem normalizeDisk_radius (O : Disk) :
    (C.normalizeDisk O).radius = C.L⁻¹ * O.radius := rfl

theorem mem_circle_normalizeDisk (O : Disk) (p : Pt) :
    C.normalizePoint p ∈ (C.normalizeDisk O).circle ↔ p ∈ O.circle := by
  rw [Disk.mem_circle, Disk.mem_circle, normalizeDisk, C.dist_normalizePoint,
    mul_right_inj' (inv_pos.mpr C.L_pos).ne']

theorem circle_normalizeDisk (O : Disk) :
    (C.normalizeDisk O).circle = C.normalizePoint '' O.circle := by
  ext p
  obtain ⟨p, rfl⟩ := C.normalizePoint.surjective p
  rw [C.mem_circle_normalizeDisk, C.normalizePoint.injective.mem_set_image]

theorem radial_normalizeDisk (O : Disk) (s : Side) (p : Pt) :
    (C.normalizeDisk O).radial s (C.normalizePoint p) = (C.L⁻¹ : ℝ) * O.radial s p := by
  cases s <;> apply Complex.ext <;>
    simp [Disk.radial, normalizeDisk, C.x_normalizePoint, C.y_normalizePoint,
      ← mul_sub, sub_sub_sub_cancel_right]

theorem arcPos_normalizeDisk (O : Disk) (s : Side) (p : Pt) :
    (C.normalizeDisk O).arcPos s (C.normalizePoint p) = O.arcPos s p := by
  rw [Disk.arcPos, C.radial_normalizeDisk, Complex.arg_ofReal_mul (inv_pos.mpr C.L_pos)]
  rfl

structure IsNormalized : Prop where
  source : C.pos .source = 0
  sink : C.pos .sink = !₂[1, 0]

def normalized : DiskChain n where
  disk i := C.normalizeDisk (C.disk i)
  pos v := C.normalizePoint (C.pos v)
  contact k := C.normalizePoint (C.contact k)
  start := congrArg C.normalizePoint C.start
  finish := congrArg C.normalizePoint C.finish
  axis k := by rw [C.y_normalizePoint, C.axis, mul_zero]
  source_on := (C.mem_circle_normalizeDisk _ _).mpr C.source_on
  sink_on := (C.mem_circle_normalizeDisk _ _).mpr C.sink_on
  crossing j := by
    rw [C.circle_normalizeDisk, C.circle_normalizeDisk, ← image_inter C.normalizePoint.injective,
      C.crossing, image_pair]
  straddle j := by
    rw [C.y_normalizePoint, C.y_normalizePoint]
    exact ⟨mul_pos (inv_pos.mpr C.L_pos) (C.straddle j).1,
      mul_neg_of_pos_of_neg (inv_pos.mpr C.L_pos) (C.straddle j).2⟩
  contact_mem j := by
    have hseg (p q : Pt) : C.normalizePoint '' openSegment ℝ p q =
        openSegment ℝ (C.normalizePoint p) (C.normalizePoint q) :=
      image_openSegment ℝ C.normalizePoint.toAffineMap p q
    rw [← hseg]
    exact mem_image_of_mem _ (C.contact_mem j)
  centers := fun _ _ h => (C.x_normalizePoint_lt_iff _ _).mpr (C.centers h)
  contacts := fun _ _ h => (C.x_normalizePoint_lt_iff _ _).mpr (C.contacts h)
  ordered i s := by
    rw [C.arcPos_normalizeDisk, C.arcPos_normalizeDisk]
    exact C.ordered i s

@[simp] theorem normalized_disk (i : Fin (n + 1)) :
    C.normalized.disk i = C.normalizeDisk (C.disk i) := rfl

@[simp] theorem normalized_pos (v : Tag n) :
    C.normalized.pos v = C.normalizePoint (C.pos v) := rfl

@[simp] theorem normalized_contact (k : Fin (n + 2)) :
    C.normalized.contact k = C.normalizePoint (C.contact k) := rfl

theorem isNormalized_normalized : C.normalized.IsNormalized :=
  ⟨C.normalizePoint_source, C.normalizePoint_sink⟩

theorem normalized_g (k : Fin (n + 2)) : C.normalized.g k = C.L⁻¹ * C.g k :=
  C.dist_normalizePoint _ _

theorem normalized_h (k : Fin (n + 2)) : C.normalized.h k = C.L⁻¹ * C.h k := by
  rw [h, h, C.normalized_g, mul_div_assoc]

theorem normalized_rail (i : Fin (n + 1)) (s : Side) :
    C.normalized.rail i s = C.L⁻¹ * C.rail i s := by
  simp only [rail, C.normalized_disk, C.normalized_pos, C.normalizeDisk_radius,
    C.arcPos_normalizeDisk, mul_assoc]

theorem normalized_weight (e : Edge n) : C.normalized.weight e = C.L⁻¹ * C.weight e := by
  cases e with
  | rail i s => exact C.normalized_rail i s
  | rung j => exact C.normalized_g j.castSucc.succ

theorem normalized_P_eq_mul : C.normalized.P = C.L⁻¹ * C.P :=
  P_scale C.weight_nonneg (inv_pos.mpr C.L_pos).le C.normalized_weight

@[simp] theorem normalized_P : C.normalized.P = C.P / C.L := by
  rw [C.normalized_P_eq_mul, inv_mul_eq_div]

namespace IsNormalized

variable {C : DiskChain n}

theorem L_eq_one (h : C.IsNormalized) : C.L = 1 := by
  rw [C.L_eq, h.source, h.sink]
  exact sub_zero (1 : ℝ)

theorem x_contact_mem (h : C.IsNormalized) (k : Fin (n + 2)) :
    x (C.contact k) ∈ Icc (0 : ℝ) 1 := by
  have hk : x (C.contact k) ∈ Icc (x (C.contact 0)) (x (C.contact (Fin.last (n + 1)))) :=
    ⟨C.contacts.monotone (Fin.zero_le k), C.contacts.monotone (Fin.le_last k)⟩
  rw [C.start, C.finish, h.source, h.sink] at hk
  exact hk

theorem axial_mem (h : C.IsNormalized) (i : Fin (n + 1)) :
    (C.disk i).axialLeft ∈ Icc (0 : ℝ) 1 ∧ (C.disk i).axialRight ∈ Icc (0 : ℝ) 1 := by
  have hb := C.axial_bounds i
  rw [h.source, h.sink] at hb
  have hlr := ((C.disk i).axialLeft_lt_axialRight_iff.mpr (C.abs_y_center_lt_radius i)).le
  exact ⟨⟨hb.1, hlr.trans hb.2⟩, ⟨hb.1.trans hlr, hb.2⟩⟩

end IsNormalized

@[simp] theorem normalized_L : C.normalized.L = 1 := C.isNormalized_normalized.L_eq_one

theorem normalized_ratio : C.normalized.P / C.normalized.L = C.P / C.L := by
  rw [C.normalized_P, C.normalized_L, div_one]

end DiskChain

end DelaunayStretch
