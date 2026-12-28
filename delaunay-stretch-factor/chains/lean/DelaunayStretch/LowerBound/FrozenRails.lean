module

public import DelaunayStretch.LowerBound.GatePencil
public import DelaunayStretch.Transfer.RailOrder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

def sideSign : Side → ℝ
  | upper => 1
  | lower => -1

def railAngle (s : Side) (φ z : ℝ) : ℝ := arcsin z + sideSign s * φ

theorem railAngle_signed {e : ℝ} (he : |e| = 1) (s : Side) (θ z : ℝ) :
    railAngle s (e * θ) z =
      if sideSign s = e then railShortAngle θ z else railLongAngle θ z := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;> cases s <;>
    norm_num [railAngle, sideSign, railShortAngle, railLongAngle, sub_eq_add_neg]

namespace PlanarGate

variable (G : PlanarGate) {r : ℝ}

theorem arcPoint_endpoint (hh : 0 < G.h) (hr : G.h < r) (s : Side) :
    (G.disk r (hh.trans hr)).arcPoint s (π / 2 - railAngle s G.angle (G.h / r)) =
      G.endpoint s := by
  have hp := hh.trans hr
  have hs : r * sin (arcsin (G.h / r)) = G.h := by
    rw [sin_arcsin (neg_one_lt_zero.trans (div_pos hh hp)).le ((div_lt_one hp).mpr hr).le,
      mul_div_cancel₀ _ hp.ne']
  have hc : r * cos (arcsin (G.h / r)) = G.offset r := by
    rw [G.offset_eq_mul_d hp, cos_arcsin, d]
  cases s <;> apply pt_ext <;> simp only [endpoint, x_line, y_line] <;>
    simp [Disk.arcPoint, disk, center, x, y, railAngle, sideSign, sin_pi_div_two_sub,
      cos_pi_div_two_sub, sin_add, cos_add, mul_add, mul_sub, ← mul_assoc, hs, hc] <;> ring

theorem arcPos_endpoint (hh : 0 < G.h) (hr : G.h < r) (s : Side)
    (ha : π / 2 - railAngle s G.angle (G.h / r) ∈ Ioc (-π) π) :
    (G.disk r (hh.trans hr)).arcPos s (G.endpoint s) =
      π / 2 - railAngle s G.angle (G.h / r) := by
  rw [← G.arcPoint_endpoint hh hr s, Disk.arcPos_arcPoint _ _ ha]

end PlanarGate

theorem sub_lt_arcsin_sub {a b : ℝ} (hb : -1 ≤ b) (hba : b < a) (ha : a ≤ 1) :
    a - b < arcsin a - arcsin b := by
  have h := half_pos (sub_pos.mpr (arcsin_lt_arcsin hb hba ha))
  calc
    a - b = |sin (arcsin a) - sin (arcsin b)| := by
      rw [sin_arcsin (hb.trans hba.le) ha, sin_arcsin hb (hba.le.trans ha),
        abs_of_pos (sub_pos.mpr hba)]
    _ ≤ 2 * |sin ((arcsin a - arcsin b) / 2)| := by
      rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ < arcsin a - arcsin b := by
      have hs := abs_sin_lt_abs h.ne'
      rw [abs_of_pos h] at hs
      exact (lt_div_iff₀' two_pos).mp hs

variable {R : ODERootData} {n i : ℕ} {θ : ℝ}

namespace FrozenMesh

variable (M : FrozenMesh R n) (C : LowerNumericCertificate R)
include C

theorem phase_lt_arcsin_drop (hi : i < M.count) {a b : ℝ}
    (ha : a ∈ Icc (M.node i) (M.node (i + 1))) (hb : b ∈ Icc (M.node i) (M.node (i + 1)))
    (hab : a < b) : b - a < arcsin (M.control i a) - arcsin (M.control i b) := by
  have he : M.control i a - M.control i b = b - a := by
    rw [control, control, ← sub_div, div_eq_iff (M.radius_pos C hi).ne', interpolant, interpolant]
    ring
  have h := sub_pos.mp (he.trans_gt (sub_pos.mpr hab))
  rw [← he]
  exact sub_lt_arcsin_sub (neg_one_lt_zero.trans (M.control_mem C hi hb).1).le h
    ((M.control_mem C hi ha).2.trans (by norm_num)).le

theorem angles_strictAntiOn (hi : i < M.count) :
    let I := Icc (M.node i) (M.node (i + 1))
    StrictAntiOn (fun t => railShortAngle t (M.control i t)) I ∧
      StrictAntiOn (fun t => railLongAngle t (M.control i t)) I := by
  constructor <;> intro a ha b hb hab
  · unfold railShortAngle
    linarith only [M.phase_lt_arcsin_drop C hi ha hb hab]
  · unfold railLongAngle
    linarith only [M.phase_lt_arcsin_drop C hi ha hb hab, hab]

theorem railAngle_mem (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1)))
    {e : ℝ} (he : |e| = 1) (s : Side) :
    railAngle s (e * θ) (M.control i θ) ∈ Ioo 0 π := by
  obtain ⟨hs, hl⟩ := M.angles C hi hθ
  rw [railAngle_signed he]
  split <;> constructor <;> linarith only [hs.1, hs.2, hl.1, hl.2, pi_gt_three]

end FrozenMesh

variable (C : LowerNumericCertificate R) (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
include C hi

theorem cellGate_arcPos (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1)))
    (s : Side) :
    let M := meshes R n k
    (cellDisk C k hi).arcPos s ((cellGate R k i θ).endpoint s) =
      π / 2 - (if sideSign s = meshSign k then railShortAngle θ (M.control i θ)
        else railLongAngle θ (M.control i θ)) := by
  intro M
  have hh := (cellGate_crossesAxis C k hi hθ).1
  have hr : (cellGate R k i θ).h < M.radius i := by
    rw [cellGate_h]
    exact M.interpolant_lt_radius C hi hθ
  have he := railAngle_signed (abs_meshSign k) s θ (M.control i θ)
  rw [← cellGate_disk C k hi θ, PlanarGate.arcPos_endpoint _ hh hr s, cellGate_h]
  · exact congrArg (fun a => π / 2 - a) he
  · rw [cellGate_h]
    change π / 2 - railAngle s (meshSign k * θ) (M.control i θ) ∈ Ioc (-π) π
    obtain ⟨hl, hu⟩ := M.railAngle_mem C hi hθ (abs_meshSign k) s
    constructor <;> linarith only [hl, hu, pi_pos]

theorem strictMonoOn_cellGate_arcPos (s : Side) :
    let M := meshes R n k
    StrictMonoOn (fun t => (cellDisk C k hi).arcPos s ((cellGate R k i t).endpoint s))
      (Icc (M.node i) (M.node (i + 1))) := by
  intro M a ha b hb hab
  dsimp only
  rw [cellGate_arcPos C k hi ha, cellGate_arcPos C k hi hb]
  obtain ⟨hs, hl⟩ := M.angles_strictAntiOn C hi
  apply sub_lt_sub_left
  split
  · exact hs ha hb hab
  · exact hl ha hb hab

theorem cellDisk_ordered (s : Side) :
    (cellDisk C k hi).arcPos s ((nodeGate R k i).endpoint s) <
      (cellDisk C k hi).arcPos s ((nodeGate R k (i + 1)).endpoint s) := by
  have h := (meshes R n k).node_strictMono (Nat.lt_succ_self i)
  rw [← cellGate_left, ← cellGate_right]
  exact strictMonoOn_cellGate_arcPos C k hi s (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem strictMonoOn_cellGate_x (s : Side) :
    let M := meshes R n k
    StrictMonoOn (fun t => x ((cellGate R k i t).endpoint s)) (Icc (M.node i) (M.node (i + 1))) := by
  intro M a ha b hb hab
  let O := cellDisk C k hi
  have hm (t : ℝ) (ht : t ∈ Icc (M.node i) (M.node (i + 1))) :
      O.arcPos s ((cellGate R k i t).endpoint s) ∈ Icc (-(π / 2)) (π / 2) := by
    rw [cellGate_arcPos C k hi ht, ← railAngle_signed (abs_meshSign k)]
    obtain ⟨hl, hu⟩ := M.railAngle_mem C hi ht (abs_meshSign k) s
    constructor <;> linarith only [hl, hu]
  dsimp only
  rw [← O.arcPoint_arcPos s (cellGate_endpoint_mem_circle C k hi ha s),
    ← O.arcPoint_arcPos s (cellGate_endpoint_mem_circle C k hi hb s), O.x_arcPoint, O.x_arcPoint]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (strictMonoOn_sin (hm a ha) (hm b hb)
    (strictMonoOn_cellGate_arcPos C k hi s ha hb hab)) O.radius_pos) _

theorem continuousOn_cellGate_arcPos (s : Side) :
    let M := meshes R n k
    ContinuousOn (fun t => (cellDisk C k hi).arcPos s ((cellGate R k i t).endpoint s))
      (Icc (M.node i) (M.node (i + 1))) := by
  intro M
  have hc : Continuous (M.control i) :=
    ((continuous_const.sub (continuous_const.mul (continuous_id'.sub continuous_const))).div_const _)
  refine ContinuousOn.congr ?_ (fun t ht => cellGate_arcPos C k hi ht s)
  by_cases he : sideSign s = meshSign k
  · simp only [ite_eq_left he, railShortAngle]
    exact (continuous_const.sub ((continuous_arcsin.comp hc).add continuous_id')).continuousOn
  · simp only [ite_eq_right he, railLongAngle]
    exact (continuous_const.sub ((continuous_arcsin.comp hc).sub continuous_id')).continuousOn

theorem cellGate_endpoint_image (s : Side) :
    let M := meshes R n k
    let O := cellDisk C k hi
    (fun t => (cellGate R k i t).endpoint s) '' Icc (M.node i) (M.node (i + 1)) =
      O.arcPoint s '' Icc (O.arcPos s ((nodeGate R k i).endpoint s))
        (O.arcPos s ((nodeGate R k (i + 1)).endpoint s)) := by
  intro M O
  have he := (continuousOn_cellGate_arcPos C k hi s).image_Icc_of_monotoneOn
    (M.node_strictMono (Nat.lt_succ_self i)).le (strictMonoOn_cellGate_arcPos C k hi s).monotoneOn
  rw [cellGate_left, cellGate_right] at he
  rw [← he, image_image]
  exact image_congr fun t ht =>
    (O.arcPoint_arcPos s (cellGate_endpoint_mem_circle C k hi ht s)).symm

def gateRail (O : Disk) (A B : PlanarGate) (s : Side) : ℝ :=
  O.radius * (O.arcPos s (B.endpoint s) - O.arcPos s (A.endpoint s))

theorem cellGate_rail (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1)))
    (s : Side) :
    let M := meshes R n k
    let f := M.cellFlow i θ
    let u := M.width (M.node i)
    gateRail (cellDisk C k hi) (nodeGate R k i) (cellGate R k i θ) s =
      if sideSign s = meshSign k then f.shortLength u else f.longLength u := by
  intro M f u
  have hl := left_mem_Icc.mpr (hθ.1.trans hθ.2)
  rw [gateRail, ← cellGate_left, cellGate_arcPos C k hi hθ, cellGate_arcPos C k hi hl,
    show (cellDisk C k hi).radius = M.radius i from rfl]
  split <;> simp only [railShortAngle, railLongAngle, RailState.shortLength,
    RailState.longLength, f, u, FrozenMesh.cellFlow, FrozenMesh.interpolant] <;> ring

theorem cellDisk_rail (s : Side) :
    let M := meshes R n k
    let f := M.cellFlow i (M.node (i + 1))
    let u := M.width (M.node i)
    gateRail (cellDisk C k hi) (nodeGate R k i) (nodeGate R k (i + 1)) s =
      if sideSign s = meshSign k then f.shortLength u else f.longLength u := by
  have h := (meshes R n k).node_strictMono (Nat.lt_succ_self i)
  simpa only [cellGate_right] using cellGate_rail C k hi (right_mem_Icc.mpr h.le) s

theorem cellDisk_rail_balance :
    let M := meshes R n k
    let w := gateRail (cellDisk C k hi) (nodeGate R k i) (nodeGate R k (i + 1))
    (w upper + w lower) / 2 = (M.cellFlow i (M.node (i + 1))).H ∧
      w upper - w lower = 2 * (meshSign k * (nodeGate R k (i + 1)).h -
        meshSign k * (nodeGate R k i).h) := by
  simp only [cellDisk_rail C k hi, nodeGate_h, RailState.shortLength, RailState.longLength,
    FrozenMesh.cellFlow_right_width, sideSign]
  rcases eq_or_eq_neg_of_abs_eq (abs_meshSign k) with he | he <;>
    norm_num [he] <;> ring

end DelaunayStretch.LowerBound
