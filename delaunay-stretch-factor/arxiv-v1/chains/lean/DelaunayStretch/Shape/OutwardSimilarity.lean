module

public import DelaunayStretch.Shape.OutwardStump
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Side SignedCircleCosts
open scoped ContDiff Topology

namespace Disk

variable (O : Disk) {r : ℝ} (hr : 0 < r)

def dilate : Disk := ⟨r • O.center, r * O.radius, mul_pos hr O.radius_pos⟩

theorem mem_circle_dilate (p : Pt) : r • p ∈ (O.dilate hr).circle ↔ p ∈ O.circle := by
  rw [mem_circle, mem_circle, dilate, dist_smul₀, Real.norm_of_nonneg hr.le, mul_right_inj' hr.ne']

theorem radial_dilate (s : Side) (p : Pt) :
    (O.dilate hr).radial s (r • p) = (r : ℂ) * O.radial s p := by
  cases s <;> apply Complex.ext <;> simp [radial, dilate, x, y, mul_sub]

theorem arcPos_dilate (s : Side) (p : Pt) :
    (O.dilate hr).arcPos s (r • p) = O.arcPos s p := by
  rw [arcPos, O.radial_dilate hr, Complex.arg_ofReal_mul hr]
  rfl

end Disk

structure DirectSimilarity where
  origin : Pt
  image : Pt
  scale : ℝ
  turn : ℝ
  scale_pos : 0 < scale

namespace DirectSimilarity

variable (S : DirectSimilarity)

def frame : Pt ≃ᵃⁱ[ℝ] Pt :=
  (queryAxis (S.scale • S.origin) (norm_rotationAxis S.turn)).trans
    (AffineIsometryEquiv.vaddConst ℝ S.image)

theorem det_frame : LinearEquiv.det S.frame.linear = 1 :=
  det_queryAxis _ (norm_rotationAxis S.turn)

def point : Pt →ᵃ[ℝ] Pt :=
  S.frame.toAffineEquiv.toAffineMap.comp
    (S.scale • (LinearMap.id : Pt →ₗ[ℝ] Pt)).toAffineMap

theorem point_eq_frame (p : Pt) : S.point p = S.frame (S.scale • p) := rfl

theorem point_apply (p : Pt) :
    S.point p = S.image + S.scale • rotateVector S.turn (p - S.origin) := by
  have h := rotateAbout_sub (S.scale • S.origin) S.turn (S.scale • p)
  change queryAxis _ _ _ + _ - _ = rotateVector S.turn (_ - _) at h
  rw [add_sub_cancel_right, ← smul_sub, rotateVector_smul] at h
  change queryAxis _ _ (S.scale • p) + S.image = _
  rw [h, add_comm]

@[simp] theorem point_origin : S.point S.origin = S.image := by
  rw [S.point_eq_frame]
  change queryAxis _ _ _ + S.image = _
  rw [queryAxis_apply, sub_self, map_zero, mul_zero, map_zero, zero_add]

theorem point_sub (p q : Pt) :
    S.point p - S.point q = S.scale • rotateVector S.turn (p - q) := by
  have h := rotateAbout_sub_rotateAbout S.origin S.turn p q
  rw [rotateAbout_apply, rotateAbout_apply, add_sub_add_left_eq_sub] at h
  rw [S.point_apply, S.point_apply, add_sub_add_left_eq_sub, ← smul_sub, ← h]
  rfl

theorem dist_point (p q : Pt) : dist (S.point p) (S.point q) = S.scale * dist p q := by
  rw [S.point_eq_frame, S.point_eq_frame, S.frame.dist_map, dist_smul₀,
    Real.norm_of_nonneg S.scale_pos.le]

def disk (O : Disk) : Disk := (O.dilate S.scale_pos).map S.frame

@[simp] theorem disk_center (O : Disk) : (S.disk O).center = S.point O.center := rfl

@[simp] theorem disk_radius (O : Disk) : (S.disk O).radius = S.scale * O.radius := rfl

theorem mem_circle (O : Disk) (p : Pt) : S.point p ∈ (S.disk O).circle ↔ p ∈ O.circle := by
  rw [disk, point_eq_frame, Disk.mem_circle_map, Disk.mem_circle_dilate]

theorem point_tip (O : Disk) (θ φ : ℝ) (s : Side) :
    S.point (tip O θ φ s) = tip (S.disk O) θ (φ + S.turn) s := by
  suffices S.point (tip O θ φ s) - S.point O.center =
      tip (S.disk O) θ (φ + S.turn) s - S.point O.center from sub_left_inj.mp this
  rw [S.point_sub, ← S.disk_center]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [tip, chordPoint, halfWidth, rotateVector, quarterTurn, x, y, cos_add, sin_add] <;>
      ring

theorem arcPos_sub_map (O : Disk) (s : Side) {e : Pt ≃ᵃⁱ[ℝ] Pt}
    (he : LinearEquiv.det e.linear = 1) {p q : Pt} (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (ho : O.arcPos s p ≤ O.arcPos s q)
    (hd : ((S.disk O).map e).arcPos s (e (S.point p)) ≤
      ((S.disk O).map e).arcPos s (e (S.point q))) :
    ((S.disk O).map e).arcPos s (e (S.point q)) -
        ((S.disk O).map e).arcPos s (e (S.point p)) = O.arcPos s q - O.arcPos s p := by
  have hf : LinearEquiv.det (S.frame.trans e).linear = 1 := by
    change LinearEquiv.det (S.frame.linear.trans e.linear) = 1
    rw [LinearEquiv.det_trans, S.det_frame, he, one_mul]
  have h := (O.dilate S.scale_pos).arcPos_sub_map s hf
    ((O.mem_circle_dilate S.scale_pos p).mpr hp) ((O.mem_circle_dilate S.scale_pos q).mpr hq)
    (by rw [O.arcPos_dilate, O.arcPos_dilate]; exact ho) hd
  rw [O.arcPos_dilate, O.arcPos_dilate] at h
  exact h

end DirectSimilarity

namespace DiskChain

variable {n m : ℕ} {C D : DiskChain n} {l : Fin (n + 2)} {i : Fin (n + 1)}
  {S : DirectSimilarity} {e : Pt ≃ᵃⁱ[ℝ] Pt}

structure OutwardSimilarity (C D : DiskChain n) (l : Fin (n + 2))
    (S : DirectSimilarity) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  direct : LinearEquiv.det e.linear = 1
  pos : ∀ k, l ≤ k → ∀ s, D.pos (tag k s) = e (S.point (C.pos (tag k s)))
  disk : ∀ j : Fin (n + 1), l < j.succ → D.disk j = (S.disk (C.disk j)).map e

namespace OutwardSimilarity

variable (hs : C.OutwardSimilarity D l S e)
include hs

theorem sink : D.pos .sink = e (S.point (C.pos .sink)) := by
  simpa only [tag_last] using hs.pos _ (Fin.le_last l) upper

theorem g_eq (k : Fin (n + 2)) (hk : l ≤ k) : D.g k = S.scale * C.g k := by
  rw [g, g, hs.pos _ hk, hs.pos _ hk, e.dist_map, S.dist_point]

theorem h_eq (k : Fin (n + 2)) (hk : l ≤ k) : D.h k = S.scale * C.h k := by
  rw [h, h, hs.g_eq k hk, mul_div_assoc]

theorem radius_eq (hi : l < i.succ) : (D.disk i).radius = S.scale * (C.disk i).radius := by
  rw [hs.disk i hi]
  rfl

theorem rail_eq (j : Fin (n + 1)) (hj : l < j.succ) (s : Side) :
    D.rail j s = S.scale * C.rail j s := by
  have ha := hs.pos _ (Fin.le_castSucc_iff.mpr hj) s
  have hb := hs.pos _ hj.le s
  have ho := D.ordered j s
  rw [hs.disk j hj, ha, hb] at ho
  rw [rail, rail, hs.radius_eq hj, hs.disk j hj, ha, hb,
    S.arcPos_sub_map _ s hs.direct (C.entrance_on j s) (C.exit_on j s) (C.ordered j s) ho,
    mul_assoc]

theorem outwardTurns_iff {f : Fin (n + 2) → ℝ} :
    D.OutwardTurns f l ↔ C.OutwardTurns f l := by
  refine ⟨fun hd => ?_, fun hc => hc.of_scaled_rails hs.h_eq hs.rail_eq⟩
  apply hd.of_scaled_rails (r := S.scale⁻¹)
  · intro k hk
    rw [hs.h_eq k hk, inv_mul_cancel_left₀ S.scale_pos.ne']
  · intro j hj s
    rw [hs.rail_eq j hj, inv_mul_cancel_left₀ S.scale_pos.ne']

theorem outwardMean : D.outwardMean l = S.scale * C.outwardMean l :=
  outwardMean_of_scaled_rails hs.rail_eq

end OutwardSimilarity

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] {M : C.Motion T} {t : T}

structure CarriesExterior (M : C.Motion T) (t : T) (l : Fin (n + 2))
    (S : DirectSimilarity) : Prop where
  pos : ∀ k, l ≤ k → ∀ s, M.pos t (tag k s) = S.point (C.pos (tag k s))
  disk : ∀ j : Fin (n + 1), l < j.succ → M.disk t j = S.disk (C.disk j)

namespace CarriesExterior

variable (hs : M.CarriesExterior t l S)
include hs

theorem incident (hi : l < i.succ) (s : Side) :
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
    M.pos t (tag i.succ s) ∈ (M.disk t i).circle := by
  rw [hs.disk i hi, hs.pos _ (Fin.le_castSucc_iff.mpr hi), hs.pos _ hi.le,
    S.mem_circle, S.mem_circle]
  exact ⟨C.entrance_on i s, C.exit_on i s⟩

theorem preserves_tie (hi : l < i.succ) (s : Side) (hz : C.rail i s = 0) :
    M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s) := by
  rw [hs.pos _ (Fin.le_castSucc_iff.mpr hi), hs.pos _ hi.le, (C.rail_eq_zero_iff i s).mp hz]

theorem formalChord_eq (hi : l < i.succ) (he : C.Eligible i) :
    formalChord (M.pos t) i.castSucc = formalChord (M.pos t) i.succ := by
  have hq (k : Fin (n + 2)) (hk : l ≤ k) :
      formalChord (M.pos t) k = S.point.linear (formalChord C.pos k) := by
    rw [formalChord, hs.pos _ hk, hs.pos _ hk]
    exact (S.point.linear_apply_vsub _ _).symm
  rw [hq _ (Fin.le_castSucc_iff.mpr hi), hq _ hi.le, ((C.eligible_iff_formalChord i).mp he).2.2]

end CarriesExterior
end Motion

section Stump

variable (C) (i : Fin (n + 1)) (a : ℝ)

def stumpCenter : Pt :=
  levelMidpoint C i.castSucc + (C.h i.castSucc * cot a) • C.normal i.castSucc

def stumpSimilarity : DirectSimilarity where
  origin := (C.disk i).center
  image := C.stumpCenter i a
  scale := if 0 < C.stumpScale i a then C.stumpScale i a else 1
  turn := C.stumpTurn i a
  scale_pos := by split <;> positivity

theorem stumpSimilarity_center :
    ((C.stumpSimilarity i a).disk (C.disk i)).center = C.stumpCenter i a :=
  (C.stumpSimilarity i a).point_origin

theorem stumpSimilarity_exit (s : Side) :
    (C.stumpSimilarity i a).point (C.pos (tag i.succ s)) =
      tip ((C.stumpSimilarity i a).disk (C.disk i)) (C.thetaOut i)
        (C.phiOut i + C.stumpTurn i a) s := by
  rw [← (C.diskGates i).exit.tips, DirectSimilarity.point_tip]
  rfl

variable {i a}

theorem stumpSimilarity_scale (ha : 0 < C.stumpScale i a) :
    (C.stumpSimilarity i a).scale = C.stumpScale i a := ite_eq_left ha

theorem stumpSimilarity_radius (ha : 0 < C.stumpScale i a) :
    ((C.stumpSimilarity i a).disk (C.disk i)).radius = C.h i.castSucc / sin a := by
  rw [DirectSimilarity.disk_radius, C.stumpSimilarity_scale ha, C.stumpScale_mul_radius]

theorem stumpSimilarity_point (ha : 0 < C.stumpScale i a) (p : Pt) :
    (C.stumpSimilarity i a).point p = C.stumpCenter i a +
      C.stumpScale i a • rotateVector (C.stumpTurn i a) (p - (C.disk i).center) := by
  rw [DirectSimilarity.point_apply, C.stumpSimilarity_scale ha]
  rfl

variable (hi : i ≠ 0)
include hi

theorem stumpCenter_base : C.stumpCenter i (C.thetaIn i) = (C.disk i).center :=
  (sub_eq_iff_eq_add'.mp (C.center_sub_midpoint_eq_cot hi)).symm

theorem stumpSimilarity_point_base (p : Pt) :
    (C.stumpSimilarity i (C.thetaIn i)).point p = p := by
  have hp : 0 < C.stumpScale i (C.thetaIn i) := (C.stumpScale_base hi).symm ▸ one_pos
  rw [C.stumpSimilarity_point hp, C.stumpCenter_base hi, C.stumpScale_base hi,
    C.stumpTurn_base, rotateVector_zero, one_smul, add_sub_cancel]

theorem stumpSimilarity_disk_base (O : Disk) :
    (C.stumpSimilarity i (C.thetaIn i)).disk O = O := by
  have hp : 0 < C.stumpScale i (C.thetaIn i) := (C.stumpScale_base hi).symm ▸ one_pos
  let Q := (C.stumpSimilarity i (C.thetaIn i)).disk O
  apply (Disk.mk.injEq Q.center Q.radius Q.radius_pos O.center O.radius O.radius_pos).mpr
  simp only [Q, DirectSimilarity.disk_center, DirectSimilarity.disk_radius,
    C.stumpSimilarity_point_base hi, C.stumpSimilarity_scale hp, C.stumpScale_base hi, one_mul,
    and_self]

theorem contDiffAt_stumpCenter :
    ContDiffAt ℝ ∞ (C.stumpCenter i) (C.thetaIn i) := by
  unfold stumpCenter
  simp only [cot_eq_cos_div_sin]
  fun_prop (disch := exact (C.sin_thetaIn_pos hi).ne')

theorem contDiffAt_stumpSimilarity_point (p : Pt) :
    ContDiffAt ℝ ∞ (fun a => (C.stumpSimilarity i a).point p) (C.thetaIn i) := by
  have h := ((contDiff_rotateVector (p - (C.disk i).center)).comp
    (C.contDiff_stumpTurn i)).contDiffAt (x := C.thetaIn i)
  apply ((C.contDiffAt_stumpCenter hi).add ((C.contDiffAt_stumpScale hi).smul h)).congr_of_eventuallyEq
  exact (C.eventually_stumpScale_pos hi).mono fun _ ha => C.stumpSimilarity_point ha p

theorem stumpSimilarity_sink (ha : 0 < C.stumpScale i a) :
    (C.stumpSimilarity i a).point (C.pos .sink) - levelMidpoint C i.castSucc =
      (C.outwardStump hi).Z a := by
  rw [C.stumpSimilarity_point ha, stumpCenter, add_assoc, add_sub_cancel_left, C.outwardStump_Z]
  rfl

end Stump

namespace OutwardSimilarity

variable {a : ℝ} (hs : C.OutwardSimilarity D i.succ (C.stumpSimilarity i a) e)
include hs

theorem stump_outwardVector (hi : i ≠ 0) (ha : 0 < C.stumpScale i a)
    (hin : ∀ s, D.pos (tag i.castSucc s) = e (C.pos (tag i.castSucc s))) :
    D.outwardVector i.castSucc = e.linearIsometryEquiv ((C.outwardStump hi).Z a) := by
  have hm : levelMidpoint D i.castSucc = e (levelMidpoint C i.castSucc) := by
    rw [levelMidpoint, hin, hin]
    exact (e.toAffineEquiv.map_midpoint _ _).symm
  rw [DiskChain.outwardVector, hs.sink, hm, ← C.stumpSimilarity_sink hi ha]
  exact (e.map_vsub _ _).symm

theorem stump_mean_iff (hi : i ≠ 0) (ha : 0 < C.stumpScale i a) :
    D.outwardMean i.castSucc = (C.outwardStump hi).H a ↔
      (D.rail i upper + D.rail i lower) / 2 = C.h i.castSucc / sin a * (C.thetaOut i - a) := by
  rw [D.outwardMean_castSucc, hs.outwardMean, C.stumpSimilarity_scale ha,
    C.outwardStump_H_split hi, add_left_inj, D.mean_rail_eq]

theorem stump_turns_iff (hc : C.OutwardTurns (levelSign C) i.succ) :
    D.OutwardTurns (levelSign C) i.castSucc ↔
      D.rail i upper - D.rail i lower =
        2 * D.h i.succ * levelSign C i.succ - 2 * D.h i.castSucc * levelSign C i.castSucc := by
  rw [outwardTurns_castSucc_iff (D.diskGates i), hs.outwardTurns_iff, and_iff_left hc,
    (D.diskGates i).turn_iff_rail_difference]

end OutwardSimilarity
end DiskChain
end DelaunayStretch
