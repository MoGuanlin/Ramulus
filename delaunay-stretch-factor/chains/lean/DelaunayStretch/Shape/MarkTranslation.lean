module

public import DelaunayStretch.Shape.BudgetMaximality
public import DelaunayStretch.UpperBound.SignedCircleCosts.ParallelCenter
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side SignedCircleCosts
open scoped ContDiff InnerProductSpace Real Topology

theorem SignedCircleCosts.parallelRail_pos {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) :
    0 < parallelRail h ℓ := by
  have hq := Real.arctan_pos.mpr (div_pos hℓ (mul_pos zero_lt_two hh))
  exact mul_pos (mul_pos (mul_pos zero_lt_two hh)
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))) hq

theorem Ladder.P_sub_eq_of_pathIncrement {n : ℕ} {w v : Edge n → ℝ} {Δ : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hv : ∀ e, 0 ≤ v e)
    (hΔ : ∀ q, pathIncrement w v q = Δ) : Ladder.P v - Ladder.P w = Δ := by
  obtain ⟨p, hp⟩ := exists_active hw
  obtain ⟨q, hq⟩ := exists_active hv
  refine le_antisymm ((hp.P_sub_le hv).trans_eq (hΔ p)) ?_
  rw [← hΔ q, ← neg_sub (Ladder.P w), pathIncrement, ← neg_sub]
  exact neg_le_neg (hq.P_sub_le hw)

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}

def markShift (C : DiskChain n) (i : Fin (n + 1)) (δ : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt :=
  AffineIsometryEquiv.vaddConst ℝ (δ • C.normal i.castSucc)

theorem markShift_apply (C : DiskChain n) (i : Fin (n + 1)) (δ : ℝ) (p : Pt) :
    C.markShift i δ p = p + δ • C.normal i.castSucc := rfl

@[simp] theorem markShift_zero (C : DiskChain n) (i : Fin (n + 1)) :
    C.markShift i 0 = AffineIsometryEquiv.refl ℝ Pt := by
  ext p : 1
  simp [markShift_apply]

theorem contDiff_markShift (C : DiskChain n) (i : Fin (n + 1)) (p : Pt) :
    ContDiff ℝ ω (fun δ => C.markShift i δ p) :=
  contDiff_const.add (contDiff_id.smul_const _)

theorem parallel_chords_on (C : DiskChain n) (j : Fin n) (ℓ : ℝ) (O : Disk) (s : Side)
    (hc : O.center = C.gateMidpoint j + (ℓ / 2) • C.normal j.castSucc.succ)
    (hr : O.radius = √(C.h j.castSucc.succ ^ 2 + (ℓ / 2) ^ 2)) :
    C.pos (.gate j s) ∈ O.circle ∧
    C.pos (.gate j s) + ℓ • C.normal j.castSucc.succ ∈ O.circle := by
  have hd : dist (C.pos (.gate j s)) (C.gateMidpoint j) = C.h j.castSucc.succ := by
    cases s <;> simp only [gateMidpoint, dist_left_midpoint, dist_right_midpoint,
      Real.norm_two, h, g, tag_gate, div_eq_inv_mul]
  have ho : ⟪C.normal j.castSucc.succ, C.pos (.gate j s) - C.gateMidpoint j⟫_ℝ = 0 := by
    rw [← C.gateOffset_sub, C.gateOffset_eq_zero_of_mem_gate j (C.gateMidpoint_mem j),
      sub_zero, ← tag_gate, C.gateOffset_eq_zero_of_mem_gate j (C.tag_mem_G _ s)]
  have hsq (u : ℝ) : dist (C.pos (.gate j s) + u • C.normal j.castSucc.succ) O.center ^ 2 =
      C.h j.castSucc.succ ^ 2 + (u - ℓ / 2) ^ 2 := by
    rw [hc, dist_eq_norm, add_sub_add_comm, ← sub_smul, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm, ho, mul_zero, mul_zero, add_zero, ← dist_eq_norm, hd,
      norm_smul, C.norm_normal, mul_one, Real.norm_eq_abs, sq_abs]
  constructor <;> rw [Disk.mem_circle] <;> apply (sq_eq_sq₀ dist_nonneg O.radius_pos.le).mp <;>
    rw [hr, Real.sq_sqrt (by positivity)]
  · simpa only [zero_smul, add_zero, zero_sub, neg_sq] using hsq 0
  · rw [hsq]
    ring

namespace Eligible

variable (he : C.Eligible i)
include he

theorem h_pos : 0 < C.h i.castSucc := by
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero he.1
  rw [Fin.castSucc_succ]
  exact half_pos (C.g_pos j)

theorem norm_normal : ‖C.normal i.castSucc‖ = 1 := by
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero he.1
  rw [Fin.castSucc_succ, C.norm_normal]

theorem midpointDistance_pos : 0 < midpointDistance C i :=
  midpointDistance_pos_of_width_eq he.2.2.1

theorem eventually_separated : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < midpointDistance C i + δ :=
  continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id)
    (by simpa using he.midpointDistance_pos)

theorem midpoint_displacement :
    levelMidpoint C i.succ - levelMidpoint C i.castSucc =
      midpointDistance C i • C.normal i.castSucc := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates C i
  rw [g.entrance.normal_eq_of_width_pos he.h_pos, g.eligible_displacement he]

theorem tip_displacement (s : Side) :
    C.pos (tag i.succ s) - C.pos (tag i.castSucc s) =
      midpointDistance C i • C.normal i.castSucc := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates C i
  rw [g.entrance.normal_eq_of_width_pos he.h_pos, g.eligible_tip_displacement he]

theorem rail_eq (s : Side) :
    C.rail i s = parallelRail (C.h i.castSucc) (midpointDistance C i) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates C i
  exact g.eligible_rail he s

theorem isStump : C.IsStump i := by
  intro s
  rw [he.rail_eq]
  exact parallelRail_pos he.h_pos he.midpointDistance_pos

theorem markShift_exit (δ : ℝ) (s : Side) :
    C.markShift i δ (C.pos (tag i.succ s)) =
      C.pos (tag i.castSucc s) + (midpointDistance C i + δ) • C.normal i.castSucc := by
  rw [C.markShift_apply, ← sub_eq_iff_eq_add', add_sub_right_comm, he.tip_displacement, add_smul]

theorem dist_markShift_exit (δ : ℝ) (s : Side) :
    dist (C.pos (tag i.castSucc s)) (C.markShift i δ (C.pos (tag i.succ s))) =
      |midpointDistance C i + δ| := by
  rw [dist_comm, dist_eq_norm, he.markShift_exit, add_sub_cancel_left, norm_smul,
    he.norm_normal, mul_one, Real.norm_eq_abs]

theorem dist_tips (s : Side) :
    dist (C.pos (tag i.castSucc s)) (C.pos (tag i.succ s)) = midpointDistance C i := by
  simpa only [markShift_zero, AffineIsometryEquiv.coe_refl, id_eq, add_zero,
    abs_of_pos he.midpointDistance_pos] using he.dist_markShift_exit 0 s

def redraw (he : C.Eligible i) (δ : ℝ) : Disk where
  center := levelMidpoint C i.castSucc +
    ((midpointDistance C i + δ) / 2) • C.normal i.castSucc
  radius := √(C.h i.castSucc ^ 2 + ((midpointDistance C i + δ) / 2) ^ 2)
  radius_pos := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos he.h_pos) (sq_nonneg _))

theorem redraw_center (δ : ℝ) :
    (he.redraw δ).center = midpoint ℝ (levelMidpoint C i.castSucc)
      (C.markShift i δ (levelMidpoint C i.succ)) := by
  symm
  rw [redraw, ← sub_eq_iff_eq_add', midpoint_sub_left, C.markShift_apply, add_sub_right_comm,
    he.midpoint_displacement, ← add_smul, smul_smul, invOf_eq_inv, div_eq_inv_mul]

theorem redraw_radius (δ : ℝ) :
    (he.redraw δ).radius = C.h i.castSucc *
      √(1 + ((midpointDistance C i + δ) / (2 * C.h i.castSucc)) ^ 2) := by
  have hh := he.h_pos
  apply (sq_eq_sq₀ (he.redraw δ).radius_pos.le (mul_nonneg hh.le (Real.sqrt_nonneg _))).mp
  rw [redraw, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

@[simp] theorem redraw_zero : he.redraw 0 = C.disk i := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates C i
  apply (Disk.mk.injEq (he.redraw 0).center (he.redraw 0).radius (he.redraw 0).radius_pos
    (C.disk i).center (C.disk i).radius (C.disk i).radius_pos).mpr
  constructor
  · rw [he.redraw_center, markShift_zero, g.eligible_center he]
    rfl
  · rw [he.redraw_radius, add_zero, g.eligible_radius he]

theorem contDiff_redraw_center : ContDiff ℝ ω (fun δ => (he.redraw δ).center) :=
  contDiff_const.add (((contDiff_const.add contDiff_id).div_const _).smul_const _)

theorem redraw_on (δ : ℝ) (s : Side) :
    C.pos (tag i.castSucc s) ∈ (he.redraw δ).circle ∧
    C.markShift i δ (C.pos (tag i.succ s)) ∈ (he.redraw δ).circle := by
  rw [he.markShift_exit]
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero he.1
  rw [Fin.castSucc_succ, tag_gate]
  apply C.parallel_chords_on j (midpointDistance C j.succ + δ) _ s
  · simp only [redraw, Fin.castSucc_succ, levelMidpoint, tag_gate, gateMidpoint]
  · simp only [redraw, Fin.castSucc_succ]

end Eligible

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T]

def TranslatesMark (M : C.Motion T) (t : T) (i : Fin (n + 1)) (he : C.Eligible i)
    (δ : ℝ) : Prop :=
  ∃ e : Pt ≃ᵃⁱ[ℝ] Pt, M.disk t i = (he.redraw δ).map e ∧
    M.MovesGate t i.castSucc e ∧ M.MovesGate t i.succ ((C.markShift i δ).trans e)

namespace TranslatesMark

variable {M : C.Motion T} {t : T} {he : C.Eligible i} {δ : ℝ}
  (ht : M.TranslatesMark t i he δ)
include ht

theorem incident (s : Side) :
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
    M.pos t (tag i.succ s) ∈ (M.disk t i).circle := by
  obtain ⟨e, hd, h₁, h₂⟩ := ht
  rw [hd, h₁ s, h₂ s, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    Disk.mem_circle_map, Disk.mem_circle_map]
  exact he.redraw_on δ s

theorem formalChord_eq :
    formalChord (M.pos t) i.castSucc = formalChord (M.pos t) i.succ := by
  obtain ⟨e, _, h₁, h₂⟩ := ht
  rw [h₁.formalChord_eq, h₂.formalChord_eq, ((C.eligible_iff_formalChord i).mp he).2.2]
  rfl

theorem dist_tips (s : Side) :
    dist (M.pos t (tag i.castSucc s)) (M.pos t (tag i.succ s)) =
      |midpointDistance C i + δ| := by
  obtain ⟨e, _, h₁, h₂⟩ := ht
  rw [h₁ s, h₂ s, AffineIsometryEquiv.coe_trans, Function.comp_apply, e.dist_map]
  exact he.dist_markShift_exit δ s

variable (ha : M.Admissible t)
include ha

theorem eligible : (M.chain ha).Eligible i :=
  (M.chain_eligible_iff ha i).mpr ⟨he.1, he.2.1, ht.formalChord_eq⟩

theorem h_eq : (M.chain ha).h i.castSucc = C.h i.castSucc := by
  obtain ⟨e, _, h₁, _⟩ := ht
  rw [DiskChain.h, h₁.g_eq ha]
  rfl

theorem midpointDistance_eq_abs :
    midpointDistance (M.chain ha) i = |midpointDistance C i + δ| := by
  rw [← (ht.eligible ha).dist_tips upper, M.chain_pos, M.dist_alignedPos, ht.dist_tips]

variable (hδ : 0 < midpointDistance C i + δ)
include hδ

theorem midpointDistance_eq :
    midpointDistance (M.chain ha) i = midpointDistance C i + δ :=
  (ht.midpointDistance_eq_abs ha).trans (abs_of_pos hδ)

theorem rail_eq (s : Side) :
    (M.chain ha).rail i s = parallelRail (C.h i.castSucc) (midpointDistance C i + δ) := by
  rw [(ht.eligible ha).rail_eq, ht.h_eq ha, ht.midpointDistance_eq ha hδ]

theorem weight_rail (s : Side) :
    M.weight t (.rail i s) = parallelRail (C.h i.castSucc) (midpointDistance C i + δ) := by
  rw [← M.chain_weight ha]
  exact ht.rail_eq ha hδ s

theorem weight_rail_sub (s : Side) :
    M.weight t (.rail i s) - C.weight (.rail i s) =
      parallelRail (C.h i.castSucc) (midpointDistance C i + δ) -
      parallelRail (C.h i.castSucc) (midpointDistance C i) := by
  rw [ht.weight_rail ha hδ, DiskChain.weight, he.rail_eq]

end TranslatesMark
end Motion

namespace Eligible

def translation (he : C.Eligible i) : C.Motion ℝ where
  pos δ a := if a.level ≤ i.castSucc then C.pos a else C.markShift i δ (C.pos a)
  disk δ j := if j = i then he.redraw δ else
    if j < i then C.disk j else (C.disk j).map (C.markShift i δ)
  pos_zero a := by simp
  disk_zero j := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Disk.map]
  continuousAt_pos a := by
    by_cases ha : a.level ≤ i.castSucc
    · simp only [ite_eq_left ha]
      exact continuousAt_const
    · simp only [ite_eq_right ha]
      exact (C.contDiff_markShift i _).continuous.continuousAt
  continuousAt_center j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp only [ite_eq_right hj.ne, ite_eq_left hj]
      exact continuousAt_const
    · simp only [ite_true]
      exact he.contDiff_redraw_center.continuous.continuousAt
    · simp only [ite_eq_right hj.ne', ite_eq_right hj.not_gt]
      exact (C.contDiff_markShift i _).continuous.continuousAt

variable (he : C.Eligible i) (δ : ℝ)

theorem translation_fixed_gate {k : Fin (n + 2)} (hk : k ≤ i.castSucc) :
    he.translation.MovesGate δ k (AffineIsometryEquiv.refl ℝ Pt) :=
  fun s => ite_eq_left (by rwa [level_tag])

theorem translation_shifted_gate {k : Fin (n + 2)} (hk : i.castSucc < k) :
    he.translation.MovesGate δ k (C.markShift i δ) :=
  fun s => ite_eq_right (by rwa [level_tag, not_le])

theorem translation_translatesMark : he.translation.TranslatesMark δ i he δ :=
  ⟨AffineIsometryEquiv.refl ℝ Pt, ite_eq_left rfl, he.translation_fixed_gate δ le_rfl,
    he.translation_shifted_gate δ i.castSucc_lt_succ⟩

theorem translation_rigidExcept : he.translation.RigidExcept δ i := by
  intro j hj
  rcases hj.lt_or_gt with h | h
  · refine ⟨AffineIsometryEquiv.refl ℝ Pt, LinearEquiv.det_refl, ?_,
      he.translation_fixed_gate δ (Fin.castSucc_le_castSucc_iff.mpr h.le),
      he.translation_fixed_gate δ (Fin.succ_le_castSucc_iff.mpr h)⟩
    simp only [translation, ite_eq_right hj, ite_eq_left h]
    rfl
  · refine ⟨C.markShift i δ, LinearEquiv.det_refl, ?_,
      he.translation_shifted_gate δ (Fin.castSucc_lt_castSucc_iff.mpr h),
      he.translation_shifted_gate δ (Fin.castSucc_lt_succ_iff.mpr h.le)⟩
    simp only [translation, ite_eq_right hj, ite_eq_right h.not_gt]

theorem translation_preservesMarks {m : ℕ} {marks : Finset (Fin (n + 1))}
    (hb : C.Admissible m marks) : he.translation.PreservesMarks δ marks := by
  intro j hj
  by_cases h : j = i
  · subst j
    exact (he.translation_translatesMark δ).formalChord_eq
  obtain ⟨e, hr⟩ := he.translation_rigidExcept δ j h
  rw [hr.entrance.formalChord_eq, hr.exit.formalChord_eq,
    ((C.eligible_iff_formalChord j).mp (hb.eligible j hj)).2.2]

end Eligible
end DiskChain
end DelaunayStretch
