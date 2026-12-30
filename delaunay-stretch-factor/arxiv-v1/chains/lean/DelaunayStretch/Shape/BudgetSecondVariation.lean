module

public import DelaunayStretch.Shape.BudgetFractions
public import DelaunayStretch.UpperBound.SignedCircleCosts.SecondVariation

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side SignedCircleCosts
open scoped Topology

variable {n m : ℕ} {C D : DiskChain n} {l : Fin (n + 2)}
  {marks : Finset (Fin (n + 1))}

def outwardVector (C : DiskChain n) (l : Fin (n + 2)) : Pt :=
  C.pos .sink - levelMidpoint C l

@[simp] theorem outwardVector_zero (C : DiskChain n) :
    C.outwardVector 0 = !₂[C.L, 0] := by
  rw [outwardVector, levelMidpoint_zero]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨C.L_eq.symm, ?_⟩)
  change y (C.pos .sink) - y (C.pos .source) = 0
  rw [C.sink_axis, C.source_axis, sub_zero]

theorem outwardVector_castSucc (C : DiskChain n) (i : Fin (n + 1)) :
    C.outwardVector i.castSucc =
      levelMidpoint C i.succ - levelMidpoint C i.castSucc + C.outwardVector i.succ := by
  rw [outwardVector, outwardVector, sub_add_sub_cancel']

theorem levelMidpoint_symmetry (C : DiskChain n) (σ : Symmetry) (l : Fin (n + 2)) :
    levelMidpoint (C.symmetry σ) l = C.symmetryMap σ (levelMidpoint C (σ.index l)) := by
  simp only [levelMidpoint, C.symmetry_pos, Symmetry.tagPerm_tag, opposite_upper, opposite_lower]
  rw [midpoint_comm]
  exact ((C.symmetryMap σ).toAffineEquiv.map_midpoint _ _).symm

theorem outwardVector_reverse (C : DiskChain n) (l : Fin (n + 2)) :
    (C.symmetry .reverse).outwardVector l.rev = levelMidpoint C l - C.pos .source := by
  rw [outwardVector, C.symmetry_sink, C.levelMidpoint_symmetry, Symmetry.reverse_index,
    Fin.rev_rev, C.symmetryMap_reverse_apply, add_comm (C.pos .source),
    add_sub_assoc, sub_add_cancel_left, neg_sub]

theorem outwardVector_reflect (C : DiskChain n) (l : Fin (n + 2)) :
    (C.symmetry .reflect).outwardVector l = C.symmetryMap .reflect (C.outwardVector l) := by
  rw [outwardVector, C.symmetry_pos, Symmetry.reflect_sink, C.levelMidpoint_symmetry,
    Symmetry.reflect_index]
  exact ((C.symmetryMap .reflect).map_vsub _ _).symm

theorem outwardVector_sum (C : DiskChain n) (l : Fin (n + 2)) :
    (C.symmetry .reverse).outwardVector l.rev + C.outwardVector l = !₂[C.L, 0] := by
  rw [C.outwardVector_reverse, outwardVector, sub_add_sub_cancel',
    ← C.outwardVector_zero, outwardVector, levelMidpoint_zero]

structure OutwardVariation (C : DiskChain n) (l : Fin (n + 2)) where
  base : ℝ
  H : ℝ → ℝ
  Z : ℝ → Pt
  H_base : H base = C.outwardMean l
  Z_base : Z base = C.outwardVector l

namespace OutwardVariation

variable (V : C.OutwardVariation l)

def Smooth : Prop := ContDiffAt ℝ 2 V.H V.base ∧ ContDiffAt ℝ 2 V.Z V.base

def PositiveAtStationary (k : ℝ) : Prop :=
  deriv (sideExcess k V.H V.Z) V.base = 0 →
    0 < deriv (deriv (sideExcess k V.H V.Z)) V.base

structure Realizes (D : DiskChain n) (t : ℝ) (e : Pt ≃ₗᵢ[ℝ] Pt) : Prop where
  turns : D.OutwardTurns (levelSign C) l
  mean : D.outwardMean l = V.H t
  vector : D.outwardVector l = e (V.Z t)

variable (W : (C.symmetry .reflect).OutwardVariation l)

def unreflect : C.OutwardVariation l where
  base := W.base
  H := W.H
  Z := C.symmetryMap .reflect ∘ W.Z
  H_base := W.H_base.trans (C.outwardMean_reflect l)
  Z_base := by rw [Function.comp_apply, W.Z_base, C.outwardVector_reflect,
    C.symmetryMap_symmetryMap]

theorem smooth_unreflect (hw : W.Smooth) : W.unreflect.Smooth :=
  ⟨hw.1, (C.symmetryMap .reflect).linearIsometryEquiv.contDiff.contDiffAt.comp W.base hw.2⟩

@[simp] theorem sideExcess_unreflect (k : ℝ) :
    sideExcess k W.unreflect.H W.unreflect.Z = sideExcess k W.H W.Z := by
  funext t
  exact congrArg (k * W.H t - ·) (C.x_symmetryMap_reflect (W.Z t))

@[simp] theorem positiveAtStationary_unreflect_iff (k : ℝ) :
    W.unreflect.PositiveAtStationary k ↔ W.PositiveAtStationary k := by
  rw [PositiveAtStationary, W.sideExcess_unreflect]
  rfl

theorem realizes_unreflect_iff (h : C.HasPureLabels) (D : DiskChain n) (t : ℝ)
    (e : Pt ≃ₗᵢ[ℝ] Pt) :
    W.unreflect.Realizes D t e ↔ W.Realizes (D.symmetry .reflect) t
      (((C.symmetryMap .reflect).linearIsometryEquiv.trans e).trans
        (D.symmetryMap .reflect).linearIsometryEquiv) := by
  have hv : (D.symmetry .reflect).outwardVector l =
      D.symmetryMap .reflect (e (W.unreflect.Z t)) ↔ D.outwardVector l = e (W.unreflect.Z t) := by
    rw [D.outwardVector_reflect, (D.symmetryMap .reflect).injective.eq_iff]
  have ht := h.outwardTurns_reflect_iff D l
  exact ⟨fun r => ⟨ht.mpr r.turns, (D.outwardMean_reflect l).trans r.mean, hv.mpr r.vector⟩,
    fun r => ⟨ht.mp r.turns, (D.outwardMean_reflect l).symm.trans r.mean, hv.mp r.vector⟩⟩

end OutwardVariation

variable {A : (C.symmetry .reverse).OutwardVariation l.rev} {B : C.OutwardVariation l}

namespace OutwardVariation

theorem vector_sum_base (A : (C.symmetry .reverse).OutwardVariation l.rev)
    (B : C.OutwardVariation l) : A.Z A.base + B.Z B.base = !₂[C.L, 0] := by
  rw [A.Z_base, B.Z_base, C.outwardVector_sum]

theorem jointExcess_base (A : (C.symmetry .reverse).OutwardVariation l.rev)
    (B : C.OutwardVariation l) (k : ℝ) :
    jointExcess k A.H B.H A.Z B.Z (A.base, B.base) =
      k * ((C.symmetry .reverse).outwardMean l.rev + C.outwardMean l) - C.L := by
  rw [jointExcess, A.H_base, B.H_base, A.vector_sum_base B, norm_horizontal C.L_pos.le]

namespace Realizes

variable {a b : ℝ} {e : Pt ≃ₗᵢ[ℝ] Pt}
  (ha : A.Realizes (D.symmetry .reverse) a e) (hb : B.Realizes D b e)
include ha hb

theorem displacement : e (A.Z a + B.Z b) = !₂[D.L, 0] := by
  rw [map_add, ← ha.vector, ← hb.vector, D.outwardVector_sum]

theorem span : D.L = ‖A.Z a + B.Z b‖ := by
  rw [← e.norm_map, ha.displacement hb, norm_horizontal D.L_pos.le]

end Realizes
end OutwardVariation

def JointlyAdmissible (m : ℕ) (A : (C.symmetry .reverse).OutwardVariation l.rev)
    (B : C.OutwardVariation l) : Prop :=
  ∀ᶠ p in 𝓝 (A.base, B.base), ∃ (D : DiskChain n) (kept : Finset (Fin (n + 1)))
    (e : Pt ≃ₗᵢ[ℝ] Pt), D.Admissible m kept ∧
      A.Realizes (D.symmetry .reverse) p.1 e ∧ B.Realizes D p.2 e

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] (M : C.Motion T) {t : T}

theorem jointlyAdmissible (M : C.Motion (ℝ × ℝ)) (hc : C.Admissible m marks)
    (ha : ∀ᶠ q in 𝓝 0, M.Admissible q) (hp : ∀ᶠ q in 𝓝 0, M.PreservesMarks q marks)
    (hl : ∀ᶠ q in 𝓝 0, ∀ h : M.Admissible q,
      A.Realizes ((M.chain h).symmetry .reverse) (A.base + q.1) (M.axis q).linearIsometryEquiv)
    (hr : ∀ᶠ q in 𝓝 0, ∀ h : M.Admissible q,
      B.Realizes (M.chain h) (B.base + q.2) (M.axis q).linearIsometryEquiv) :
    JointlyAdmissible m A B := by
  let p₀ := (A.base, B.base)
  have ht : Tendsto (fun p => p - p₀) (𝓝 p₀) (𝓝 0) := by
    have hd : Continuous (fun p => p - p₀) := continuous_id.sub continuous_const
    simpa only [sub_self] using hd.tendsto p₀
  filter_upwards [ht.eventually ha, ht.eventually hp, ht.eventually hl, ht.eventually hr]
    with p h hmark h₁ h₂
  refine ⟨M.chain h, marks, (M.axis (p - p₀)).linearIsometryEquiv,
    (M.chain_admissible_iff h hc).mpr hmark, ?_, ?_⟩
  · simpa only [p₀, Prod.fst_sub, add_sub_cancel] using h₁ h
  · simpa only [p₀, Prod.snd_sub, add_sub_cancel] using h₂ h

end Motion

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem isLocalMax_jointExcess (hab : JointlyAdmissible m A B) :
    IsLocalMax (jointExcess (B_m m)⁻¹ A.H B.H A.Z B.Z) (A.base, B.base) := by
  filter_upwards [hab] with p hp
  obtain ⟨D, kept, e, hd, hl, hr⟩ := hp
  rw [A.jointExcess_base B, jointExcess, ← hl.mean, ← hr.mean, ← hl.span hr]
  exact h.outward_comparison l hl.turns hr.turns hd

variable (ha : A.Smooth) (hb : B.Smooth)
include ha hb

theorem independent_variations (hab : JointlyAdmissible m A B) :
    let J₁ := sideExcess (B_m m)⁻¹ A.H A.Z
    let J₂ := sideExcess (B_m m)⁻¹ B.H B.Z
    deriv J₁ A.base = 0 ∧ deriv J₂ B.base = 0 ∧
      (deriv (deriv J₁) A.base ≤ 0 ∨ deriv (deriv J₂) B.base ≤ 0) :=
  SignedCircleCosts.independent_variations ha.1 hb.1 ha.2 hb.2 (A.vector_sum_base B)
    C.L_pos (h.isLocalMax_jointExcess hab)

theorem not_jointlyAdmissible_of_positive
    (hl : A.PositiveAtStationary (B_m m)⁻¹) (hr : B.PositiveAtStationary (B_m m)⁻¹) :
    ¬ JointlyAdmissible m A B := by
  intro hab
  obtain ⟨h₁, h₂, hq⟩ := h.independent_variations ha hb hab
  exact hq.elim (hl h₁).not_ge (hr h₂).not_ge

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
