module

public import DelaunayStretch.Shape.GateInsertionOrder
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set Side SignedCircleCosts
open scoped Real Topology

theorem Disk.arcPos_lt_iff_x_lt_of_radial_re_pos (O : Disk) (s : Side) {p q : Pt}
    (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (hpr : 0 < (O.radial s p).re) (hqr : 0 < (O.radial s q).re) :
    O.arcPos s p < O.arcPos s q ↔ x p < x q := by
  have mem {z : Pt} (hz : 0 < (O.radial s z).re) :
      O.arcPos s z ∈ Icc (-(π / 2)) (π / 2) :=
    abs_le.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)).le
  have hx {z : Pt} (hz : z ∈ O.circle) :
      x z = x O.center + O.radius * Real.sin (O.arcPos s z) :=
    (congrArg x (O.arcPoint_arcPos s hz)).symm.trans (O.x_arcPoint s _)
  rw [hx hp, hx hq, add_lt_add_iff_left, mul_lt_mul_iff_right₀ O.radius_pos,
    Real.strictMonoOn_sin.lt_iff_lt (mem hpr) (mem hqr)]

namespace DiskChain

variable {n m : ℕ}

namespace GateInsertion

variable (C : DiskChain n) (j : Fin n) (ℓ : ℝ)

def entranceArcPos (i : Fin (n + 2)) (s : Side) : ℝ :=
  (alignedDisk C j ℓ i).arcPos s (alignedPos C j ℓ (tag i.castSucc s))

def exitArcPos (i : Fin (n + 2)) (s : Side) : ℝ :=
  (alignedDisk C j ℓ i).arcPos s (alignedPos C j ℓ (tag i.succ s))

theorem continuousAt_old_arcPos (i : Fin (n + 1)) (k : Fin (n + 3)) (s : Side)
    (hon : alignedPos C j 0 (tag k s) ∈ (alignedDisk C j 0 (j.castSucc.succ.succAbove i)).circle) :
    ContinuousAt (fun t => (alignedDisk C j t (j.castSucc.succ.succAbove i)).arcPos s
      (alignedPos C j t (tag k s))) 0 := by
  refine Disk.continuousAt_arcPos s (continuousAt_alignedCenter C j _)
    (continuousAt_alignedPos C j _) ?_ hon ?_
  · simpa only [alignedDisk_zero, disk_zero_old] using C.abs_y_center_lt_radius i
  · rw [alignedPos_zero, collapseGate_tag]
    exact C.tag_height_nonneg _ s

theorem eventually_old_order :
    ∀ᶠ ℓ in 𝓝 0, ∀ i s,
      entranceArcPos C j ℓ (j.castSucc.succ.succAbove i) s ≤
        exitArcPos C j ℓ (j.castSucc.succ.succAbove i) s ∧
      (entranceArcPos C j ℓ (j.castSucc.succ.succAbove i) s <
        exitArcPos C j ℓ (j.castSucc.succ.succAbove i) s ↔ 0 < C.rail i s) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
  rcases (C.rail_nonneg i s).eq_or_lt with hz | hp
  · refine Eventually.of_forall fun ℓ => ?_
    rw [entranceArcPos, exitArcPos, (aligned_old_tie_iff C j ℓ i s).mpr hz.symm, ← hz]
    simp
  · obtain ⟨he, hx⟩ := aligned_incident C j 0 (j.castSucc.succ.succAbove i) s
    have hlt := (continuousAt_old_arcPos C j i _ s he).eventually_lt
      (continuousAt_old_arcPos C j i _ s hx) (by
        simpa only [alignedDisk_zero, disk_zero_old, alignedPos_zero, collapseGate_tag,
          collapseLevel_entrance, collapseLevel_exit] using (C.rail_pos_iff i s).mp hp)
    exact hlt.mono fun _ ht => ⟨ht.le, iff_of_true ht hp⟩

theorem new_radial_re_zero (s : Side) :
    ((insertedDisk C j 0).radial s (C.pos (.gate j s))).re =
      C.h j.castSucc.succ * x (C.normal j.castSucc.succ) := by
  cases s
  · change y (C.pos (.gate j upper)) - y (insertedDisk C j 0).center = _
    rw [insertedDisk_center_zero, (C.gate_endpoints j).1]
    exact add_sub_cancel_left _ _
  · change y (insertedDisk C j 0).center - y (C.pos (.gate j lower)) = _
    rw [insertedDisk_center_zero, (C.gate_endpoints j).2]
    exact sub_sub_cancel _ _

theorem eventually_new_radial_re_pos (k : Fin (n + 3)) (hk : collapseLevel j k = j.castSucc.succ)
    (s : Side) :
    ∀ᶠ ℓ in 𝓝 0, 0 < ((alignedDisk C j ℓ j.castSucc.succ).radial s
      (alignedPos C j ℓ (tag k s))).re := by
  have hc := Disk.continuousAt_radial s (continuousAt_alignedCenter C j j.castSucc.succ)
    (continuousAt_alignedPos C j (tag k s))
  apply continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hc)
  simp only [Function.comp_apply, alignedDisk_zero, disk_new, alignedPos_zero,
    collapseGate_tag, hk, tag_gate, new_radial_re_zero]
  exact mul_pos (half_pos (C.g_pos j)) (C.normal_x_pos j)

theorem tip_advance (s : Side) :
    x (alignedPos C j ℓ (tag j.castSucc.succ.succ s)) -
      x (alignedPos C j ℓ (tag j.castSucc.succ.castSucc s)) =
      ℓ * x (alignedNormal C j ℓ) :=
  congrArg x (aligned_tip_displacement C j ℓ s)

theorem eventually_new_order_iff :
    ∀ᶠ ℓ in 𝓝 0, ∀ s, entranceArcPos C j ℓ j.castSucc.succ s <
      exitArcPos C j ℓ j.castSucc.succ s ↔ 0 < ℓ := by
  refine eventually_all.mpr fun s => ?_
  filter_upwards [eventually_new_radial_re_pos C j _ (collapseLevel_left j) s,
    eventually_new_radial_re_pos C j _ (collapseLevel_right j) s,
    eventually_alignedNormal_x_pos C j] with ℓ hl hr hx
  obtain ⟨hp, hq⟩ := aligned_incident C j ℓ j.castSucc.succ s
  rw [entranceArcPos, exitArcPos, Disk.arcPos_lt_iff_x_lt_of_radial_re_pos _ s hp hq hl hr,
    ← sub_pos, tip_advance, mul_pos_iff_of_pos_right hx]

theorem eventually_new_order :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ s, entranceArcPos C j ℓ j.castSucc.succ s <
      exitArcPos C j ℓ j.castSucc.succ s := by
  filter_upwards [(eventually_new_order_iff C j).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with ℓ he hℓ s using (he s).mpr hℓ

theorem eventually_rail_order :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ i s, entranceArcPos C j ℓ i s ≤ exitArcPos C j ℓ i s := by
  filter_upwards [(eventually_old_order C j).filter_mono nhdsWithin_le_nhds,
    eventually_new_order C j] with ℓ hold hnew i s
  induction i using j.castSucc.succ.succAboveCases
  · exact (hnew s).le
  · exact (hold _ s).1

structure Valid : Prop extends Crossings C j ℓ where
  positive : 0 < ℓ
  ordered : ∀ i s, entranceArcPos C j ℓ i s ≤ exitArcPos C j ℓ i s

theorem eventually_valid_of_two_acute {a b φ ψ : ℝ}
    (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
    (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ)
    (hl : π - b < π / 2) (hr : a < π / 2) :
    ∀ᶠ ℓ in 𝓝[>] 0, Valid C j ℓ := by
  filter_upwards [eventually_crossings_of_two_acute C j gl gr hl hr,
    eventually_mem_nhdsWithin, eventually_rail_order C j] with ℓ hc hℓ ho using ⟨hc, hℓ, ho⟩

namespace Valid

variable {C j ℓ} (h : Valid C j ℓ)

def chain : DiskChain (n + 1) where
  disk := alignedDisk C j ℓ
  pos := alignedPos C j ℓ
  contact := alignedContact C j ℓ
  start := aligned_start C j ℓ
  finish := aligned_finish C j ℓ
  axis := h.straddle.axis
  source_on := aligned_source_on C j ℓ
  sink_on := aligned_sink_on C j ℓ
  crossing := h.toCrossings.crossing
  straddle := h.straddle
  contact_mem := h.straddle.contact_mem
  centers := h.centers
  contacts := h.contacts
  ordered := h.ordered

@[simp] theorem chain_disk : h.chain.disk = alignedDisk C j ℓ := rfl
@[simp] theorem chain_pos : h.chain.pos = alignedPos C j ℓ := rfl
@[simp] theorem chain_contact : h.chain.contact = alignedContact C j ℓ := rfl

@[simp] theorem chain_L : h.chain.L = insertionLength C.L (C.normalAngle j) ℓ :=
  aligned_span C j ℓ

theorem insertedChords : C.InsertedChords h.chain j (axis C j ℓ).linearIsometryEquiv :=
  aligned_chord C j ℓ

theorem ladder : C.GateInsertionLadder h.chain j (parallelRail (C.h j.castSucc.succ) ℓ) :=
  (realization C j ℓ h.positive.le h.chain_disk h.chain_pos).2.2

theorem chain_P (hp : C.HasPureLabels) :
    h.chain.P = C.P + parallelRail (C.h j.castSucc.succ) ℓ :=
  h.ladder.P_eq hp

theorem chain_admissible {marks : Finset (Fin (n + 1))} (ha : C.Admissible m marks)
    (hspare : marks.card ≤ 1) : h.chain.Admissible m (insertMarks j marks) :=
  h.insertedChords.admissible ha hspare

end Valid
end GateInsertion

namespace IsBudgetMaximizer

variable {C : DiskChain n} {marks : Finset (Fin (n + 1))} (h : C.IsBudgetMaximizer m marks)
  {j : Fin n} {a b φ ψ : ℝ}
  (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
  (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ)
  (hl : π - b < π / 2) (hr : a < π / 2)
include h gl gr hl hr

theorem eventually_insertion_chain :
    ∀ᶠ ℓ in 𝓝[>] 0, ∃ hv : GateInsertion.Valid C j ℓ,
      let D := hv.chain
      D.Admissible m (insertMarks j marks) ∧ D.HasPureLabels ∧
        C.GateInsertionLadder D j (parallelRail (C.h j.castSucc.succ) ℓ) ∧
        D.P = C.P + parallelRail (C.h j.castSucc.succ) ℓ ∧
        D.L = insertionLength C.L (C.normalAngle j) ℓ := by
  filter_upwards [GateInsertion.eventually_valid_of_two_acute C j gl gr hl hr] with ℓ hv
  exact ⟨hv, hv.chain_admissible h.admissible h.card_marks_le_one,
    hv.ladder.pure_labels h.pure_labels, hv.ladder, hv.chain_P h.pure_labels, hv.chain_L⟩

theorem eventually_insertion_comparison :
    ∀ᶠ ℓ in 𝓝[>] 0, C.P + parallelRail (C.h j.castSucc.succ) ℓ ≤
      B_m m * insertionLength C.L (C.normalAngle j) ℓ := by
  filter_upwards [h.eventually_insertion_chain gl gr hl hr] with ℓ hc
  obtain ⟨hv, ha, _, _, hp, hL⟩ := hc
  rw [← hp, ← hL]
  exact ha.P_le_B_m_mul_L

end IsBudgetMaximizer
end DiskChain
end DelaunayStretch
