module

public import DelaunayStretch.Shape.GateInsertionGeometry
import Mathlib.Order.Fin.InsertNth
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain.GateInsertion
open Filter Ladder Set Side SignedCircleCosts
open scoped Real Topology

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (ℓ : ℝ)

theorem aligned_start : alignedContact C j ℓ 0 = alignedPos C j ℓ .source :=
  axialContact_self _

theorem aligned_finish :
    alignedContact C j ℓ (Fin.last (n + 2)) = alignedPos C j ℓ .sink := by
  rw [alignedContact, formalContact, tag_last, tag_last, axialContact_self]

theorem aligned_source_on : alignedPos C j ℓ .source ∈ (alignedDisk C j ℓ 0).circle :=
  (aligned_incident C j ℓ 0 upper).1

theorem aligned_sink_on :
    alignedPos C j ℓ .sink ∈ (alignedDisk C j ℓ (Fin.last (n + 1))).circle := by
  simpa only [Fin.succ_last, tag_last] using
    (aligned_incident C j ℓ (Fin.last (n + 1)) upper).2

theorem alignedContact_gate (k : Fin (n + 1)) :
    alignedContact C j ℓ k.castSucc.succ =
      axialContact (alignedPos C j ℓ (.gate k upper)) (alignedPos C j ℓ (.gate k lower)) := by
  rw [alignedContact, formalContact, tag_gate, tag_gate]

def Straddling : Prop :=
  ∀ k, 0 < y (alignedPos C j ℓ (.gate k upper)) ∧ y (alignedPos C j ℓ (.gate k lower)) < 0

theorem eventually_straddle : ∀ᶠ ℓ in 𝓝 0, Straddling C j ℓ := by
  unfold Straddling
  refine eventually_all.mpr fun k => ?_
  have hu := (continuousAt_pt_iff.mp (continuousAt_alignedPos C j (.gate k upper))).2
  have hl := (continuousAt_pt_iff.mp (continuousAt_alignedPos C j (.gate k lower))).2
  obtain ⟨ha, hb⟩ := C.straddle (j.predAbove k)
  exact (continuousAt_const.eventually_lt hu (by simpa using ha)).and
    (hl.eventually_lt continuousAt_const (by simpa using hb))

namespace Straddling

variable {C j ℓ} (hs : Straddling C j ℓ)
include hs

theorem gate_ne (k : Fin (n + 1)) :
    alignedPos C j ℓ (.gate k upper) ≠ alignedPos C j ℓ (.gate k lower) :=
  fun he => ((hs k).2.trans (hs k).1).ne (congrArg y he.symm)

theorem contact_mem (k : Fin (n + 1)) :
    alignedContact C j ℓ k.castSucc.succ ∈ openSegment ℝ
      (alignedPos C j ℓ (.gate k upper)) (alignedPos C j ℓ (.gate k lower)) := by
  rw [alignedContact_gate]
  exact axialContact_mem_openSegment (hs k).1 (hs k).2

theorem axis_inter_gate (k : Fin (n + 3)) :
    {p | y p = 0} ∩ segment ℝ (alignedPos C j ℓ (tag k upper))
      (alignedPos C j ℓ (tag k lower)) = {alignedContact C j ℓ k} := by
  cases k using Fin.cases with
  | zero =>
    rw [aligned_start, tag_zero, tag_zero, segment_same, aligned_source]
    exact inter_singleton_of_mem C.source_axis
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, aligned_finish, tag_last, tag_last, segment_same]
      exact inter_singleton_of_mem (aligned_sink_axis C j ℓ)
    | cast k =>
      rw [alignedContact_gate, tag_gate, tag_gate]
      exact axis_inter_segment_of_straddle (hs k).1 (hs k).2

theorem axis (k : Fin (n + 3)) : y (alignedContact C j ℓ k) = 0 := by
  have hp := mem_singleton (alignedContact C j ℓ k)
  rw [← hs.axis_inter_gate k] at hp
  exact hp.1

end Straddling

theorem center_abscissae_zero :
    (fun i => x (alignedDisk C j 0 i).center) =
      j.castSucc.succ.insertNth (α := fun _ => ℝ) (x (C.gateMidpoint j))
        (fun i => x (C.disk i).center) := by
  funext i
  induction i using j.castSucc.succ.succAboveCases
  · rw [alignedDisk_zero, disk_new, insertedDisk_center_zero, Fin.insertNth_apply_same]
  · rw [alignedDisk_zero, disk_zero_old, Fin.insertNth_apply_succAbove]

theorem centers_zero_iff :
    (StrictMono fun i => x (alignedDisk C j 0 i).center) ↔
      x (C.gateMidpoint j) ∈ Ioo (x (C.disk j.castSucc).center) (x (C.disk j.succ).center) := by
  rw [center_abscissae_zero]
  constructor
  · intro hc
    have hl := hc ((Fin.succAbove_lt_iff_castSucc_lt j.castSucc.succ j.castSucc).mpr
      Fin.castSucc_lt_succ)
    have hr := hc ((Fin.lt_succAbove_iff_le_castSucc j.castSucc.succ j.succ).mpr
      (Fin.castSucc_succ j).ge)
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mem_Ioo] using
      And.intro hl hr
  · exact fun hm => Fin.strictMono_insertNth C.centers j _ hm.1 hm.2

theorem two_acute_iff_centers_zero {a b φ ψ : ℝ}
    (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
    (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ) :
    π - b < π / 2 ∧ a < π / 2 ↔ StrictMono fun i => x (alignedDisk C j 0 i).center := by
  rw [gl.two_acute_iff gr, centers_zero_iff, levelMidpoint, tag_gate, tag_gate, gateMidpoint]

theorem eventually_centers (hc : StrictMono fun i => x (alignedDisk C j 0 i).center) :
    ∀ᶠ ℓ in 𝓝 0, StrictMono fun i => x (alignedDisk C j ℓ i).center :=
  eventually_strictMono_x (fun t i => (alignedDisk C j t i).center)
    (continuousAt_alignedCenter C j) hc

theorem eventually_alignedNormal_x_pos : ∀ᶠ ℓ in 𝓝 0, 0 < x (alignedNormal C j ℓ) :=
  continuousAt_const.eventually_lt (continuousAt_pt_iff.mp (continuousAt_alignedNormal C j)).1
    (by simpa using C.normal_x_pos j)

theorem eventually_old_contacts :
    ∀ᶠ ℓ in 𝓝 0, ∀ i : Fin (n + 1),
      x (alignedContact C j ℓ (j.castSucc.succ.succAbove i).castSucc) <
        x (alignedContact C j ℓ (j.castSucc.succ.succAbove i).succ) := by
  refine eventually_all.mpr fun i => ?_
  have hx (k) := (continuousAt_pt_iff.mp (continuousAt_alignedContact C j k)).1
  apply (hx _).eventually_lt (hx _)
  rw [alignedContact_zero, alignedContact_zero, collapseLevel_entrance, collapseLevel_exit]
  exact C.contacts Fin.castSucc_lt_succ

theorem eventually_contacts_iff :
    ∀ᶠ ℓ in 𝓝 0, (StrictMono fun k => x (alignedContact C j ℓ k)) ↔ 0 < ℓ := by
  filter_upwards [eventually_straddle C j, eventually_alignedNormal_x_pos C j,
    eventually_old_contacts C j] with ℓ hs hx hold
  have hnew : x (alignedContact C j ℓ j.castSucc.succ.castSucc) <
      x (alignedContact C j ℓ j.castSucc.succ.succ) ↔ 0 < ℓ := by
    rw [← sub_pos, contact_advance C j ℓ hs.axis hx.ne', div_pos_iff_of_pos_right hx]
  refine ⟨fun hc => hnew.mp (hc Fin.castSucc_lt_succ), fun hℓ => ?_⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  induction i using j.castSucc.succ.succAboveCases
  · exact hnew.mpr hℓ
  · exact hold _

theorem eventually_contacts :
    ∀ᶠ ℓ in 𝓝[>] 0, StrictMono fun k => x (alignedContact C j ℓ k) := by
  filter_upwards [(eventually_contacts_iff C j).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with ℓ hc hℓ using hc.mpr hℓ

structure Crossings : Prop where
  straddle : Straddling C j ℓ
  centers : StrictMono fun i => x (alignedDisk C j ℓ i).center
  contacts : StrictMono fun k => x (alignedContact C j ℓ k)

namespace Crossings

variable {C j ℓ} (h : Crossings C j ℓ)
include h

theorem crossing (k : Fin (n + 1)) :
    (alignedDisk C j ℓ k.castSucc).circle ∩ (alignedDisk C j ℓ k.succ).circle =
      {alignedPos C j ℓ (.gate k upper), alignedPos C j ℓ (.gate k lower)} := by
  have hne : alignedDisk C j ℓ k.castSucc ≠ alignedDisk C j ℓ k.succ :=
    fun he => (h.centers k.castSucc_lt_succ).ne (congrArg (fun O : Disk => x O.center) he)
  exact Disk.circle_inter_circle_of_two hne (h.straddle.gate_ne k)
    (gate_on C j ℓ k upper) (gate_on C j ℓ k lower)

end Crossings

theorem eventually_crossings (hc : StrictMono fun i => x (alignedDisk C j 0 i).center) :
    ∀ᶠ ℓ in 𝓝[>] 0, Crossings C j ℓ := by
  filter_upwards [(eventually_straddle C j).filter_mono nhdsWithin_le_nhds,
    (eventually_centers C j hc).filter_mono nhdsWithin_le_nhds, eventually_contacts C j]
    with ℓ hs hd ht using ⟨hs, hd, ht⟩

theorem eventually_crossings_of_two_acute {a b φ ψ : ℝ}
    (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
    (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ)
    (hl : π - b < π / 2) (hr : a < π / 2) :
    ∀ᶠ ℓ in 𝓝[>] 0, Crossings C j ℓ :=
  eventually_crossings C j ((two_acute_iff_centers_zero C j gl gr).mp ⟨hl, hr⟩)

end DelaunayStretch.DiskChain.GateInsertion
