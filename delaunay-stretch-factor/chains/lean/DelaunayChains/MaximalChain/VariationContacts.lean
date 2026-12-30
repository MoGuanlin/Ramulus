module

public import DelaunayChains.MaximalChain.VariationAlignment
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Affine

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineMap Filter Topology Ladder Side Set

variable {n : ℕ} {ι : Type*} {l : Filter ι}

def axisContact (a b : Pt) : Pt := lineMap a b (y a / (y a - y b))

section Chord

variable {a b : Pt}

theorem lineMap_axis_iff (h : y b < y a) (t : ℝ) :
    y (lineMap a b t) = 0 ↔ t = y a / (y a - y b) := by
  rw [lineMap_apply_module']
  change t * (y b - y a) + y a = 0 ↔ _
  rw [eq_div_iff (sub_pos.mpr h).ne', ← neg_sub (y a) (y b), mul_neg, neg_add_eq_sub,
    sub_eq_zero, eq_comm]

theorem axisContact_axis (h : y b < y a) : y (axisContact a b) = 0 :=
  (lineMap_axis_iff h _).mpr rfl

theorem axisContact_mem (ha : 0 < y a) (hb : y b < 0) :
    axisContact a b ∈ openSegment ℝ a b := by
  have hd := sub_pos.mpr (hb.trans ha)
  exact lineMap_mem_openSegment ℝ a b ⟨div_pos ha hd,
    (div_lt_one hd).mpr (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hb))⟩

theorem axisContact_unique (h : y b < y a) {c : Pt} (hc : c ∈ segment ℝ a b) (hy : y c = 0) :
    axisContact a b = c := by
  rw [segment_eq_image_lineMap] at hc
  obtain ⟨t, -, rfl⟩ := hc
  rw [axisContact, ← (lineMap_axis_iff h t).mp hy]

theorem tendsto_axisContact {p q : ι → Pt} (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b))
    (h : y b < y a) :
    Tendsto (fun t => axisContact (p t) (q t)) l (𝓝 (axisContact a b)) := by
  have ha := (continuous_y.tendsto _).comp hp
  have hb := (continuous_y.tendsto _).comp hq
  exact hp.lineMap hq (ha.div (ha.sub hb) (sub_pos.mpr h).ne')

end Chord

theorem axisContact_eq_contact (C : DiskChain n) (j : Fin n) :
    axisContact (C.pos (.gate j upper)) (C.pos (.gate j lower)) = C.contact j.castSucc.succ :=
  axisContact_unique ((C.straddle j).2.trans (C.straddle j).1)
    (openSegment_subset_segment ℝ _ _ (C.contact_mem j)) (C.axis _)

namespace VariationData

variable (D : VariationData n)

def contact : Fin (n + 2) → Pt :=
  Fin.cases (D.pos .source) (Fin.lastCases (D.pos .sink)
    fun j => axisContact (D.pos (.gate j upper)) (D.pos (.gate j lower)))

theorem start : D.contact 0 = D.pos .source := rfl

theorem finish : D.contact (Fin.last (n + 1)) = D.pos .sink := by
  rw [← Fin.succ_last, contact, Fin.cases_succ, Fin.lastCases_last]

theorem contact_gate (j : Fin n) :
    D.contact j.castSucc.succ = axisContact (D.pos (.gate j upper)) (D.pos (.gate j lower)) := by
  simp [contact]

structure HasOrderedContacts : Prop extends HasLabeledGates D.disk (fun j s => D.pos (.gate j s)) where
  source_on : D.pos .source ∈ (D.disk 0).circle
  sink_on : D.pos .sink ∈ (D.disk (Fin.last n)).circle
  axis_width : ∀ i, |y (D.disk i).center| < (D.disk i).radius
  axis : ∀ k, y (D.contact k) = 0
  contacts : StrictMono fun k => x (D.contact k)

theorem HasOrderedContacts.contact_mem {D : VariationData n} (h : D.HasOrderedContacts) (j : Fin n) :
    D.contact j.castSucc.succ ∈ openSegment ℝ (D.pos (.gate j upper)) (D.pos (.gate j lower)) := by
  rw [D.contact_gate]
  exact axisContact_mem (h.straddle j).1 (h.straddle j).2

def ArcOrdered : Prop :=
  ∀ i s, (D.disk i).arcPos s (D.pos (tag i.castSucc s)) ≤
    (D.disk i).arcPos s (D.pos (tag i.succ s))

def HasOrderedContacts.toDiskChain {D : VariationData n} (h : D.HasOrderedContacts)
    (ho : D.ArcOrdered) : DiskChain n where
  disk := D.disk
  pos := D.pos
  contact := D.contact
  start := D.start
  finish := D.finish
  axis := h.axis
  source_on := h.source_on
  sink_on := h.sink_on
  crossing := h.crossing
  straddle := h.straddle
  contact_mem := h.contact_mem
  centers := h.centers
  contacts := h.contacts
  ordered := ho

theorem alignedChain_L (h : D.align.HasOrderedContacts) (ho : D.align.ArcOrdered) :
    (h.toDiskChain ho).L = dist (D.pos .source) (D.pos .sink) :=
  D.align_dist .source .sink

end VariationData

namespace TendstoVariation

variable {D : ι → VariationData n} {C : DiskChain n} (h : TendstoVariation D l C)
include h

theorem tendsto_contact (k : Fin (n + 2)) :
    Tendsto (fun t => (D t).contact k) l (𝓝 (C.contact k)) := by
  cases k using Fin.cases with
  | zero =>
    rw [C.start]
    exact h.pos .source
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, VariationData.finish, C.finish]
      exact h.pos .sink
    | cast j =>
      simp only [VariationData.contact_gate, ← axisContact_eq_contact C j]
      exact tendsto_axisContact (h.pos _) (h.pos _) ((C.straddle j).2.trans (C.straddle j).1)

theorem eventually_contacts : ∀ᶠ t in l, StrictMono fun k => x ((D t).contact k) := by
  simp only [Fin.strictMono_iff_lt_succ, eventually_all]
  intro i
  have hx (k) := (continuous_x.tendsto _).comp (h.tendsto_contact k)
  exact (hx i.castSucc).eventually_lt (hx i.succ) (C.contacts i.castSucc_lt_succ)

theorem eventually_hasOrderedContacts (hm : ∀ᶠ t in l, (D t).Incident)
    (hy : ∀ᶠ t in l, y ((D t).pos .source) = 0 ∧ y ((D t).pos .sink) = 0) :
    ∀ᶠ t in l, (D t).HasOrderedContacts := by
  have hg : ∀ᶠ t in l, HasLabeledGates (D t).disk (fun j s => (D t).pos (.gate j s)) :=
    eventually_labeledGates_of_mem h.disk (fun j s => h.pos (.gate j s))
      (hm.mono fun _ ht => ht.gate_on)
  filter_upwards [hm, hy, hg, eventually_disk_widths h.disk, h.eventually_contacts]
    with t ht hyt hgt hw hc
  refine ⟨hgt, ht.source_on, ht.sink_on, hw, ?_, hc⟩
  intro k
  cases k using Fin.cases with
  | zero => exact hyt.1
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, VariationData.finish, hyt.2]
    | cast j =>
      rw [VariationData.contact_gate]
      exact axisContact_axis ((hgt.straddle j).2.trans (hgt.straddle j).1)

theorem eventually_aligned (hn : IsNormalized C) (hm : ∀ᶠ t in l, (D t).Incident) :
    ∀ᶠ t in l, (D t).align.HasOrderedContacts := by
  apply (h.align hn).eventually_hasOrderedContacts (hm.mono fun _ ht => ht.align)
  refine Eventually.of_forall fun t => ?_
  rw [VariationData.align_source, VariationData.align_sink]
  exact ⟨rfl, rfl⟩

end TendstoVariation
end DelaunayChains.MaximalChain
