module

public import DelaunayStretch.Criticality.MotionAxis

@[expose] public noncomputable section

namespace DelaunayStretch
open AffineMap Filter Ladder Set Side
open scoped Topology

variable {T : Type*} [TopologicalSpace T] {t₀ : T}

def axialContact (a b : Pt) : Pt := lineMap a b (y a / (y a - y b))

@[simp] theorem axialContact_self (a : Pt) : axialContact a a = a :=
  lineMap_same_apply _ _

theorem y_lineMap_eq_zero_iff {a b : Pt} (hne : y a ≠ y b) (s : ℝ) :
    y (lineMap a b s) = 0 ↔ s = y a / (y a - y b) := by
  change s * (y b - y a) + y a = 0 ↔ _
  rw [← neg_sub (y a) (y b), mul_neg, add_comm, ← sub_eq_add_neg, sub_eq_zero,
    eq_comm, eq_div_iff (sub_ne_zero.mpr hne)]

theorem y_axialContact {a b : Pt} (hne : y a ≠ y b) : y (axialContact a b) = 0 :=
  (y_lineMap_eq_zero_iff hne _).mpr rfl

theorem axialContact_mem_openSegment {a b : Pt} (ha : 0 < y a) (hb : y b < 0) :
    axialContact a b ∈ openSegment ℝ a b := by
  have hd := sub_pos.mpr (hb.trans ha)
  exact lineMap_mem_openSegment ℝ a b
    ⟨div_pos ha hd, (div_lt_one hd).mpr (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hb))⟩

theorem axis_inter_segment_of_straddle {a b : Pt} (ha : 0 < y a) (hb : y b < 0) :
    {p | y p = 0} ∩ segment ℝ a b = {axialContact a b} := by
  have hne := (hb.trans ha).ne'
  ext p
  rw [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hp⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨s, _, rfl⟩ := hp
    rw [(y_lineMap_eq_zero_iff hne s).mp hy]
    rfl
  · rintro rfl
    exact ⟨y_axialContact hne, openSegment_subset_segment ℝ _ _ (axialContact_mem_openSegment ha hb)⟩

theorem continuousAt_axialContact {a b : T → Pt} (ha : ContinuousAt a t₀)
    (hb : ContinuousAt b t₀) (hne : y (a t₀) ≠ y (b t₀)) :
    ContinuousAt (fun t => axialContact (a t) (b t)) t₀ := by
  have hu := (continuousAt_pt_iff.mp ha).2
  have hl := (continuousAt_pt_iff.mp hb).2
  exact ((hu.div (hu.sub hl) (sub_ne_zero.mpr hne)).smul (hb.sub ha)).add ha

namespace DiskChain.Motion

variable [Zero T] {n : ℕ} {C : DiskChain n} (M : C.Motion T)

def alignedContact (t : T) (k : Fin (n + 2)) : Pt :=
  axialContact (M.alignedPos t (tag k upper)) (M.alignedPos t (tag k lower))

theorem aligned_start (t : T) : M.alignedContact t 0 = M.alignedPos t .source :=
  axialContact_self _

theorem aligned_finish (t : T) :
    M.alignedContact t (Fin.last (n + 1)) = M.alignedPos t .sink := by
  rw [alignedContact, tag_last, tag_last, axialContact_self]

theorem alignedContact_gate (t : T) (j : Fin n) :
    M.alignedContact t j.castSucc.succ =
      axialContact (M.alignedPos t (.gate j upper)) (M.alignedPos t (.gate j lower)) := by
  rw [alignedContact, tag_gate, tag_gate]

theorem eventually_axis_inter_gate :
    ∀ᶠ t in 𝓝 0, ∀ k, {p | y p = 0} ∩
      segment ℝ (M.alignedPos t (tag k upper)) (M.alignedPos t (tag k lower)) =
        {M.alignedContact t k} := by
  filter_upwards [M.eventually_straddle] with t hs k
  cases k using Fin.cases with
  | zero =>
    rw [M.aligned_start, tag_zero, tag_zero, segment_same, M.aligned_source]
    exact inter_singleton_of_mem C.source_axis
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, M.aligned_finish, tag_last, tag_last, segment_same]
      exact inter_singleton_of_mem (M.aligned_sink_axis t)
    | cast j =>
      rw [M.alignedContact_gate, tag_gate, tag_gate]
      exact axis_inter_segment_of_straddle (hs j).1 (hs j).2

theorem eventually_contact_mem :
    ∀ᶠ t in 𝓝 0, ∀ j : Fin n, M.alignedContact t j.castSucc.succ ∈ openSegment ℝ
      (M.alignedPos t (.gate j upper)) (M.alignedPos t (.gate j lower)) := by
  filter_upwards [M.eventually_straddle] with t hs j
  rw [M.alignedContact_gate]
  exact axialContact_mem_openSegment (hs j).1 (hs j).2

theorem eventually_axis : ∀ᶠ t in 𝓝 0, ∀ k, y (M.alignedContact t k) = 0 := by
  filter_upwards [M.eventually_axis_inter_gate] with t he k
  have hp := mem_singleton (M.alignedContact t k)
  rw [← he k] at hp
  exact hp.1

@[simp] theorem alignedContact_zero (k : Fin (n + 2)) : M.alignedContact 0 k = C.contact k := by
  have he := M.eventually_axis_inter_gate.self_of_nhds k
  simp only [M.alignedPos_zero] at he
  have hp : M.alignedContact 0 k ∈ {p | y p = 0} ∩ C.G k := he.symm ▸ mem_singleton _
  exact C.eq_contact_of_mem_G k hp.2 hp.1

theorem continuousAt_alignedContact (k : Fin (n + 2)) :
    ContinuousAt (fun t => M.alignedContact t k) 0 := by
  cases k using Fin.cases with
  | zero =>
    simp only [M.aligned_start]
    exact M.continuousAt_alignedPos .source
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, M.aligned_finish]
      exact M.continuousAt_alignedPos .sink
    | cast j =>
      simp only [M.alignedContact_gate]
      obtain ⟨ha, hb⟩ := M.eventually_straddle.self_of_nhds j
      exact continuousAt_axialContact (M.continuousAt_alignedPos _)
        (M.continuousAt_alignedPos _) (hb.trans ha).ne'

theorem eventually_contacts :
    ∀ᶠ t in 𝓝 0, StrictMono fun k => x (M.alignedContact t k) := by
  apply eventually_strictMono_x M.alignedContact M.continuousAt_alignedContact
  simpa using C.contacts

def Incident (t : T) : Prop :=
  ∀ (i : Fin (n + 1)) (s : Side),
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
    M.pos t (tag i.succ s) ∈ (M.disk t i).circle

theorem incident_zero : M.Incident 0 := by
  intro i s
  simpa only [M.pos_zero, M.disk_zero] using And.intro (C.entrance_on i s) (C.exit_on i s)

theorem Incident.gate_on {M : C.Motion T} {t : T} (h : M.Incident t) (j : Fin n) (s : Side) :
    M.pos t (.gate j s) ∈ (M.disk t j.castSucc).circle ∩ (M.disk t j.succ).circle := by
  constructor
  · simpa only [tag_gate] using (h j.castSucc s).2
  · simpa only [Fin.castSucc_succ, tag_gate] using (h j.succ s).1

structure Crossings (t : T) : Prop where
  axis : ∀ k, y (M.alignedContact t k) = 0
  source_on : M.alignedPos t .source ∈ (M.alignedDisk t 0).circle
  sink_on : M.alignedPos t .sink ∈ (M.alignedDisk t (Fin.last n)).circle
  crossing : ∀ j : Fin n, (M.alignedDisk t j.castSucc).circle ∩ (M.alignedDisk t j.succ).circle =
    {M.alignedPos t (.gate j upper), M.alignedPos t (.gate j lower)}
  straddle : ∀ j, 0 < y (M.alignedPos t (.gate j upper)) ∧ y (M.alignedPos t (.gate j lower)) < 0
  contact_mem : ∀ j : Fin n, M.alignedContact t j.castSucc.succ ∈ openSegment ℝ
    (M.alignedPos t (.gate j upper)) (M.alignedPos t (.gate j lower))
  centers : StrictMono fun i => x (M.alignedDisk t i).center
  contacts : StrictMono fun k => x (M.alignedContact t k)

theorem eventually_crossings : ∀ᶠ t in 𝓝 0, M.Incident t → M.Crossings t := by
  filter_upwards [M.eventually_axis, M.eventually_crossing, M.eventually_straddle,
    M.eventually_contact_mem, M.eventually_centers, M.eventually_contacts]
    with t hy he hs hm hcent hcont hon
  refine ⟨hy, ?_, ?_, fun j => he j (hon.gate_on j), hs, hm, hcent, hcont⟩
  · exact (M.alignedPos_mem_circle t .source 0).mpr (hon 0 upper).1
  · rw [M.alignedPos_mem_circle]
    simpa only [Fin.succ_last, tag_last] using (hon (Fin.last n) upper).2

end DiskChain.Motion
end DelaunayStretch
