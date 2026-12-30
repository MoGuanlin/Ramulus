module

public import DelaunayChains.SaturatedGates.CircleIntersections
public import DelaunayChains.SaturatedGates.Wedge

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {α : Type*} {l : Filter α} {n : ℕ}

theorem tendsto_x {p : α → Pt} {p₀ : Pt} (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => x (p t)) l (𝓝 (x p₀)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).tendsto _).comp hp

theorem tendsto_y {p : α → Pt} {p₀ : Pt} (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => y (p t)) l (𝓝 (y p₀)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).tendsto _).comp hp

section Crossing

variable {a b : Pt}

theorem axisCrossing_axis (hab : y b < y a) : y (axisCrossing a b) = 0 := by
  change y a + y a / (y a - y b) * (y b - y a) = 0
  rw [← neg_sub (y a), mul_neg, div_mul_cancel₀ _ (sub_pos.mpr hab).ne', add_neg_cancel]

theorem axisCrossing_mem_openSegment (ha : 0 < y a) (hb : y b < 0) :
    axisCrossing a b ∈ openSegment ℝ a b := by
  have hd := sub_pos.mpr (hb.trans ha)
  rw [openSegment_eq_image']
  exact ⟨y a / (y a - y b), ⟨div_pos ha hd,
    (div_lt_one hd).mpr (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hb))⟩, rfl⟩

theorem tendsto_axisCrossing {u v : α → Pt} (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 b)) (hab : y b < y a) :
    Tendsto (fun t => axisCrossing (u t) (v t)) l (𝓝 (axisCrossing a b)) := by
  have hy := tendsto_y hu
  exact hu.add ((hy.div (hy.sub (tendsto_y hv)) (sub_pos.mpr hab).ne').smul (hv.sub hu))

theorem continuousAt_axisCrossing (hab : y b < y a) :
    ContinuousAt (fun z : Pt × Pt => axisCrossing z.1 z.2) (a, b) :=
  tendsto_axisCrossing continuousAt_fst continuousAt_snd hab

end Crossing

structure GateData (n : ℕ) where
  disk : Fin (n + 1) → Disk
  pos : Tag n → Pt

namespace GateData

def ofDisks (D : Fin (n + 1) → Disk) (u v : Pt) : GateData n where
  disk := D
  pos
    | .source => u
    | .sink => v
    | .gate j s => circlePoint (D j.castSucc) (D j.succ) s

variable (G : GateData n)

def aligned (a : Pt) : GateData n :=
  let e := realign a (G.pos .source) (G.pos .sink)
  ⟨fun i => (G.disk i).map e, fun w => e (G.pos w)⟩

@[simp] theorem aligned_on_circle (a : Pt) (i : Fin (n + 1)) (w : Tag n) :
    (G.aligned a).pos w ∈ ((G.aligned a).disk i).circle ↔ G.pos w ∈ (G.disk i).circle :=
  (G.disk i).mem_circle_map _ _

def contact (k : Fin (n + 2)) : Pt :=
  axisCrossing (G.pos (tag k upper)) (G.pos (tag k lower))

@[simp] theorem start : G.contact 0 = G.pos .source := by
  simp [contact, axisCrossing]

@[simp] theorem finish : G.contact (Fin.last (n + 1)) = G.pos .sink := by
  simp [contact, axisCrossing]

@[simp] theorem contact_gate (j : Fin n) :
    G.contact j.castSucc.succ = axisCrossing (G.pos (.gate j upper)) (G.pos (.gate j lower)) := by
  rw [contact, tag_gate, tag_gate]

end GateData

structure GateOrder (G : GateData n) : Prop where
  source_axis : y (G.pos .source) = 0
  sink_axis : y (G.pos .sink) = 0
  straddle : ∀ j, 0 < y (G.pos (.gate j upper)) ∧ y (G.pos (.gate j lower)) < 0
  centers : StrictMono fun i => x (G.disk i).center
  contacts : StrictMono fun k => x (G.contact k)

namespace GateOrder

variable {G : GateData n} (h : GateOrder G)
include h

theorem axis (k : Fin (n + 2)) : y (G.contact k) = 0 := by
  cases k using Fin.cases with
  | zero => rw [G.start, h.source_axis]
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, G.finish, h.sink_axis]
    | cast j =>
      rw [G.contact_gate]
      exact axisCrossing_axis ((h.straddle j).2.trans (h.straddle j).1)

theorem contact_mem (j : Fin n) :
    G.contact j.castSucc.succ ∈ openSegment ℝ (G.pos (.gate j upper)) (G.pos (.gate j lower)) := by
  rw [G.contact_gate]
  exact axisCrossing_mem_openSegment (h.straddle j).1 (h.straddle j).2

theorem crossing (j : Fin n)
    (hon : ∀ s, G.pos (.gate j s) ∈ (G.disk j.castSucc).circle ∩ (G.disk j.succ).circle) :
    (G.disk j.castSucc).circle ∩ (G.disk j.succ).circle =
      {G.pos (.gate j upper), G.pos (.gate j lower)} :=
  circle_inter_prescribed (fun he => (h.centers j.castSucc_lt_succ).ne (congrArg x he))
    (fun he => ((h.straddle j).2.trans (h.straddle j).1).ne' (congrArg y he))
    (hon upper) (hon lower)

end GateOrder

structure GateTendsto (F : α → GateData n) (l : Filter α) (C : DiskChain n) : Prop where
  disk : ∀ i, DiskTendsto (fun t => (F t).disk i) l (C.disk i)
  pos : ∀ w, Tendsto (fun t => (F t).pos w) l (𝓝 (C.pos w))

namespace GateTendsto

variable {F : α → GateData n} {C : DiskChain n}

theorem ofDisks {D : α → Fin (n + 1) → Disk} {u v : α → Pt}
    (hD : ∀ i, DiskTendsto (fun t => D t i) l (C.disk i))
    (hu : Tendsto u l (𝓝 (C.pos .source))) (hv : Tendsto v l (𝓝 (C.pos .sink))) :
    GateTendsto (fun t => GateData.ofDisks (D t) (u t) (v t)) l C := by
  refine ⟨hD, fun w => ?_⟩
  cases w with
  | source => exact hu
  | sink => exact hv
  | gate j s => exact tendsto_circlePoint_initial C j (hD j.castSucc) (hD j.succ) s

theorem aligned (h : GateTendsto F l C) :
    GateTendsto (fun t => (F t).aligned (C.pos .source)) l C := by
  have hu := h.pos .source
  have hv := h.pos .sink
  exact ⟨fun i => ⟨tendsto_realign_initial C hu hv (h.disk i).center, (h.disk i).radius⟩,
    fun w => tendsto_realign_initial C hu hv (h.pos w)⟩

theorem eventually_straddle (h : GateTendsto F l C) :
    ∀ᶠ t in l, ∀ j, 0 < y ((F t).pos (.gate j upper)) ∧ y ((F t).pos (.gate j lower)) < 0 := by
  refine eventually_all.mpr fun j => ?_
  exact ((tendsto_y (h.pos (.gate j upper))).eventually_const_lt (C.straddle j).1).and
    ((tendsto_y (h.pos (.gate j lower))).eventually_lt_const (C.straddle j).2)

private theorem eventually_x_order {m : ℕ} {p : α → Fin (m + 1) → Pt} {p₀ : Fin (m + 1) → Pt}
    (hp : ∀ i, Tendsto (fun t => p t i) l (𝓝 (p₀ i))) (hx : StrictMono fun i => x (p₀ i)) :
    ∀ᶠ t in l, StrictMono fun i => x (p t i) := by
  simp only [Fin.strictMono_iff_lt_succ, eventually_all]
  exact fun i => (tendsto_x (hp i.castSucc)).eventually_lt (tendsto_x (hp i.succ))
    (hx i.castSucc_lt_succ)

theorem eventually_centers (h : GateTendsto F l C) :
    ∀ᶠ t in l, StrictMono fun i => x ((F t).disk i).center :=
  eventually_x_order (fun i => (h.disk i).center) C.centers

theorem contact (h : GateTendsto F l C) (k : Fin (n + 2)) :
    Tendsto (fun t => (F t).contact k) l (𝓝 (C.contact k)) := by
  cases k using Fin.cases with
  | zero => simpa only [GateData.start, C.start] using h.pos .source
  | succ k =>
    cases k using Fin.lastCases with
    | last => simpa only [Fin.succ_last, GateData.finish, C.finish] using h.pos .sink
    | cast j =>
      simp only [GateData.contact_gate, contact_eq_axisCrossing, tag_gate]
      exact tendsto_axisCrossing (h.pos (.gate j upper)) (h.pos (.gate j lower))
        ((C.straddle j).2.trans (C.straddle j).1)

theorem eventually_contacts (h : GateTendsto F l C) :
    ∀ᶠ t in l, StrictMono fun k => x ((F t).contact k) :=
  eventually_x_order h.contact C.contacts

theorem eventually_aligned_order (h : GateTendsto F l C) :
    ∀ᶠ t in l, GateOrder ((F t).aligned (C.pos .source)) := by
  have ha := h.aligned
  filter_upwards [eventually_realign_axis C (h.pos .source) (h.pos .sink),
    ha.eventually_straddle, ha.eventually_centers, ha.eventually_contacts] with t ht hs hc hx
  exact ⟨ht.1, ht.2.1, hs, hc, hx⟩

end GateTendsto

theorem eventually_aligned_gates (C : DiskChain n)
    {D : α → Fin (n + 1) → Disk} {u v : α → Pt}
    (hD : ∀ i, DiskTendsto (fun t => D t i) l (C.disk i))
    (hu : Tendsto u l (𝓝 (C.pos .source))) (hv : Tendsto v l (𝓝 (C.pos .sink))) :
    ∀ᶠ t in l,
      let G := (GateData.ofDisks (D t) (u t) (v t)).aligned (C.pos .source)
      GateOrder G ∧ ∀ j : Fin n, (G.disk j.castSucc).circle ∩ (G.disk j.succ).circle =
        {G.pos (.gate j upper), G.pos (.gate j lower)} := by
  have ho := (GateTendsto.ofDisks (C := C) hD hu hv).eventually_aligned_order
  filter_upwards [ho, eventually_gate_intersections C hD] with t ht hi
  refine ⟨ht, fun j => ht.crossing j fun s => ?_⟩
  rw [Set.mem_inter_iff, GateData.aligned_on_circle, GateData.aligned_on_circle,
    ← Set.mem_inter_iff]
  change circlePoint (D t j.castSucc) (D t j.succ) s ∈
    (D t j.castSucc).circle ∩ (D t j.succ).circle
  rw [(hi j).2]
  cases s <;> simp

end DelaunayChains.SaturatedGates
