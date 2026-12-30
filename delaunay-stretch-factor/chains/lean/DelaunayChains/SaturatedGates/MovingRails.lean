module

public import DelaunayChains.SaturatedGates.ArcPosition

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} {α : Type*} {l : Filter α}

namespace GateData

variable (G : GateData n)

def rail (i : Fin (n + 1)) (s : Side) : ℝ :=
  (G.disk i).radius * ((G.disk i).arcPos s (G.pos (tag i.succ s)) -
    (G.disk i).arcPos s (G.pos (tag i.castSucc s)))

def g (k : Fin (n + 2)) : ℝ := dist (G.pos (tag k upper)) (G.pos (tag k lower))

def weight : Edge n → ℝ
  | .rail i s => G.rail i s
  | .rung j => G.g j.castSucc.succ

def KeepsZeros (C : DiskChain n) : Prop :=
  ∀ i s, C.rail i s = 0 → G.pos (tag i.castSucc s) = G.pos (tag i.succ s)

theorem KeepsZeros.aligned {G : GateData n} {C : DiskChain n} (hz : G.KeepsZeros C) (a : Pt) :
    (G.aligned a).KeepsZeros C :=
  fun i s he => congrArg (realign a (G.pos .source) (G.pos .sink)) (hz i s he)

structure IsChain : Prop where
  incidence : GateIncidence G
  order : GateOrder G
  ordered : ∀ i s, (G.disk i).arcPos s (G.pos (tag i.castSucc s)) ≤
    (G.disk i).arcPos s (G.pos (tag i.succ s))

def toChain (h : G.IsChain) : DiskChain n where
  disk := G.disk
  pos := G.pos
  contact := G.contact
  start := G.start
  finish := G.finish
  axis := h.order.axis
  source_on := h.incidence.source_on
  sink_on := h.incidence.sink_on
  crossing j := h.order.crossing j (h.incidence.gate_on j)
  straddle := h.order.straddle
  contact_mem := h.order.contact_mem
  centers := h.order.centers
  contacts := h.order.contacts
  ordered := h.ordered

theorem toChain_weight (h : G.IsChain) : (G.toChain h).weight = G.weight := by
  funext e
  cases e <;> rfl

end GateData

namespace GateTendsto

variable {F : α → GateData n} {C : DiskChain n} (h : GateTendsto F l C)
include h

theorem entrance (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => arcFromLeft ((F t).disk i) s ((F t).pos (tag i.castSucc s))) l
      (𝓝 (arcFromLeft (C.disk i) s (C.pos (tag i.castSucc s)))) :=
  (h.disk i).arcFromLeft s (h.pos _) (entrance_mem_slitPlane C i s)

theorem exit (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => arcFromLeft ((F t).disk i) s ((F t).pos (tag i.succ s))) l
      (𝓝 (arcFromLeft (C.disk i) s (C.pos (tag i.succ s)))) :=
  (h.disk i).arcFromLeft s (h.pos _) (exit_mem_slitPlane C i s)

theorem rail (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => (F t).rail i s) l (𝓝 (C.rail i s)) := by
  simpa only [arcFromLeft_sub, GateData.rail, DiskChain.rail] using
    (h.disk i).radius.mul ((h.exit i s).sub (h.entrance i s))

theorem g (k : Fin (n + 2)) : Tendsto (fun t => (F t).g k) l (𝓝 (C.g k)) :=
  (h.pos (tag k upper)).dist (h.pos (tag k lower))

theorem weight (e : Edge n) : Tendsto (fun t => (F t).weight e) l (𝓝 (C.weight e)) := by
  cases e with
  | rail i s => exact h.rail i s
  | rung j => exact h.g j.castSucc.succ

theorem eventually_strict_order :
    ∀ᶠ t in l, ∀ i s, 0 < C.rail i s →
      ((F t).disk i).arcPos s ((F t).pos (tag i.castSucc s)) <
        ((F t).disk i).arcPos s ((F t).pos (tag i.succ s)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun hp => ?_
  rw [DiskChain.rail, mul_pos_iff_of_pos_left (C.disk i).radius_pos, sub_pos] at hp
  simpa only [arcFromLeft, add_lt_add_iff_right] using
    (h.entrance i s).eventually_lt (h.exit i s) (add_lt_add_left hp _)

theorem eventually_aligned_isChain (hi : ∀ᶠ t in l, GateIncidence (F t))
    (hz : ∀ᶠ t in l, (F t).KeepsZeros C) :
    ∀ᶠ t in l, ((F t).aligned (C.pos .source)).IsChain := by
  filter_upwards [hi, h.eventually_aligned_order, h.aligned.eventually_strict_order, hz]
    with t hon ho hs hzero
  refine ⟨hon.aligned _, ho, fun i s => ?_⟩
  rcases (show 0 ≤ C.rail i s from C.weight_nonneg (.rail i s)).eq_or_lt with he | hp
  · rw [hzero.aligned (C.pos .source) i s he.symm]
  · exact (hs i s hp).le

theorem exists_aligned_chains (hi : ∀ᶠ t in l, GateIncidence (F t))
    (hz : ∀ᶠ t in l, (F t).KeepsZeros C) :
    ∃ A : α → DiskChain n, (∀ e, Tendsto (fun t => (A t).weight e) l (𝓝 (C.weight e))) ∧
      ∀ᶠ t in l,
        let G := (F t).aligned (C.pos .source)
        (A t).disk = G.disk ∧ (A t).pos = G.pos ∧ (A t).weight = G.weight ∧
        (A t).L = dist ((F t).pos .source) ((F t).pos .sink) ∧
        ∀ i s, (A t).rail i s = 0 ↔ C.rail i s = 0 := by
  classical
  let G t := (F t).aligned (C.pos .source)
  let A t := if ht : (G t).IsChain then (G t).toChain ht else C
  have hc : ∀ᶠ t in l, (G t).IsChain := h.eventually_aligned_isChain hi hz
  have ha (t) (ht : (G t).IsChain) : A t = (G t).toChain ht := dite_eq_left ht
  refine ⟨A, fun e => (h.aligned.weight e).congr' ?_, ?_⟩
  · filter_upwards [hc] with t ht
    rw [ha t ht, GateData.toChain_weight]
  filter_upwards [hc, hz, h.aligned.eventually_strict_order] with t ht hzero hs
  rw [ha t ht]
  refine ⟨rfl, rfl, (G t).toChain_weight ht, dist_realign _ _ _ _ _, fun i s => ?_⟩
  constructor
  · intro hrail
    by_contra hn
    have hp : 0 < C.rail i s := lt_of_le_of_ne (C.weight_nonneg (.rail i s)) (Ne.symm hn)
    exact (mul_pos ((G t).disk i).radius_pos (sub_pos.mpr (hs i s hp))).ne' hrail
  · intro hrail
    exact (rail_eq_zero_iff _ i s).mpr (hzero.aligned _ i s hrail)

end GateTendsto

end DelaunayChains.SaturatedGates
