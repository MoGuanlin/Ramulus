module

public import DelaunayChains.SaturatedGates.ArcBranch
public import DelaunayChains.SaturatedGates.MovingGates
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} {α : Type*} {l : Filter α}

theorem axis_intersections (O : Disk) (s : Side) (hw : |y O.center| < O.radius) :
    let a := O.arcPoint s (-O.arcHalfAngle s)
    let b := O.arcPoint s (O.arcHalfAngle s)
    O.circle ∩ {p | y p = 0} = {a, b} ∧ x a < x O.center ∧ x O.center < x b := by
  have inside (p : Pt) (hx : x p = x O.center) (hy : y p = 0) : p ∈ O.openDisk := by
    rw [O.mem_openDisk, ← sq_lt_sq₀ dist_nonneg O.radius_pos.le, dist_sq_coordinates,
      hx, sub_self, hy, zero_sub, neg_sq, zero_pow two_ne_zero, zero_add, ← sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) O.radius_pos.le).mpr hw
  have hc := inside !₂[x O.center, 0] rfl rfl
  obtain ⟨⟨hl, hxl⟩, hr, hxr⟩ := O.axis_ends s hw rfl hc
  refine ⟨?_, hxl, hxr⟩
  ext p
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hy⟩
    have hx : x p ≠ x O.center := fun he =>
      ((O.mem_openDisk p).mp (inside p he hy)).ne ((O.mem_circle p).mp hp)
    rcases hx.lt_or_gt with h | h
    · left
      rw [← O.arcPos_left s hp hy h, O.arcPoint_arcPos s hp]
    · right
      rw [← O.arcPos_right s hp hy h, O.arcPoint_arcPos s hp]
  · rintro (rfl | rfl)
    · exact ⟨O.arcPoint_mem_circle s _, hl⟩
    · exact ⟨O.arcPoint_mem_circle s _, hr⟩

structure GateIncidence (G : GateData n) : Prop where
  source_on : G.pos .source ∈ (G.disk 0).circle
  sink_on : G.pos .sink ∈ (G.disk (Fin.last n)).circle
  gate_on : ∀ j s, G.pos (.gate j s) ∈ (G.disk j.castSucc).circle ∩ (G.disk j.succ).circle

namespace GateIncidence

variable {G : GateData n} (h : GateIncidence G)
include h

theorem aligned (a : Pt) : GateIncidence (G.aligned a) := by
  refine ⟨(G.aligned_on_circle a _ _).mpr h.source_on,
    (G.aligned_on_circle a _ _).mpr h.sink_on, fun j s => ?_⟩
  rw [Set.mem_inter_iff, G.aligned_on_circle, G.aligned_on_circle]
  exact h.gate_on j s

theorem entrance_on (i : Fin (n + 1)) (s : Side) :
    G.pos (tag i.castSucc s) ∈ (G.disk i).circle := by
  cases i using Fin.cases with
  | zero => exact h.source_on
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate]
    exact (h.gate_on j s).2

theorem exit_on (i : Fin (n + 1)) (s : Side) :
    G.pos (tag i.succ s) ∈ (G.disk i).circle := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, tag_last]
    exact h.sink_on
  | cast j =>
    rw [tag_gate]
    exact (h.gate_on j s).1

end GateIncidence

namespace GateOrder

variable {G : GateData n} (h : GateOrder G) (hi : GateIncidence G)
include h hi

theorem contact_interior (j : Fin n) :
    G.contact j.castSucc.succ ∈ (G.disk j.castSucc).openDisk ∩ (G.disk j.succ).openDisk := by
  have hne : G.pos (.gate j upper) ≠ G.pos (.gate j lower) := fun he =>
    ((h.straddle j).2.trans (h.straddle j).1).ne' (congrArg y he)
  have inside {O : Disk} (ha : G.pos (.gate j upper) ∈ O.circle)
      (hb : G.pos (.gate j lower) ∈ O.circle) : G.contact j.castSucc.succ ∈ O.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall ha)
      (Metric.sphere_subset_closedBall hb) hne (h.contact_mem j)
  exact ⟨inside (hi.gate_on j upper).1 (hi.gate_on j lower).1,
    inside (hi.gate_on j upper).2 (hi.gate_on j lower).2⟩

theorem terminal_sides :
    x (G.pos .source) < x (G.disk 0).center ∧
      x (G.disk (Fin.last n)).center < x (G.pos .sink) := by
  cases n with
  | zero =>
    have hx : x (G.pos .source) < x (G.pos .sink) := by
      rw [← G.start, ← G.finish]
      exact h.contacts Fin.last_pos
    exact (G.disk 0).center_between_of_horizontal_chord hi.source_on hi.sink_on
      (h.source_axis.trans h.sink_axis.symm) hx
  | succ n =>
    constructor
    · have hc := (h.contact_interior hi 0).1
      have hd := (G.disk 0).abs_sub_x_le (Metric.ball_subset_closedBall hc) hi.source_on
        ((h.axis _).trans h.source_axis.symm)
      have hx : x (G.pos .source) < x (G.contact (0 : Fin (n + 1)).castSucc.succ) := by
        rw [← G.start]
        exact h.contacts (Fin.succ_pos _)
      by_contra! he
      rw [abs_of_nonneg (sub_nonneg.mpr he)] at hd
      linarith only [hx, (le_abs_self _).trans hd]
    · have hc := (h.contact_interior hi (Fin.last n)).2
      have hd := (G.disk (Fin.last (n + 1))).abs_sub_x_le
        (Metric.ball_subset_closedBall hc) hi.sink_on ((h.axis _).trans h.sink_axis.symm)
      have hx : x (G.contact (Fin.last n).castSucc.succ) < x (G.pos .sink) := by
        rw [← G.finish, ← Fin.castSucc_succ]
        exact h.contacts (Fin.castSucc_lt_last _)
      by_contra! he
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd
      linarith only [hx, (neg_le_abs _).trans hd]

theorem terminal_arcPos (s : Side) :
    (G.disk 0).arcPos s (G.pos .source) = -(G.disk 0).arcHalfAngle s ∧
      (G.disk (Fin.last n)).arcPos s (G.pos .sink) = (G.disk (Fin.last n)).arcHalfAngle s := by
  obtain ⟨hl, hr⟩ := h.terminal_sides hi
  exact ⟨(G.disk 0).arcPos_left s hi.source_on h.source_axis hl,
    (G.disk (Fin.last n)).arcPos_right s hi.sink_on h.sink_axis hr⟩

theorem terminal_points (s : Side) :
    G.pos .source = (G.disk 0).arcPoint s (-(G.disk 0).arcHalfAngle s) ∧
      G.pos .sink = (G.disk (Fin.last n)).arcPoint s ((G.disk (Fin.last n)).arcHalfAngle s) := by
  obtain ⟨hl, hr⟩ := h.terminal_arcPos hi s
  rw [← hl, ← hr, (G.disk 0).arcPoint_arcPos s hi.source_on,
    (G.disk (Fin.last n)).arcPoint_arcPos s hi.sink_on]
  exact ⟨rfl, rfl⟩

end GateOrder

theorem eventually_ofDisks_incidence (C : DiskChain n)
    {D : α → Fin (n + 1) → Disk} {u v : α → Pt}
    (hD : ∀ i, DiskTendsto (fun t => D t i) l (C.disk i))
    (hu : ∀ᶠ t in l, u t ∈ (D t 0).circle)
    (hv : ∀ᶠ t in l, v t ∈ (D t (Fin.last n)).circle) :
    ∀ᶠ t in l, GateIncidence (GateData.ofDisks (D t) (u t) (v t)) := by
  have ht : ∀ᶠ t in l, ∀ j : Fin n, Transverse (D t j.castSucc) (D t j.succ) :=
    eventually_all.mpr fun j => (gate_transverse C j).eventually (hD j.castSucc) (hD j.succ)
  filter_upwards [hu, hv, ht] with t h₀ h₁ h
  exact ⟨h₀, h₁, fun j s => (h j).circlePoint_mem s⟩

namespace GateTendsto

variable {F : α → GateData n} {C : DiskChain n}

theorem eventually_axis_width (h : GateTendsto F l C) :
    ∀ᶠ t in l, ∀ i, |y ((F t).disk i).center| < ((F t).disk i).radius :=
  eventually_all.mpr fun i =>
    (tendsto_y (h.disk i).center).abs.eventually_lt (h.disk i).radius (axis_width C i)

theorem eventually_aligned_terminals (h : GateTendsto F l C)
    (hi : ∀ᶠ t in l, GateIncidence (F t)) :
    ∀ᶠ t in l,
      let G := (F t).aligned (C.pos .source)
      (∀ i, |y (G.disk i).center| < (G.disk i).radius) ∧
      ∀ s, G.pos .source = (G.disk 0).arcPoint s (-(G.disk 0).arcHalfAngle s) ∧
        G.pos .sink = (G.disk (Fin.last n)).arcPoint s ((G.disk (Fin.last n)).arcHalfAngle s) := by
  filter_upwards [h.aligned.eventually_axis_width, h.eventually_aligned_order, hi] with t hw ho hon
  exact ⟨hw, ho.terminal_points (hon.aligned _)⟩

end GateTendsto

end DelaunayChains.SaturatedGates
