module

public import DelaunayChains.MaximalChain.MaximizingSequence
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side Set

variable {n : ℕ} {C : ℕ → DiskChain n} {ε : ℝ}

structure GateData (n : ℕ) where
  contact : Fin (n + 2) → Pt
  pos : Tag n → Pt
  leftX : Fin (n + 1) → ℝ
  rightX : Fin (n + 1) → ℝ

namespace GateData

variable (D : GateData n)

def G (i : Fin (n + 2)) : Set Pt := segment ℝ (D.pos (tag i upper)) (D.pos (tag i lower))

def gateX (j : Fin n) : ℝ := x (D.contact j.castSucc.succ)

def gateDist (j : Fin n) (s : Side) : ℝ := dist (D.pos (.gate j s)) (D.contact j.castSucc.succ)

end GateData

structure IsGateLimit (C : ℕ → DiskChain n) (ε : ℝ) (D : GateData n) : Prop where
  seq : IsMaximizingSequence C ε
  tendsto_contact : ∀ i, Tendsto (fun k => (C k).contact i) atTop (𝓝 (D.contact i))
  tendsto_pos : ∀ v, Tendsto (fun k => (C k).pos v) atTop (𝓝 (D.pos v))
  tendsto_leftX : ∀ i, Tendsto (fun k => leftX (C k) i) atTop (𝓝 (D.leftX i))
  tendsto_rightX : ∀ i, Tendsto (fun k => rightX (C k) i) atTop (𝓝 (D.rightX i))

theorem IsMaximizingSequence.exists_gateLimit (h : IsMaximizingSequence C ε) :
    ∃ (φ : ℕ → ℕ) (D : GateData n), StrictMono φ ∧ IsGateLimit (C ∘ φ) ε D := by
  have hc : IsCompact {c : Fin (n + 2) → Pt | ∀ i, c i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hp : IsCompact {p : Tag n → Pt |
      ∀ v, p v ∈ Metric.closedBall 0 (1 + 1 / (4 * gateDistLowerBound n ε))} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have he : IsCompact {e : Fin (n + 1) → ℝ | ∀ i, e i ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  let u := fun k => (((C k).contact, (C k).pos), leftX (C k), rightX (C k))
  obtain ⟨⟨⟨c, p⟩, l, r⟩, -, φ, hφ, hu⟩ :=
    ((hc.prod hp).prod (he.prod he)).tendsto_subseq (x := u) fun k =>
      ⟨⟨(h.normalized k).contact_mem_closedBall, h.pos_mem_closedBall k⟩,
        fun i => ((h.normalized k).axis_ends_mem i).1,
        fun i => ((h.normalized k).axis_ends_mem i).2⟩
  exact ⟨φ, ⟨c, p, l, r⟩, hφ, h.subseq hφ,
    tendsto_pi_nhds.mp hu.fst_nhds.fst_nhds, tendsto_pi_nhds.mp hu.fst_nhds.snd_nhds,
    tendsto_pi_nhds.mp hu.snd_nhds.fst_nhds, tendsto_pi_nhds.mp hu.snd_nhds.snd_nhds⟩

theorem continuous_x : Continuous x := PiLp.continuous_apply _ _ _

theorem continuous_y : Continuous y := PiLp.continuous_apply _ _ _

namespace IsGateLimit

variable {D : GateData n} (h : IsGateLimit C ε D)
include h

theorem tendsto_contact_x (i : Fin (n + 2)) :
    Tendsto (fun k => x ((C k).contact i)) atTop (𝓝 (x (D.contact i))) :=
  (continuous_x.tendsto _).comp (h.tendsto_contact i)

theorem tendsto_pos_x (v : Tag n) :
    Tendsto (fun k => x ((C k).pos v)) atTop (𝓝 (x (D.pos v))) :=
  (continuous_x.tendsto _).comp (h.tendsto_pos v)

theorem tendsto_pos_y (v : Tag n) :
    Tendsto (fun k => y ((C k).pos v)) atTop (𝓝 (y (D.pos v))) :=
  (continuous_y.tendsto _).comp (h.tendsto_pos v)

theorem source : D.pos .source = 0 :=
  tendsto_nhds_unique_of_forall (h.tendsto_pos .source) tendsto_const_nhds
    fun k => (h.seq.normalized k).source

theorem sink : D.pos .sink = !₂[1, 0] :=
  tendsto_nhds_unique_of_forall (h.tendsto_pos .sink) tendsto_const_nhds
    fun k => (h.seq.normalized k).sink

theorem start : D.contact 0 = D.pos .source :=
  tendsto_nhds_unique_of_forall (h.tendsto_contact 0) (h.tendsto_pos .source)
    fun k => (C k).start

theorem finish : D.contact (Fin.last (n + 1)) = D.pos .sink :=
  tendsto_nhds_unique_of_forall (h.tendsto_contact _) (h.tendsto_pos .sink)
    fun k => (C k).finish

theorem axis (i : Fin (n + 2)) : y (D.contact i) = 0 :=
  tendsto_nhds_unique_of_forall ((continuous_y.tendsto _).comp (h.tendsto_contact i))
    tendsto_const_nhds fun k => (C k).axis i

theorem contacts : Monotone fun i => x (D.contact i) :=
  fun i j hij => le_of_tendsto_of_tendsto' (h.tendsto_contact_x i) (h.tendsto_contact_x j)
    fun k => (C k).contacts.monotone hij

theorem axis_terminals : D.leftX 0 = 0 ∧ D.rightX (Fin.last n) = 1 := by
  constructor
  · exact tendsto_nhds_unique_of_forall (h.tendsto_leftX 0) tendsto_const_nhds fun k =>
      (congrArg x (MaximalChain.axis_terminals (C k)).1).trans (h.seq.normalized k).source_x
  · exact tendsto_nhds_unique_of_forall (h.tendsto_rightX _) tendsto_const_nhds fun k =>
      (congrArg x (MaximalChain.axis_terminals (C k)).2).trans (h.seq.normalized k).sink_x

theorem axis_mono : Monotone D.leftX ∧ Monotone D.rightX :=
  ⟨fun i j hij => le_of_tendsto_of_tendsto' (h.tendsto_leftX i) (h.tendsto_leftX j)
    fun k => (axis_strictMono (C k)).1.monotone hij,
   fun i j hij => le_of_tendsto_of_tendsto' (h.tendsto_rightX i) (h.tendsto_rightX j)
    fun k => (axis_strictMono (C k)).2.monotone hij⟩

theorem axis_width_ge (i : Fin (n + 1)) :
    2 * gateDistLowerBound n ε ≤ D.rightX i - D.leftX i :=
  ge_of_tendsto' ((h.tendsto_rightX i).sub (h.tendsto_leftX i)) fun k => h.seq.axis_width_ge k i

theorem axis_bounds (i : Fin (n + 1)) :
    0 ≤ D.leftX i ∧ D.leftX i < D.rightX i ∧ D.rightX i ≤ 1 := by
  obtain ⟨hl, hr⟩ := h.axis_mono
  exact ⟨h.axis_terminals.1.symm.trans_le (hl (Fin.zero_le i)),
    sub_pos.mp ((mul_pos zero_lt_two h.seq.lowerBound_pos).trans_le (h.axis_width_ge i)),
    (hr (Fin.le_last i)).trans_eq h.axis_terminals.2⟩

variable (j : Fin n)

theorem straddle_weak : 0 ≤ y (D.pos (.gate j upper)) ∧ y (D.pos (.gate j lower)) ≤ 0 :=
  ⟨ge_of_tendsto' (h.tendsto_pos_y _) fun k => ((C k).straddle j).1.le,
   le_of_tendsto' (h.tendsto_pos_y _) fun k => ((C k).straddle j).2.le⟩

theorem tendsto_gateX : Tendsto (fun k => gateX (C k) j) atTop (𝓝 (D.gateX j)) :=
  h.tendsto_contact_x j.castSucc.succ

theorem gateX_mem :
    D.gateX j ∈ Icc (gateDistLowerBound n ε ^ 2) (1 - gateDistLowerBound n ε ^ 2) :=
  isClosed_Icc.mem_of_tendsto (h.tendsto_gateX j) (.of_forall fun k => h.seq.gateX_mem k j)

theorem gateX_interior : D.gateX j ∈ Ioo (0 : ℝ) 1 := by
  have hp := pow_pos h.seq.lowerBound_pos 2
  exact ⟨hp.trans_le (h.gateX_mem j).1, (h.gateX_mem j).2.trans_lt (sub_lt_self _ hp)⟩

theorem tendsto_gateDist (s : Side) :
    Tendsto (fun k => gateDist (C k) j s) atTop (𝓝 (D.gateDist j s)) :=
  (h.tendsto_pos (.gate j s)).dist (h.tendsto_contact j.castSucc.succ)

theorem gateDist_mem (s : Side) :
    D.gateDist j s ∈ Icc (gateDistLowerBound n ε) (1 / (4 * gateDistLowerBound n ε)) :=
  isClosed_Icc.mem_of_tendsto (h.tendsto_gateDist j s)
    (.of_forall fun k => h.seq.gateDist_mem k j s)

theorem gateDist_pos (s : Side) : 0 < D.gateDist j s :=
  h.seq.lowerBound_pos.trans_le (h.gateDist_mem j s).1

theorem gate_product (i : Fin (n + 1)) (hi : i = j.castSucc ∨ i = j.succ) :
    D.gateDist j upper * D.gateDist j lower =
      (D.gateX j - D.leftX i) * (D.rightX i - D.gateX j) := by
  have ht := h.tendsto_gateX j
  exact tendsto_nhds_unique_of_forall
    ((h.tendsto_gateDist j upper).mul (h.tendsto_gateDist j lower))
    ((ht.sub (h.tendsto_leftX i)).mul ((h.tendsto_rightX i).sub ht))
    fun k => MaximalChain.gate_product (C k) i j hi

theorem gateX_between (i : Fin (n + 1)) (hi : i = j.castSucc ∨ i = j.succ) :
    D.leftX i < D.gateX j ∧ D.gateX j < D.rightX i := by
  have hw := fun k => MaximalChain.gateX_between (C k) i j hi
  have hl := le_of_tendsto_of_tendsto' (h.tendsto_leftX i) (h.tendsto_gateX j)
    fun k => (hw k).1.le
  have hr := le_of_tendsto_of_tendsto' (h.tendsto_gateX j) (h.tendsto_rightX i)
    fun k => (hw k).2.le
  have hp := (mul_pos (h.gateDist_pos j upper) (h.gateDist_pos j lower)).trans_eq
    (h.gate_product j i hi)
  exact ⟨sub_pos.mp (pos_of_mul_pos_left hp (sub_nonneg.mpr hr)),
    sub_pos.mp (pos_of_mul_pos_right hp (sub_nonneg.mpr hl))⟩

theorem contact_dist (i : Fin (n + 2)) :
    dist (D.pos (tag i upper)) (D.contact i) + dist (D.contact i) (D.pos (tag i lower)) =
      dist (D.pos (tag i upper)) (D.pos (tag i lower)) := by
  have ha := h.tendsto_pos (tag i upper)
  have hb := h.tendsto_pos (tag i lower)
  have hc := h.tendsto_contact i
  exact tendsto_nhds_unique_of_forall ((ha.dist hc).add (hc.dist hb)) (ha.dist hb)
    fun k => dist_add_dist_of_mem_segment ((C k).contact_mem_G i)

theorem contact_mem_G (i : Fin (n + 2)) : D.contact i ∈ D.G i :=
  (dist_add_dist_eq_iff.mp (h.contact_dist i)).mem_segment

theorem gate_length_ge :
    2 * gateDistLowerBound n ε ≤ dist (D.pos (.gate j upper)) (D.pos (.gate j lower)) := by
  have he := h.contact_dist j.castSucc.succ
  rw [tag_gate, tag_gate, dist_comm (D.contact _)] at he
  rw [two_mul, ← he]
  exact add_le_add (h.gateDist_mem j upper).1 (h.gateDist_mem j lower).1

theorem gate_ne : D.pos (.gate j upper) ≠ D.pos (.gate j lower) :=
  dist_pos.mp ((mul_pos zero_lt_two h.seq.lowerBound_pos).trans_le (h.gate_length_ge j))

theorem contact_mem : D.contact j.castSucc.succ ∈
    openSegment ℝ (D.pos (.gate j upper)) (D.pos (.gate j lower)) := by
  have hm := h.contact_mem_G j.castSucc.succ
  rw [GateData.G, tag_gate, tag_gate] at hm
  exact mem_openSegment_of_ne_left_right (dist_pos.mp (h.gateDist_pos j upper))
    (dist_pos.mp (h.gateDist_pos j lower)) hm

end IsGateLimit
end DelaunayChains.MaximalChain
