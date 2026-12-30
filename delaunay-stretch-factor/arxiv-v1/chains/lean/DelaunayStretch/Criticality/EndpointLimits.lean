module

public import DelaunayStretch.Criticality.RadiusNondegeneracy
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set Side
open scoped Topology

theorem tendsto_axialContact {ι : Type*} {l : Filter ι} {a b : ι → Pt} {u v : Pt}
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) (hne : y u ≠ y v) :
    Tendsto (fun k => axialContact (a k) (b k)) l (𝓝 (axialContact u v)) := by
  have hc := continuousAt_axialContact (t₀ := (u, v)) (a := Prod.fst) (b := Prod.snd)
    continuousAt_fst continuousAt_snd hne
  simpa only [Function.comp_def] using hc.tendsto.comp (ha.prodMk_nhds hb)

namespace DiskChain

variable {n : ℕ} {C : ℕ → DiskChain n} {A : AxialData n} {O : Fin (n + 1) → Disk}
  {p : Tag n → Pt} {φ : ℕ → ℕ}

theorem axialContact_eq (D : DiskChain n) (j : Fin n) :
    axialContact (D.pos (.gate j upper)) (D.pos (.gate j lower)) = D.contact j.castSucc.succ := by
  have he := D.axis_inter_gate j
  rw [G, tag_gate, tag_gate, axis_inter_segment_of_straddle (D.straddle j).1 (D.straddle j).2] at he
  exact singleton_injective he

namespace HasDiskLimits

variable (h : HasDiskLimits C A O)
include h

theorem eventually_mem_closedBall {i : Fin (n + 1)} {q : ℕ → Pt}
    (hon : ∀ k, q k ∈ ((C k).disk i).circle) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, q k ∈ Metric.closedBall (O i).center ((O i).radius + ε) := by
  have ht := (h.tendsto_radius i).add (tendsto_iff_dist_tendsto_zero.mp (h.tendsto_center i))
  rw [add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))] with k hk
  apply Metric.mem_closedBall.mpr
  refine (dist_triangle _ ((C k).disk i).center _).trans ?_
  rw [(((C k).disk i).mem_circle _).mp (hon k)]
  exact hk

theorem exists_pos_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : Tag n → Pt,
      Tendsto (fun k => (C (φ k)).pos) atTop (𝓝 p) := by
  have incident (v : Tag n) : ∃ i, ∀ k, (C k).pos v ∈ ((C k).disk i).circle := by
    cases v with
    | source => exact ⟨0, fun k => (C k).source_on⟩
    | gate j s => exact ⟨j.castSucc, fun k => ((C k).gate_on j s).1⟩
    | sink => exact ⟨Fin.last n, fun k => (C k).sink_on⟩
  choose i hi using incident
  let K (v : Tag n) := Metric.closedBall (O (i v)).center ((O (i v)).radius + 1)
  have hc := isCompact_pi_infinite (s := K) fun _ => isCompact_closedBall _ _
  have hb : ∀ᶠ k in atTop, ∀ v, (C k).pos v ∈ K v :=
    eventually_all.mpr fun v => h.eventually_mem_closedBall (hi v) zero_lt_one
  obtain ⟨p, _, φ, hφ, hp⟩ := hc.tendsto_subseq' (x := fun k => (C k).pos) hb.frequently
  exact ⟨φ, hφ, p, hp⟩

end HasDiskLimits

structure HasEndpointLimits (C : ℕ → DiskChain n) (A : AxialData n)
    (O : Fin (n + 1) → Disk) (p : Tag n → Pt) : Prop extends disks : HasDiskLimits C A O where
  tendsto_positions : Tendsto (fun k => (C k).pos) atTop (𝓝 p)
  straddle : ∀ j, 0 < y (p (.gate j upper)) ∧ y (p (.gate j lower)) < 0

namespace HasEndpointLimits

variable (h : HasEndpointLimits C A O p)
include h

theorem tendsto_pos (v : Tag n) : Tendsto (fun k => (C k).pos v) atTop (𝓝 (p v)) :=
  tendsto_pi_nhds.mp h.tendsto_positions v

theorem source : p .source = 0 :=
  tendsto_nhds_unique_of_forall (h.tendsto_pos _) tendsto_const_nhds fun k =>
    (h.normalized k).source

theorem sink : p .sink = !₂[1, 0] :=
  tendsto_nhds_unique_of_forall (h.tendsto_pos _) tendsto_const_nhds fun k =>
    (h.normalized k).sink

theorem start : (!₂[A.contact 0, 0] : Pt) = p .source :=
  tendsto_nhds_unique_of_forall (h.axial.tendsto_contact _) (h.tendsto_pos _) fun k => (C k).start

theorem finish : (!₂[A.contact (Fin.last (n + 1)), 0] : Pt) = p .sink :=
  tendsto_nhds_unique_of_forall (h.axial.tendsto_contact _) (h.tendsto_pos _) fun k => (C k).finish

theorem entrance_on (i : Fin (n + 1)) (s : Side) : p (tag i.castSucc s) ∈ (O i).circle :=
  h.disks.mem_circle (h.tendsto_pos _) fun k => (C k).entrance_on i s

theorem exit_on (i : Fin (n + 1)) (s : Side) : p (tag i.succ s) ∈ (O i).circle :=
  h.disks.mem_circle (h.tendsto_pos _) fun k => (C k).exit_on i s

theorem tag_height_nonneg (l : Fin (n + 2)) (s : Side) : 0 ≤ s.height (p (tag l s)) :=
  ge_of_tendsto' (s.tendsto_height (h.tendsto_pos _)) fun k => (C k).tag_height_nonneg l s

theorem axialContact_eq (j : Fin n) :
    axialContact (p (.gate j upper)) (p (.gate j lower)) = !₂[A.contact j.castSucc.succ, 0] := by
  obtain ⟨ha, hb⟩ := h.straddle j
  have ht := tendsto_axialContact (h.tendsto_pos (.gate j upper)) (h.tendsto_pos (.gate j lower))
    (hb.trans ha).ne'
  exact tendsto_nhds_unique_of_forall ht (h.axial.tendsto_contact _) fun k => (C k).axialContact_eq j

end HasEndpointLimits
end DiskChain
end DelaunayStretch
