module

public import DelaunayChains.MaximalChain.DiskLimits

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ} {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n}

namespace IsGateLimit

variable (h : IsGateLimit C ε D) (i : Fin (n + 1))
include h

theorem tendsto_axisLeft :
    Tendsto (fun k => axisLeft ((C k).disk i)) atTop (𝓝 (!₂[D.leftX i, 0] : Pt)) :=
  tendsto_pt (h.tendsto_leftX i)
    (tendsto_const_nhds.congr fun k => (axis_ends_spec (C k) i).1.1.symm)

theorem tendsto_axisRight :
    Tendsto (fun k => axisRight ((C k).disk i)) atTop (𝓝 (!₂[D.rightX i, 0] : Pt)) :=
  tendsto_pt (h.tendsto_rightX i)
    (tendsto_const_nhds.congr fun k => (axis_ends_spec (C k) i).2.1.symm)

end IsGateLimit

namespace IsDiskLimit

variable {O : Fin (n + 1) → Disk} (h : IsDiskLimit C ε D O) (i : Fin (n + 1))
include h

theorem mem_circle_of_tendsto {p : ℕ → Pt} {q : Pt} (hp : Tendsto p atTop (𝓝 q))
    (hon : ∀ k, p k ∈ ((C k).disk i).circle) : q ∈ (O i).circle :=
  ((O i).mem_circle q).mpr <| tendsto_nhds_unique_of_forall
    (hp.dist (h.tendsto_center i)) (h.tendsto_radius i)
    fun k => (((C k).disk i).mem_circle _).mp (hon k)

theorem source_on : D.pos .source ∈ (O 0).circle :=
  h.mem_circle_of_tendsto 0 (h.tendsto_pos .source) fun k => (C k).source_on

theorem sink_on : D.pos .sink ∈ (O (Fin.last n)).circle :=
  h.mem_circle_of_tendsto _ (h.tendsto_pos .sink) fun k => (C k).sink_on

theorem gate_on_incident (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    D.pos (.gate j s) ∈ (O i).circle :=
  h.mem_circle_of_tendsto i (h.tendsto_pos _) fun k => MaximalChain.gate_on_incident (C k) i j hi s

theorem gate_on (j : Fin n) (s : Side) :
    D.pos (.gate j s) ∈ (O j.castSucc).circle ∩ (O j.succ).circle :=
  ⟨h.gate_on_incident _ j (Or.inl rfl) s, h.gate_on_incident _ j (Or.inr rfl) s⟩

theorem gate_contact_interior (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) :
    D.contact j.castSucc.succ ∈ (O i).openDisk :=
  openSegment_subset_ball_of_ne
    (Metric.sphere_subset_closedBall (h.gate_on_incident i j hi upper))
    (Metric.sphere_subset_closedBall (h.gate_on_incident i j hi lower))
    (h.gate_ne j) (h.contact_mem j)

theorem entrance_on (s : Side) : D.pos (tag i.castSucc s) ∈ (O i).circle :=
  h.mem_circle_of_tendsto i (h.tendsto_pos _) fun k => (C k).entrance_on i s

theorem exit_on (s : Side) : D.pos (tag i.succ s) ∈ (O i).circle :=
  h.mem_circle_of_tendsto i (h.tendsto_pos _) fun k => (C k).exit_on i s

theorem axis_ends :
    axisLeft (O i) = !₂[D.leftX i, 0] ∧ axisRight (O i) = !₂[D.rightX i, 0] :=
  axis_ends_of_chord _
    (h.mem_circle_of_tendsto i (h.tendsto_axisLeft i) fun _ => axisLeft_on _)
    (h.mem_circle_of_tendsto i (h.tendsto_axisRight i) fun _ => axisRight_on _)
    rfl rfl (h.axis_bounds i).2.1

theorem terminal_ends :
    axisLeft (O 0) = D.pos .source ∧ axisRight (O (Fin.last n)) = D.pos .sink := by
  rw [(h.axis_ends 0).1, (h.axis_ends (Fin.last n)).2]
  exact ⟨tendsto_nhds_unique_of_forall (h.tendsto_axisLeft 0) (h.tendsto_pos .source)
      fun k => (MaximalChain.axis_terminals (C k)).1,
    tendsto_nhds_unique_of_forall (h.tendsto_axisRight _) (h.tendsto_pos .sink)
      fun k => (MaximalChain.axis_terminals (C k)).2⟩

end IsDiskLimit
end DelaunayChains.MaximalChain
