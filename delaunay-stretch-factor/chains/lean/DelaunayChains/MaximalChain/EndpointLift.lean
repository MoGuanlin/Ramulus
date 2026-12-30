module

public import DelaunayChains.MaximalChain.AllHorizontal
import Mathlib.Tactic.Choose
import Mathlib.Topology.Algebra.Affine

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain.IsGateLimit
open AffineMap Filter Topology Ladder Side Set

variable {n : ℕ} {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} (h : IsGateLimit C ε D)
  {v : Fin (n + 2) → Pt}
include h

theorem exists_visits_lift (hv : ∀ i, v i ∈ D.G i) :
    ∃ w : ℕ → Fin (n + 2) → Pt, (∀ k i, w k i ∈ (C k).G i) ∧
      (∀ (j : Fin n) (s : Side), v j.castSucc.succ = D.pos (.gate j s) →
        ∀ k, w k j.castSucc.succ = (C k).pos (.gate j s)) ∧
      Tendsto w atTop (𝓝 v) := by
  have hparam (i : Fin (n + 2)) : ∃ t ∈ Icc (0 : ℝ) 1,
      lineMap (D.pos (tag i upper)) (D.pos (tag i lower)) t = v i := by
    simpa only [GateData.G, segment_eq_image_lineMap, mem_image] using hv i
  choose t ht he using hparam
  let w := fun (k : ℕ) (i : Fin (n + 2)) =>
    lineMap ((C k).pos (tag i upper)) ((C k).pos (tag i lower)) (t i)
  refine ⟨w, fun k i => lineMap_mem_segment ℝ _ _ (ht i), ?_, tendsto_pi_nhds.mpr ?_⟩
  · intro j s hs k
    have hj := (he j.castSucc.succ).trans hs
    dsimp only [w]
    rw [tag_gate, tag_gate] at hj ⊢
    cases s
    · rw [(lineMap_eq_left_iff.mp hj).resolve_left (h.gate_ne j), lineMap_apply_zero]
    · rw [(lineMap_eq_right_iff.mp hj).resolve_left (h.gate_ne j), lineMap_apply_one]
  · intro i
    rw [← he i]
    exact (h.tendsto_pos _).lineMap (h.tendsto_pos _) tendsto_const_nhds

theorem gap_le_endpoint (hv : ∀ i, v i ∈ D.G i) {j : Fin n} {s : Side}
    (hcut : v j.castSucc.succ = D.pos (.gate j s)) :
    R_n n + ε ≤ R_n n * stripLength 0 (Fin.last (n + 1)) v := by
  obtain ⟨w, hw, htag, ht⟩ := h.exists_visits_lift hv
  have hlen := ((continuous_stripLength 0 (Fin.last (n + 1))).tendsto v).comp ht
  exact ge_of_tendsto' (hlen.const_mul (R_n n)) fun k =>
    (h.seq.gap k).trans (P_le_endpoint (hw k) (htag j s hcut k))

theorem not_orderedEndpointVisits (v : Fin (n + 2) → Pt) : ¬D.OrderedEndpointVisits v := by
  intro hv
  obtain ⟨j, s, hs⟩ := hv.endpoint
  have hgap := h.gap_le_endpoint hv.mem hs
  rw [h.orderedEndpointVisits_length hv, mul_one] at hgap
  exact (lt_add_of_pos_right _ h.seq.epsilon_pos).not_ge hgap

theorem exists_visits_of_horizontal (hh : ∃ j, D.Horizontal j) :
    ∃ v, D.OrderedEndpointVisits v := by
  by_cases hall : ∀ j, D.Horizontal j
  · exact h.exists_all_horizontal_visits hall
  obtain ⟨j, -, s, hv⟩ := h.exists_mixed_visits hh (not_forall.mp hall)
  exact ⟨_, hv⟩

theorem not_horizontal (j : Fin n) : ¬D.Horizontal j := by
  intro hj
  obtain ⟨v, hv⟩ := h.exists_visits_of_horizontal ⟨j, hj⟩
  exact h.not_orderedEndpointVisits v hv

theorem straddle (j : Fin n) :
    0 < y (D.pos (.gate j upper)) ∧ y (D.pos (.gate j lower)) < 0 :=
  h.straddle_of_not_horizontal j (h.not_horizontal j)

end DelaunayChains.MaximalChain.IsGateLimit
