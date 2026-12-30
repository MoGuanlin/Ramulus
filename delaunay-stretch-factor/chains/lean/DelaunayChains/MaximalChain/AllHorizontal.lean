module

public import DelaunayChains.MaximalChain.HorizontalGates
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Ladder Side Set

variable {n : ℕ}

theorem circle_coordinates (C : DiskChain n) (i : Fin (n + 1)) {p : Pt}
    (hp : p ∈ (C.disk i).circle) :
    (x p - leftX C i) * (x p - rightX C i) + y p ^ 2 = 2 * y (C.disk i).center * y p := by
  rw [← sub_eq_zero, ← power_coordinates C i]
  exact ((C.disk i).power_eq_zero_iff p).mpr hp

theorem circle_x_mem (C : DiskChain n) (i : Fin (n + 1)) {p : Pt}
    (hp : p ∈ (C.disk i).circle) (hy : y (C.disk i).center * y p ≤ 0) :
    x p ∈ Icc (leftX C i) (rightX C i) := by
  apply (sub_mul_sub_nonpos_iff _ (axis_bounds C i).2.1.le).mp
  refine (le_add_of_nonneg_right (sq_nonneg (y p))).trans ?_
  rw [circle_coordinates C i hp, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hy

theorem IsNormalized.exists_gate_abscissa {C : DiskChain n} (h : IsNormalized C) (j : Fin n) :
    ∃ s, x (C.pos (.gate j s)) ∈ Icc (0 : ℝ) 1 := by
  have hside : ∃ s, y (C.disk j.castSucc).center * y (C.pos (.gate j s)) ≤ 0 := by
    rcases le_total (y (C.disk j.castSucc).center) 0 with hy | hy
    · exact ⟨upper, mul_nonpos_of_nonpos_of_nonneg hy (C.straddle j).1.le⟩
    · exact ⟨lower, mul_nonpos_of_nonneg_of_nonpos hy (C.straddle j).2.le⟩
  obtain ⟨s, hs⟩ := hside
  obtain ⟨hl, hr⟩ := h.axis_ends_mem j.castSucc
  exact ⟨s, Icc_subset_Icc hl.1 hr.2 (circle_x_mem C _ (C.gate_on j s).1 hs)⟩

def GateData.rightVisits (D : GateData n) (j : Fin n) (i : Fin (n + 2)) : Pt :=
  if i < j.castSucc.succ then D.contact i else !₂[max (x (D.contact i)) (D.B j), 0]

namespace IsGateLimit

variable {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} (h : IsGateLimit C ε D)
include h

theorem exists_gate_abscissa (j : Fin n) : ∃ s, x (D.pos (.gate j s)) ∈ Icc (0 : ℝ) 1 := by
  have hf : ∃ᶠ k in atTop, ∃ s, x ((C k).pos (.gate j s)) ∈ Icc (0 : ℝ) 1 :=
    (Eventually.of_forall fun k => (h.seq.normalized k).exists_gate_abscissa j).frequently
  obtain ⟨s, hs⟩ := frequently_exists.mp hf
  exact ⟨s, isClosed_Icc.mem_of_frequently_of_tendsto hs (h.tendsto_pos_x _)⟩

theorem A_or_B_mem (j : Fin n) : D.A j ∈ Icc (0 : ℝ) 1 ∨ D.B j ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨s, hs⟩ := h.exists_gate_abscissa j
  unfold GateData.A GateData.B
  rcases le_total (x (D.pos (.gate j upper))) (x (D.pos (.gate j lower))) with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    cases s
    · exact Or.inl hs
    · exact Or.inr hs
  · rw [min_eq_right hab, max_eq_left hab]
    cases s
    · exact Or.inr hs
    · exact Or.inl hs

theorem orderedEndpointVisits_right (hall : ∀ k, D.Horizontal k) (j : Fin n)
    (hmin : ∀ k, D.B j ≤ D.B k) (hb : D.B j ≤ 1) :
    D.OrderedEndpointVisits (D.rightVisits j) := by
  constructor
  · intro i
    rw [GateData.rightVisits]
    split
    · exact h.contact_mem_G i
    next hi =>
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero
        ((Fin.succ_pos _).trans_le (le_of_not_gt hi)).ne'
      cases k using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, h.finish, GateData.G, tag_last, tag_last, h.sink,
          max_eq_left (show D.B j ≤ x !₂[1, 0] from hb)]
        exact left_mem_segment ..
      | cast k =>
        obtain ⟨hl, hr⟩ := h.horizontal_gateX_mem k (hall k)
        exact (h.horizontal_mem_G_iff k (hall k) _).mpr
          ⟨rfl, hl.le.trans (le_max_left ..), max_le hr.le (hmin k)⟩
  · intro i
    rw [GateData.rightVisits]
    split
    · exact h.axis i
    · rfl
  · intro i k hik
    dsimp only [GateData.rightVisits]
    by_cases hk : k < j.castSucc.succ
    · rw [ite_eq_left hk, ite_eq_left (hik.trans_lt hk)]
      exact h.contacts hik
    rw [ite_eq_right hk]
    split
    · exact le_max_of_le_left (h.contacts hik)
    · exact max_le_max (h.contacts hik) le_rfl
  · obtain ⟨s, hs⟩ := (h.horizontal_endpoints j (hall j)).2
    refine ⟨j, s, ?_⟩
    rw [GateData.rightVisits, ite_eq_right (lt_irrefl _), hs]
    change !₂[max (D.gateX j) (D.B j), 0] = _
    rw [max_eq_right (h.horizontal_gateX_mem j (hall j)).2.le]

theorem exists_all_horizontal_visits (hall : ∀ j, D.Horizontal j) :
    ∃ v, D.OrderedEndpointVisits v := by
  let f : Fin n := ⟨0, h.seq.one_le⟩
  by_cases ha : 0 ≤ D.A f
  · obtain ⟨s, hs⟩ := (h.horizontal_endpoints f (hall f)).1
    refine ⟨_, h.orderedEndpointVisits_update hs ?_ ?_⟩
    · change x (D.contact 0) ≤ D.A f
      rw [h.start, h.source]
      exact ha
    · exact (h.horizontal_gateX_mem f (hall f)).1.le.trans
        (h.contacts (Fin.strictMono_succ f.castSucc_lt_succ).le)
  have hb := ((h.A_or_B_mem f).resolve_left fun hm => ha hm.1).2
  have : Nonempty (Fin n) := ⟨f⟩
  obtain ⟨j, hj⟩ := Finite.exists_min D.B
  exact ⟨_, h.orderedEndpointVisits_right hall j hj ((hj f).trans hb)⟩

end IsGateLimit
end DelaunayChains.MaximalChain
