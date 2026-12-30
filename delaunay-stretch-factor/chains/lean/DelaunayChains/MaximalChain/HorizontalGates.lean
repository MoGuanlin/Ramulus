module

public import DelaunayChains.MaximalChain.GateLimits
public import DelaunayChains.MaximalChain.TransverseSegments

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

variable {n : ℕ}

namespace GateData

variable (D : GateData n) (j : Fin n)

def Horizontal : Prop := y (D.pos (.gate j upper)) = y (D.pos (.gate j lower))

def A : ℝ := min (x (D.pos (.gate j upper))) (x (D.pos (.gate j lower)))

def B : ℝ := max (x (D.pos (.gate j upper))) (x (D.pos (.gate j lower)))

structure OrderedEndpointVisits (v : Fin (n + 2) → Pt) : Prop where
  mem : ∀ i, v i ∈ D.G i
  axis : ∀ i, y (v i) = 0
  mono : Monotone fun i => x (v i)
  endpoint : ∃ (j : Fin n) (s : Side), v j.castSucc.succ = D.pos (.gate j s)

theorem exists_mixed_pair (hh : ∃ j, D.Horizontal j) (hn : ∃ j, ¬D.Horizontal j) :
    ∃ i j : Fin n, i.succ = j.castSucc ∧
      ((¬D.Horizontal i ∧ D.Horizontal j) ∨ (D.Horizontal i ∧ ¬D.Horizontal j)) := by
  obtain ⟨i, hi⟩ := hh
  obtain ⟨j, hj⟩ := hn
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_contra h
    have step (k : Fin n) : D.Horizontal k.castSucc ↔ D.Horizontal k.succ := by
      constructor
      · intro ha
        by_contra hb
        exact h ⟨_, _, Fin.succ_castSucc k, Or.inr ⟨ha, hb⟩⟩
      · intro hb
        by_contra ha
        exact h ⟨_, _, Fin.succ_castSucc k, Or.inl ⟨ha, hb⟩⟩
    have same (k : Fin (n + 1)) : D.Horizontal 0 ↔ D.Horizontal k := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih => exact ih.trans (step k)
    exact hj ((same j).mp ((same i).mpr hi))

end GateData

private def axisMap : ℝ →ᵃ[ℝ] Pt := AffineMap.lineMap 0 !₂[1, 0]

private theorem axisMap_apply (r : ℝ) : axisMap r = !₂[r, 0] := by
  rw [axisMap, AffineMap.lineMap_apply_module']
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp

private theorem axisMap_x {p : Pt} (hp : y p = 0) : axisMap (x p) = p := by
  rw [axisMap_apply]
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, hp.symm⟩)

private theorem mem_axisMap_image (p : Pt) (s : Set ℝ) :
    p ∈ axisMap '' s ↔ y p = 0 ∧ x p ∈ s := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [axisMap_apply]
    exact ⟨rfl, hr⟩
  · exact fun ⟨hy, hx⟩ => ⟨_, hx, axisMap_x hy⟩

private theorem adjacent_openSegments_disjoint (C : DiskChain n) {i j : Fin n}
    (hij : i.succ = j.castSucc) {p : Pt}
    (hi : p ∈ openSegment ℝ (C.pos (.gate i upper)) (C.pos (.gate i lower)))
    (hj : p ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower))) : False := by
  have hneg := (neighboring_gates C j).1.2
  rw [← hij, Fin.castSucc_succ, tag_gate, tag_gate] at hneg
  have hm : p ∈ C.G j.castSucc.succ := by
    rw [DiskChain.G, tag_gate, tag_gate]
    exact openSegment_subset_segment ℝ _ _ hj
  exact (hneg p hi).ne (gateSide_zero C j hm)

namespace IsGateLimit

variable {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} (h : IsGateLimit C ε D)
include h

theorem gateX_mono : Monotone D.gateX :=
  fun _ _ hij => h.contacts (Fin.strictMono_succ.monotone (Fin.strictMono_castSucc.monotone hij))

theorem orderedEndpointVisits_length {v : Fin (n + 2) → Pt} (hv : D.OrderedEndpointVisits v) :
    stripLength 0 (Fin.last (n + 1)) v = 1 := by
  have hu : v 0 = 0 := by simpa [GateData.G, h.source] using hv.mem 0
  have hw : v (Fin.last (n + 1)) = !₂[1, 0] := by
    simpa [GateData.G, h.sink] using hv.mem (Fin.last (n + 1))
  rw [stripLength_axis hv.axis hv.mono (Fin.zero_le _), hu, hw]
  exact sub_zero (1 : ℝ)

variable (j : Fin n)

theorem horizontal_heights (hj : D.Horizontal j) :
    y (D.pos (.gate j upper)) = 0 ∧ y (D.pos (.gate j lower)) = 0 := by
  obtain ⟨hu, hl⟩ := h.straddle_weak j
  unfold GateData.Horizontal at hj
  exact ⟨(hj.trans_le hl).antisymm hu, hl.antisymm (hu.trans_eq hj)⟩

theorem straddle_of_not_horizontal (hj : ¬D.Horizontal j) :
    0 < y (D.pos (.gate j upper)) ∧ y (D.pos (.gate j lower)) < 0 := by
  obtain ⟨hu, hl⟩ := h.straddle_weak j
  have hy := lt_of_le_of_ne (hl.trans hu) (Ne.symm hj)
  have hm : (0 : ℝ) ∈ openSegment ℝ (y (D.pos (.gate j lower))) (y (D.pos (.gate j upper))) := by
    rw [openSegment_symm]
    obtain ⟨a, b, ha, hb, hab, he⟩ := h.contact_mem j
    exact ⟨a, b, ha, hb, hab, (congrArg y he).trans (h.axis _)⟩
  rw [openSegment_eq_Ioo hy] at hm
  exact ⟨hm.2, hm.1⟩

variable (hj : D.Horizontal j)
include hj

theorem horizontal_x_ne : x (D.pos (.gate j upper)) ≠ x (D.pos (.gate j lower)) :=
  fun he => h.gate_ne j (PiLp.ext (Fin.forall_fin_two.mpr ⟨he, hj⟩))

theorem horizontal_endpoints :
    (∃ s, D.pos (.gate j s) = !₂[D.A j, 0]) ∧ (∃ s, D.pos (.gate j s) = !₂[D.B j, 0]) := by
  obtain ⟨hu, hl⟩ := h.horizontal_heights j hj
  have eu := (axisMap_x hu).symm
  have el := (axisMap_x hl).symm
  rw [axisMap_apply] at eu el
  unfold GateData.A GateData.B
  rcases le_total (x (D.pos (.gate j upper))) (x (D.pos (.gate j lower))) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨⟨upper, eu⟩, ⟨lower, el⟩⟩
  · rw [min_eq_right hle, max_eq_left hle]
    exact ⟨⟨lower, el⟩, ⟨upper, eu⟩⟩

theorem horizontal_mem_G_iff (p : Pt) :
    p ∈ D.G j.castSucc.succ ↔ y p = 0 ∧ x p ∈ Icc (D.A j) (D.B j) := by
  obtain ⟨hu, hl⟩ := h.horizontal_heights j hj
  rw [GateData.G, tag_gate, tag_gate, ← axisMap_x hu, ← axisMap_x hl, ← image_segment,
    segment_eq_Icc', mem_axisMap_image, GateData.A, GateData.B]

theorem horizontal_mem_openSegment_iff (p : Pt) :
    p ∈ openSegment ℝ (D.pos (.gate j upper)) (D.pos (.gate j lower)) ↔
      y p = 0 ∧ x p ∈ Ioo (D.A j) (D.B j) := by
  obtain ⟨hu, hl⟩ := h.horizontal_heights j hj
  rw [← axisMap_x hu, ← axisMap_x hl, ← image_openSegment,
    openSegment_eq_Ioo' (h.horizontal_x_ne j hj), mem_axisMap_image, GateData.A, GateData.B]

theorem horizontal_gateX_mem : D.gateX j ∈ Ioo (D.A j) (D.B j) :=
  ((h.horizontal_mem_openSegment_iff j hj _).mp (h.contact_mem j)).2

omit hj
variable {i j : Fin n}

theorem gateX_notMem_of_mixed (hadj : i.succ = j.castSucc ∨ j.succ = i.castSucc)
    (hi : ¬D.Horizontal i) (hj : D.Horizontal j) : D.gateX i ∉ Ioo (D.A j) (D.B j) := by
  intro hx
  have hp := (h.horizontal_mem_openSegment_iff j hj _).mpr ⟨h.axis i.castSucc.succ, hx⟩
  have hdet : planarDet (D.pos (.gate i lower) - D.pos (.gate i upper))
      (D.pos (.gate j lower) - D.pos (.gate j upper)) ≠ 0 := by
    have hy : y (D.pos (.gate j lower) - D.pos (.gate j upper)) = 0 := sub_eq_zero.mpr (Eq.symm hj)
    rw [planarDet, hy, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hi))
      (sub_ne_zero.mpr (h.horizontal_x_ne j hj).symm))
  obtain ⟨k, p, hpi, hpj⟩ := (eventually_openSegment_inter
    (h.tendsto_pos _) (h.tendsto_pos _) (h.tendsto_pos _) (h.tendsto_pos _)
    hdet (h.contact_mem i) hp).exists
  rcases hadj with hij | hji
  · exact adjacent_openSegments_disjoint (C k) hij hpi hpj
  · exact adjacent_openSegments_disjoint (C k) hji hpj hpi

theorem gateX_le_A (hij : i.succ = j.castSucc) (hi : ¬D.Horizontal i) (hj : D.Horizontal j) :
    D.gateX i ≤ D.A j := by
  have hle := h.gateX_mono (Fin.succ_le_castSucc_iff.mp hij.le).le
  exact le_of_not_gt fun hx => h.gateX_notMem_of_mixed (Or.inl hij) hi hj
    ⟨hx, hle.trans_lt (h.horizontal_gateX_mem j hj).2⟩

theorem B_le_gateX (hij : i.succ = j.castSucc) (hi : D.Horizontal i) (hj : ¬D.Horizontal j) :
    D.B i ≤ D.gateX j := by
  have hle := h.gateX_mono (Fin.succ_le_castSucc_iff.mp hij.le).le
  exact le_of_not_gt fun hx => h.gateX_notMem_of_mixed (Or.inr hij) hj hi
    ⟨(h.horizontal_gateX_mem i hi).1.trans_le hle, hx⟩

theorem orderedEndpointVisits_update {s : Side} {r : ℝ} (hs : D.pos (.gate j s) = !₂[r, 0])
    (hl : x (D.contact j.castSucc.castSucc) ≤ r) (hr : r ≤ x (D.contact j.succ.succ)) :
    D.OrderedEndpointVisits (Function.update D.contact j.castSucc.succ (D.pos (.gate j s))) := by
  refine ⟨?_, ?_, ?_, j, s, Function.update_self ..⟩
  · intro k
    by_cases hk : k = j.castSucc.succ
    · subst k
      rw [Function.update_self, GateData.G, tag_gate, tag_gate]
      cases s
      · exact left_mem_segment ..
      · exact right_mem_segment ..
    rw [Function.update_of_ne hk]
    exact h.contact_mem_G k
  · intro k
    by_cases hk : k = j.castSucc.succ
    · subst k
      rw [Function.update_self, hs]
      rfl
    rw [Function.update_of_ne hk]
    exact h.axis k
  · intro k l hkl
    rcases hkl.eq_or_lt with rfl | hkl
    · exact le_rfl
    dsimp only
    by_cases hk : k = j.castSucc.succ
    · subst k
      rw [Function.update_self, Function.update_of_ne hkl.ne', hs]
      rw [← Fin.castSucc_succ] at hkl
      exact hr.trans (h.contacts (Fin.castSucc_lt_iff_succ_le.mp hkl))
    rw [Function.update_of_ne hk]
    by_cases he : l = j.castSucc.succ
    · subst l
      rw [Function.update_self, hs]
      exact (h.contacts (Fin.le_castSucc_iff.mpr hkl)).trans hl
    rw [Function.update_of_ne he]
    exact h.contacts hkl.le

theorem exists_mixed_visits (hh : ∃ j, D.Horizontal j) (hn : ∃ j, ¬D.Horizontal j) :
    ∃ j : Fin n, D.Horizontal j ∧ ∃ s : Side,
      D.OrderedEndpointVisits (Function.update D.contact j.castSucc.succ (D.pos (.gate j s))) := by
  obtain ⟨i, j, hij, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ := D.exists_mixed_pair hh hn
  · obtain ⟨s, hs⟩ := (h.horizontal_endpoints j hj).1
    refine ⟨j, hj, s, h.orderedEndpointVisits_update hs ?_ ?_⟩
    · rw [← hij, Fin.castSucc_succ]
      exact h.gateX_le_A hij hi hj
    · exact (h.horizontal_gateX_mem j hj).1.le.trans
        (h.contacts (Fin.strictMono_succ j.castSucc_lt_succ).le)
  · obtain ⟨s, hs⟩ := (h.horizontal_endpoints i hi).2
    refine ⟨i, hi, s, h.orderedEndpointVisits_update hs ?_ ?_⟩
    · exact (h.contacts i.castSucc.castSucc_lt_succ.le).trans (h.horizontal_gateX_mem i hi).2.le
    · rw [hij]
      exact h.B_le_gateX hij hi hj

end IsGateLimit
end DelaunayChains.MaximalChain
