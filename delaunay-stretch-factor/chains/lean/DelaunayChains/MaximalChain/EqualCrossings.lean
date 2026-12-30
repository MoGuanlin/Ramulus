module

public import DelaunayChains.MaximalChain.WeakChain

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain.IsWeakChain
open Ladder Side Set

variable {n : ℕ}

section

variable {D : GateData n} {O : Fin (n + 1) → Disk} (h : IsWeakChain D O)
include h

theorem gateX_mono : Monotone D.gateX :=
  h.contacts.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc).monotone

theorem strictMono_contacts (hg : StrictMono D.gateX) :
    StrictMono fun i => x (D.contact i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases n with
  | zero =>
    have hi := Fin.eq_zero i
    subst i
    change x (D.contact 0) < x (D.contact (Fin.last 1))
    rw [h.start, h.finish, h.source, h.sink]
    exact zero_lt_one
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, h.start, h.source]
      exact (h.gateX_interior 0).1
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.succ_last, h.finish, h.sink]
        exact (h.gateX_interior (Fin.last n)).2
      | cast j => exact hg j.castSucc_lt_succ

theorem contact_eq_of_gateX_eq {i j : Fin n} (hx : D.gateX i = D.gateX j) :
    D.contact i.castSucc.succ = D.contact j.castSucc.succ :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, (h.axis _).trans (h.axis _).symm⟩)

theorem powerDiff_endpoint (j : Fin n) (s : Side) :
    (O j.castSucc).powerDiff (O j.succ) (D.pos (.gate j s)) = 0 := by
  rw [Disk.powerDiff_apply, ((O _).power_eq_zero_iff _).mpr (h.gate_on j s).1,
    ((O _).power_eq_zero_iff _).mpr (h.gate_on j s).2, sub_self]

theorem powerDiff_contact (j : Fin n) :
    (O j.castSucc).powerDiff (O j.succ) (D.contact j.castSucc.succ) = 0 := by
  have hm := mem_image_of_mem ((O j.castSucc).powerDiff (O j.succ)) (h.contact_mem j)
  rwa [image_openSegment, h.powerDiff_endpoint, h.powerDiff_endpoint, openSegment_same,
    mem_singleton_iff] at hm

variable (hc : StrictMono fun i => x (O i).center)
include hc

theorem crossing (j : Fin n) :
    (O j.castSucc).circle ∩ (O j.succ).circle =
      {D.pos (.gate j upper), D.pos (.gate j lower)} :=
  Disk.circle_inter_circle_of_two
    (fun e => (hc j.castSucc_lt_succ).ne (congrArg (fun A : Disk => x A.center) e))
    (h.isChord _ j (Or.inl rfl)).ne (h.gate_on j upper) (h.gate_on j lower)

theorem exit_side (j : Fin n) (s : Side) {p : Pt} (hp : p ∈ (O j.castSucc).circle)
    (hs : 0 ≤ s.height p)
    (ho : (O j.castSucc).arcPos s p ≤ (O j.castSucc).arcPos s (D.pos (.gate j s))) :
    (O j.castSucc).powerDiff (O j.succ) p ≤ 0 ∧
      ((O j.castSucc).powerDiff (O j.succ) p = 0 → p = D.pos (.gate j s)) := by
  let A := O j.castSucc
  let B := O j.succ
  have unique (q) (hq : q ∈ A.circle ∩ B.circle) (hy : 0 ≤ s.height q) :
      q = D.pos (.gate j s) := by
    rw [h.crossing hc j, mem_insert_iff, mem_singleton_iff] at hq
    cases s
    · exact hq.resolve_right fun e =>
        (h.straddle j).2.not_ge (e ▸ hy : 0 ≤ y (D.pos (.gate j lower)))
    · exact hq.resolve_left fun e => (h.straddle j).1.not_ge (e ▸ neg_nonneg.mp hy)
  have hw := h.axis_width j.castSucc
  have ch := h.isChord _ j (Or.inl rfl)
  have hin : D.contact j.castSucc.succ ∈ A.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall ch.upper_on)
      (Metric.sphere_subset_closedBall ch.lower_on) ch.ne (h.contact_mem j)
  obtain ⟨yl, xl⟩ := (A.axis_ends s hw (h.axis _) hin).1
  have hl : 0 ≤ B.power (A.arcPoint s (-A.arcHalfAngle s)) := by
    have he := A.powerDiff_sub_of_y_eq B (yl.trans (h.axis j.castSucc.succ).symm)
    rw [h.powerDiff_contact, sub_zero, Disk.powerDiff_apply,
      (A.power_eq_zero_iff _).mpr (A.arcPoint_mem_circle _ _)] at he
    exact (sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg
      (mul_pos zero_lt_two (sub_pos.mpr (hc j.castSucc_lt_succ))) (sub_neg.mpr xl)))).le
  have eq (hf : 0 ≤ A.powerDiff B p) : p = D.pos (.gate j s) := by
    rw [Disk.powerDiff_apply, (A.power_eq_zero_iff _).mpr hp, sub_nonneg] at hf
    have ht := (A.arcPos_mem_iff s hw hp).mpr hs
    have hm := A.arcPos_mem_of_power s hw unique ht (by rwa [A.arcPoint_arcPos s hp])
      (A.arcPoint_mem_circle s _) ((s.height_eq_zero_iff _).mpr yl).ge hl
    have ha := (A.arcHalfAngle_spec s hw).1
    rw [A.arcPos_arcPoint s ⟨neg_lt_neg ha.2, (neg_nonpos.mpr ha.1.le).trans Real.pi_pos.le⟩,
      uIcc_of_ge ht.1] at hm
    exact A.arcPos_injOn s hp (h.gate_on j s).1 (ho.antisymm hm.2)
  exact ⟨le_of_not_gt fun he => he.ne' (by rw [eq he.le, h.powerDiff_endpoint]),
    fun he => eq he.ge⟩

end

variable {D : GateData (n + 1)} {O : Fin (n + 2) → Disk} (h : IsWeakChain D O)
  (hc : StrictMono fun i => x (O i).center) (j : Fin n) (hx : D.gateX j.castSucc = D.gateX j.succ)
include h hc hx

theorem pos_eq_of_gateX_eq (s : Side) :
    D.pos (.gate j.castSucc s) = D.pos (.gate j.succ s) := by
  let f := (O j.succ.castSucc).powerDiff (O j.succ.succ)
  let v := fun t => f (D.pos (.gate j.castSucc t))
  have side (t : Side) : v t ≤ 0 ∧ (v t = 0 → D.pos (.gate j.castSucc t) =
      D.pos (.gate j.succ t)) := by
    apply h.exit_side hc j.succ t (h.gate_on j.castSucc t).2
    · cases t
      · exact (h.straddle j.castSucc).1.le
      · exact neg_nonneg.mpr (h.straddle j.castSucc).2.le
    · have ho := h.ordered j.castSucc.succ t
      rwa [Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate] at ho
  have hm : (0 : ℝ) ∈ openSegment ℝ (v upper) (v lower) := by
    unfold v
    rw [← image_openSegment]
    exact ⟨_, h.contact_mem j.castSucc, by
      rw [h.contact_eq_of_gateX_eq hx]
      exact h.powerDiff_contact _⟩
  apply (side s).2
  by_cases he : v upper = v lower
  · rw [he, openSegment_same, mem_singleton_iff] at hm
    cases s
    · exact he.trans hm.symm
    · exact hm.symm
  · rw [openSegment_eq_Ioo' he] at hm
    exact (hm.2.not_ge (max_le (side upper).1 (side lower).1)).elim

theorem rung_eq_of_gateX_eq :
    D.weight O (.rung j.castSucc) = D.weight O (.rung j.succ) := by
  simp only [GateData.weight, GateData.g, tag_gate, h.pos_eq_of_gateX_eq hc j hx]

theorem rail_zero_of_gateX_eq (s : Side) : D.rail O j.castSucc.succ s = 0 := by
  rw [h.rail_eq_zero_iff, Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate]
  exact h.pos_eq_of_gateX_eq hc j hx s

end DelaunayChains.MaximalChain.IsWeakChain
