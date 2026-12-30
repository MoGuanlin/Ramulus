module

public import DelaunayStretch.Criticality.DetourVariation
import Mathlib.Data.Finset.Max

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side Set
open scoped InnerProductSpace

variable {n m : ℕ} (C : DiskChain n) {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}

def IsDetourCut (z : Fin (n + 2) → Pt) (i : Fin (n + 2)) : Prop :=
  ∃ t, z i = C.pos (tag i t)

theorem isDetourCut_zero (hz : z ∈ C.gateVisits) : C.IsDetourCut z 0 :=
  ⟨upper, C.visit_zero hz⟩

theorem isDetourCut_last (hz : z ∈ C.gateVisits) : C.IsDetourCut z (Fin.last (n + 1)) :=
  ⟨upper, by rw [tag_last, C.visit_last hz]⟩

theorem isDetourCut_gate_iff (j : Fin n) :
    C.IsDetourCut z j.castSucc.succ ↔ j ∈ C.endpointVisits z := by
  simp only [IsDetourCut, tag_gate, C.mem_endpointVisits]

structure DetourBlock (z : Fin (n + 2) → Pt) (m : ℕ) where
  offset : ℕ
  fits : offset + m ≤ n
  left : C.IsDetourCut z ⟨offset, by omega⟩
  right : C.IsDetourCut z ⟨offset + (m + 1), by omega⟩
  noCut : ∀ j : Fin m, (⟨offset + j.val, by omega⟩ : Fin n) ∉ C.endpointVisits z

namespace DetourBlock

variable {C : DiskChain n} (B : C.DetourBlock z m)

def level (i : Fin (m + 2)) : Fin (n + 2) := ⟨B.offset + i.val, by have := B.fits; omega⟩

def diskIdx (i : Fin (m + 1)) : Fin (n + 1) := ⟨B.offset + i.val, by have := B.fits; omega⟩

def gateIdx (j : Fin m) : Fin n := ⟨B.offset + j.val, by have := B.fits; omega⟩

def visit (i : Fin (m + 2)) : Pt := z (B.level i)

theorem level_castSucc (i : Fin (m + 1)) : B.level i.castSucc = (B.diskIdx i).castSucc := rfl

theorem level_succ (i : Fin (m + 1)) : B.level i.succ = (B.diskIdx i).succ := rfl

theorem diskIdx_castSucc (j : Fin m) : B.diskIdx j.castSucc = (B.gateIdx j).castSucc := rfl

theorem diskIdx_succ (j : Fin m) : B.diskIdx j.succ = (B.gateIdx j).succ := rfl

theorem first_cut : C.IsDetourCut z (B.level 0) := B.left

theorem last_cut : C.IsDetourCut z (B.level (Fin.last (m + 1))) := B.right

theorem first_on : B.visit 0 ∈ (C.disk (B.diskIdx 0)).circle := by
  obtain ⟨t, ht⟩ := B.first_cut
  rw [visit, ht]
  exact C.entrance_on _ t

theorem last_on : B.visit (Fin.last (m + 1)) ∈ (C.disk (B.diskIdx (Fin.last m))).circle := by
  obtain ⟨t, ht⟩ := B.last_cut
  rw [visit, ht]
  exact C.exit_on _ t

theorem interior (hz : z ∈ C.gateVisits) (j : Fin m) :
    B.visit j.castSucc.succ ∈ openSegment ℝ
      (C.pos (.gate (B.gateIdx j) upper)) (C.pos (.gate (B.gateIdx j) lower)) :=
  (C.notMem_endpointVisits_iff hz (B.gateIdx j)).mp (B.noCut j)

include B in
theorem disk_count (hz : z ∈ C.fixedVisits k s) : m + 1 ≤ n := by
  by_contra! h
  have ho : B.offset = 0 := by have := B.fits; omega
  let j : Fin m := ⟨k.val, by omega⟩
  have he : B.gateIdx j = k := Fin.ext (by simp [gateIdx, j, ho])
  apply B.noCut j
  change B.gateIdx j ∈ C.endpointVisits z
  rw [he]
  exact C.fixed_mem_endpointVisits hz

end DetourBlock

theorem exists_detourBlock {a b : Fin (n + 2)} (ha : C.IsDetourCut z a)
    (hb : C.IsDetourCut z b) (hab : a < b) (hgap : ∀ i ∈ Ioo a b, ¬ C.IsDetourCut z i) :
    ∃ (m : ℕ) (B : C.DetourBlock z m), B.level 0 = a ∧ B.level (Fin.last (m + 1)) = b := by
  let m := b.val - a.val - 1
  have he : a.val + (m + 1) = b.val := by omega
  have hr : (⟨a.val + (m + 1), by omega⟩ : Fin (n + 2)) = b := Fin.ext he
  refine ⟨m, ⟨a.val, by omega, ha, hr.symm ▸ hb, ?_⟩, rfl, hr⟩
  intro j hj
  refine hgap _ ?_ ((C.isDetourCut_gate_iff _).mpr hj)
  change a.val < a.val + j.val + 1 ∧ a.val + j.val + 1 < b.val
  omega

theorem detourCut_induction (hz : z ∈ C.gateVisits) {P : Fin (n + 2) → Prop} (h₀ : P 0)
    (step : ∀ {m} (B : C.DetourBlock z m), P (B.level 0) → P (B.level (Fin.last (m + 1))))
    (b : Fin (n + 2)) (hb : C.IsDetourCut z b) : P b := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases h : b = 0
    · exact h.symm ▸ h₀
    let S := Finset.univ.filter fun i => i < b ∧ C.IsDetourCut z i
    have mem (i) : i ∈ S ↔ i < b ∧ C.IsDetourCut z i := by simp [S]
    have hne : S.Nonempty := ⟨0, (mem 0).mpr ⟨lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h),
      C.isDetourCut_zero hz⟩⟩
    obtain ⟨hab, ha⟩ := (mem _).mp (S.max'_mem hne)
    obtain ⟨m, B, hl, hr⟩ := C.exists_detourBlock ha hb hab fun i hi hc =>
      hi.1.not_ge (S.le_max' i ((mem i).mpr ⟨hi.2, hc⟩))
    rw [← hr]
    exact step B (hl.symm ▸ ih _ hab ha)

def visitPrefix (z : Fin (n + 2) → Pt) : Fin (n + 2) → ℝ :=
  Fin.partialSum fun i => dist (z i.castSucc) (z i.succ)

@[simp] theorem visitPrefix_zero (z : Fin (n + 2) → Pt) : visitPrefix z 0 = 0 :=
  Fin.partialSum_zero _

theorem visitPrefix_succ (z : Fin (n + 2) → Pt) (i : Fin (n + 1)) :
    visitPrefix z i.succ = visitPrefix z i.castSucc + dist (z i.castSucc) (z i.succ) :=
  Fin.partialSum_succ _ i

theorem visitPrefix_last (z : Fin (n + 2) → Pt) :
    visitPrefix z (Fin.last (n + 1)) = brokenLength z := by
  rw [visitPrefix, Fin.partialSum, List.take_of_length_le, Fin.sum_ofFn]
  · rfl
  · simp

namespace DetourBlock

variable {C : DiskChain n} (B : C.DetourBlock z m)

theorem visitPrefix_eq_sub (i : Fin (m + 2)) :
    visitPrefix B.visit i = visitPrefix z (B.level i) - visitPrefix z (B.level 0) := by
  induction i using Fin.induction with
  | zero => rw [visitPrefix_zero, sub_self]
  | succ i ih =>
    rw [visitPrefix_succ, ih, B.level_succ, visitPrefix_succ, B.level_castSucc, sub_add_eq_add_sub]
    rfl

theorem step_pos (hz : z ∈ C.gateVisits) (hm : 0 < m) (i : Fin (m + 1)) :
    0 < dist (B.visit i.castSucc) (B.visit i.succ) := by
  cases i using Fin.cases with
  | zero => exact (C.incident_dist_pos hz (B.interior hz ⟨0, hm⟩)).1
  | succ j => exact (C.incident_dist_pos hz (B.interior hz j)).2

theorem strictMono_visitPrefix (hz : z ∈ C.gateVisits) (hm : 0 < m) :
    StrictMono (visitPrefix B.visit) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [visitPrefix_succ]
  exact lt_add_of_pos_right _ (B.step_pos hz hm i)

def direction : Pt := visitDirection B.visit 0

variable (h : C.IsDetourMinimizer k s z)
include h

theorem visitDirection_eq (i : Fin (m + 1)) : visitDirection B.visit i = B.direction := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    exact (h.visitDirection_eq (j := B.gateIdx j) (B.interior h.mem.1 j)).symm.trans ih

theorem forward (j : Fin m) : 0 < ⟪C.normal (B.level j.castSucc.succ), B.direction⟫_ℝ := by
  rw [← B.visitDirection_eq h j.castSucc]
  exact (h.strict_transversality (j := B.gateIdx j) (B.interior h.mem.1 j)).1

theorem visit_sub_first (i : Fin (m + 2)) :
    B.visit i - B.visit 0 = visitPrefix B.visit i • B.direction := by
  induction i using Fin.induction with
  | zero => rw [visitPrefix_zero, zero_smul, sub_self]
  | succ i ih =>
    have hs := dist_smul_visitDirection B.visit i
    rw [B.visitDirection_eq h i] at hs
    rw [visitPrefix_succ, add_smul, ← ih, hs, add_comm (_ - _), sub_add_sub_cancel]

theorem visit_sub (i j : Fin (m + 2)) :
    B.visit j - B.visit i = (visitPrefix B.visit j - visitPrefix B.visit i) • B.direction := by
  rw [sub_smul, ← B.visit_sub_first h, ← B.visit_sub_first h, sub_sub_sub_cancel_right]

theorem dist_eq_sub {i j : Fin (m + 2)} (hij : i ≤ j) :
    dist (B.visit i) (B.visit j) = visitPrefix B.visit j - visitPrefix B.visit i := by
  rcases hij.eq_or_lt with rfl | hlt
  · rw [dist_self, sub_self]
  by_cases hm : 0 < m
  · have hu : ‖B.direction‖ = 1 := norm_visitDirection (B.step_pos h.mem.1 hm 0)
    rw [dist_eq_norm', B.visit_sub h, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (B.strictMono_visitPrefix h.mem.1 hm hlt))]
  · have hi : i = 0 := Fin.ext (show i.val = 0 by omega)
    have hj : j = (0 : Fin (m + 1)).succ := Fin.ext (show j.val = 1 by omega)
    rw [hi, hj, visitPrefix_succ, Fin.castSucc_zero, visitPrefix_zero, zero_add, sub_zero]

theorem brokenLength_eq_dist :
    brokenLength B.visit = dist (B.visit 0) (B.visit (Fin.last (m + 1))) := by
  rw [B.dist_eq_sub h (Fin.zero_le _), visitPrefix_zero, sub_zero, visitPrefix_last]

theorem dist_eq_visitPrefix_sub :
    dist (B.visit 0) (B.visit (Fin.last (m + 1))) =
      visitPrefix z (B.level (Fin.last (m + 1))) - visitPrefix z (B.level 0) := by
  rw [← B.brokenLength_eq_dist h, ← visitPrefix_last, B.visitPrefix_eq_sub]

theorem dist_smul_direction {i j : Fin (m + 2)} (hij : i ≤ j) :
    dist (B.visit i) (B.visit j) • B.direction = B.visit j - B.visit i := by
  rw [B.dist_eq_sub h hij, B.visit_sub h]

theorem visit_ne (hm : 0 < m) {i j : Fin (m + 2)} (hij : i < j) : B.visit i ≠ B.visit j := by
  apply dist_pos.mp
  rw [B.dist_eq_sub h hij.le]
  exact sub_pos.mpr (B.strictMono_visitPrefix h.mem.1 hm hij)

theorem ends_ne (hm : 0 < m) : B.visit 0 ≠ B.visit (Fin.last (m + 1)) :=
  B.visit_ne h hm Fin.last_pos

theorem norm_direction (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1))) :
    ‖B.direction‖ = 1 := by
  apply NormedSpace.norm_normalize
  intro he
  have h₀ : B.direction = 0 := (NormedSpace.normalize_eq_zero_iff _).mpr he
  have hd := B.visit_sub_first h (Fin.last (m + 1))
  rw [h₀, smul_zero] at hd
  exact hne (sub_eq_zero.mp hd).symm

theorem strictMono_dist (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1))) :
    StrictMono fun i => dist (B.visit 0) (B.visit i) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  have hu := B.norm_direction h hne
  rw [← B.visitDirection_eq h i, visitDirection, NormedSpace.norm_normalize_eq_one_iff,
    sub_ne_zero] at hu
  rw [B.dist_eq_sub h (Fin.zero_le _), B.dist_eq_sub h (Fin.zero_le _), visitPrefix_succ]
  rw [sub_lt_sub_iff_right]
  exact lt_add_of_pos_right _ (dist_pos.mpr hu.symm)

end DetourBlock

theorem side_eq_and_rail_eq_zero (i : Fin (n + 1)) {a b : Side}
    (he : C.pos (tag i.castSucc a) = C.pos (tag i.succ b)) :
    a = b ∧ C.rail i a = 0 := by
  have hne := C.ne_axis_of_mem_consecutive_gates i
    ⟨C.tag_mem_G _ a, he.symm ▸ C.tag_mem_G _ b⟩
  have ha := C.tag_height_nonneg i.castSucc a
  have hb := C.tag_height_nonneg i.succ b
  rw [← he] at hb
  have hab : a = b := by
    cases a <;> cases b
    · rfl
    · exact (hne (le_antisymm (neg_nonneg.mp hb) ha)).elim
    · exact (hne (le_antisymm (neg_nonneg.mp ha) hb)).elim
    · rfl
  subst b
  exact ⟨rfl, (C.rail_eq_zero_iff i a).mpr he⟩

theorem DetourBlock.zero_rail {C : DiskChain n} (B : C.DetourBlock z m)
    (h : C.IsDetourMinimizer k s z) (he : B.visit 0 = B.visit (Fin.last (m + 1))) :
    m = 0 ∧ ∃ t, B.visit 0 = C.pos (tag (B.level 0) t) ∧
      B.visit (Fin.last (m + 1)) = C.pos (tag (B.level (Fin.last (m + 1))) t) ∧
      C.rail (B.diskIdx 0) t = 0 := by
  have hm : m = 0 := Nat.eq_zero_of_not_pos fun hp => B.ends_ne h hp he
  subst m
  obtain ⟨a, ha⟩ := B.first_cut
  obtain ⟨b, hb⟩ := B.last_cut
  obtain ⟨rfl, hr⟩ := C.side_eq_and_rail_eq_zero (B.diskIdx 0) (a := a) (b := b)
    (ha.symm.trans (he.trans hb))
  exact ⟨rfl, a, ha, hb, hr⟩

end DelaunayStretch.DiskChain
