module

public import DelaunayStretch.Shape.BudgetRecords

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder

variable {m n r : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))}
  {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}

namespace DetourBlock

variable (B : C.DetourBlock z r)

def retainedMarks (marks : Finset (Fin (n + 1))) : Finset (Fin (r + 1)) :=
  Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ Fin.last r ∧ B.diskIdx i ∈ marks

@[simp] theorem mem_retainedMarks {i : Fin (r + 1)} :
    i ∈ B.retainedMarks marks ↔ i ≠ 0 ∧ i ≠ Fin.last r ∧ B.diskIdx i ∈ marks := by
  simp only [retainedMarks, Finset.mem_filter, Finset.mem_univ, true_and]

theorem strictMono_diskIdx : StrictMono B.diskIdx := by
  intro i j hij
  exact Nat.add_lt_add_left hij B.offset

theorem card_retainedMarks_le (marks : Finset (Fin (n + 1))) :
    (B.retainedMarks marks).card ≤ marks.card := by
  refine Finset.card_le_card_of_injOn B.diskIdx ?_ B.strictMono_diskIdx.injective.injOn
  intro i hi
  exact (B.mem_retainedMarks.mp hi).2.2

def budgetIdx (i : Fin (r + 1)) : Fin (n + 1) :=
  if i = 0 then 0 else if i = Fin.last r then Fin.last n else B.diskIdx i

theorem strictMono_budgetIdx : StrictMono B.budgetIdx := by
  intro i j hij
  have hi : i ≠ Fin.last r := (hij.trans_le (Fin.le_last j)).ne
  have hj : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
  simp only [budgetIdx, ite_eq_right hi, ite_eq_right hj]
  refine lt_of_le_of_lt ?_ ((B.strictMono_diskIdx hij).trans_le ?_)
  · split
    · exact Fin.zero_le _
    · exact le_rfl
  · split
    · exact Fin.le_last _
    · exact le_rfl

theorem budgetIdx_mem_iff (ha : C.Admissible m marks) (i : Fin (r + 1)) :
    B.budgetIdx i ∈ marks ↔ i ∈ B.retainedMarks marks := by
  rw [budgetIdx, B.mem_retainedMarks]
  split_ifs with h₀ h₁
  · simp [h₀, ha.first_ordinary]
  · simp [h₁, ha.last_ordinary]
  · rw [and_iff_right h₀, and_iff_right h₁]

theorem card_compl_retainedMarks_le (ha : C.Admissible m marks) :
    (B.retainedMarks marks)ᶜ.card ≤ marksᶜ.card := by
  refine Finset.card_le_card_of_injOn B.budgetIdx ?_ B.strictMono_budgetIdx.injective.injOn
  intro i hi
  exact Finset.mem_compl.mpr (mt (B.budgetIdx_mem_iff ha i).mp (Finset.mem_compl.mp hi))

variable (h : C.IsDetourMinimizer k s z) (hne : B.visit 0 ≠ B.visit (Fin.last (r + 1)))

theorem chain_h (j : Fin r) :
    (B.chain h hne).h j.castSucc.succ = C.h (B.gateIdx j).castSucc.succ := by
  rw [DiskChain.h, DiskChain.h, B.chain_g]

theorem chain_normal (j : Fin r) :
    (B.chain h hne).normal j.castSucc.succ =
      (B.align h hne).linearIsometryEquiv (C.normal (B.gateIdx j).castSucc.succ) := by
  rw [← smul_right_inj ((B.chain h hne).center_dist_pos j).ne',
    ← (B.chain h hne).center_sub_eq_dist_smul_normal]
  simp only [B.chain_disk, alignedDisk, B.diskIdx_succ, B.diskIdx_castSucc, Disk.map,
    AffineIsometryEquiv.dist_map]
  rw [← map_smul, ← C.center_sub_eq_dist_smul_normal]
  exact ((B.align h hne).map_vsub _ _).symm

theorem chain_gate_data {l : Fin (r + 2)} (hl : l ≠ 0) (hr : l ≠ Fin.last (r + 1)) :
    (B.chain h hne).h l = C.h (B.level l) ∧
    (B.chain h hne).normal l = (B.align h hne).linearIsometryEquiv (C.normal (B.level l)) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (i.succ_ne_last_iff.mp hr)
  exact ⟨B.chain_h h hne j, B.chain_normal h hne j⟩

theorem chain_eligible_iff {i : Fin (r + 1)} (h₀ : i ≠ 0) (h₁ : i ≠ Fin.last r) :
    (B.chain h hne).Eligible i ↔ C.Eligible (B.diskIdx i) := by
  obtain ⟨ha, hu⟩ := B.chain_gate_data h hne (Fin.castSucc_ne_zero_iff.mpr h₀) i.castSucc_ne_last
  obtain ⟨hb, hv⟩ := B.chain_gate_data h hne i.succ_ne_zero (i.succ_ne_last_iff.mpr h₁)
  have hl := B.strictMono_diskIdx ((Fin.zero_le i).lt_of_ne h₀.symm)
  have hr := B.strictMono_diskIdx ((Fin.le_last i).lt_of_ne h₁)
  have hleft := ((Fin.zero_le _).trans_lt hl).ne'
  have hright := (hr.trans_le (Fin.le_last _)).ne
  rw [Eligible, Eligible, and_iff_right h₀, and_iff_right h₁,
    and_iff_right hleft, and_iff_right hright, ha, hb, hu, hv,
    B.level_castSucc, B.level_succ, (B.align h hne).linearIsometryEquiv.injective.eq_iff]

theorem chain_admissible (ha : C.Admissible m marks) :
    (B.chain h hne).Admissible m (B.retainedMarks marks) := by
  refine ⟨?_, (B.card_compl_retainedMarks_le ha).trans ha.ordinary,
    (B.card_retainedMarks_le marks).trans ha.marked⟩
  intro i hi
  obtain ⟨h₀, h₁, hm⟩ := B.mem_retainedMarks.mp hi
  exact (B.chain_eligible_iff h hne h₀ h₁).mpr (ha.eligible _ hm)

end DetourBlock

theorem IsDetourMinimizer.blockBound_of_admissible (h : C.IsDetourMinimizer k s z)
    (ha : C.Admissible m marks) : h.BlockBound (cappedBudget m n) := by
  intro r B hne
  exact (B.chain_admissible h hne ha).P_le_cappedBudget_mul_L (B.disk_count h.mem)

namespace Admissible

variable (ha : C.Admissible m marks)
include ha

theorem exists_detour_walk (hz : z ∈ C.gateVisits)
    (hk : z k.castSucc.succ = C.pos (.gate k s)) :
    ∃ p : (graph n).Walk (.inl .source) (.inl .sink),
      walkCost (cost C.weight) p ≤ cappedBudget m n * brokenLength z ∧
      Sum.inl (.gate k s) ∈ p.support :=
  C.exists_detour_walk_of_blocks (cappedBudget_nonneg m n) hz hk
    (fun _ h => h.blockBound_of_admissible ha)

theorem detour_inequality (hz : z ∈ C.gateVisits) (hcut : (C.endpointVisits z).Nonempty) :
    C.P ≤ cappedBudget m n * brokenLength z := by
  obtain ⟨j, hj⟩ := hcut
  obtain ⟨t, ht⟩ := C.mem_endpointVisits.mp hj
  obtain ⟨p, hp, _⟩ := ha.exists_detour_walk hz ht
  exact (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p).trans hp

end Admissible
end DelaunayStretch.DiskChain
