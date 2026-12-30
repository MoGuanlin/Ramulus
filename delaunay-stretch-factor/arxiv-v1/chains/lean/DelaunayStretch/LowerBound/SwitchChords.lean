module

public import DelaunayStretch.LowerBound.BlockProjections
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)
  {s : Side} {p q : Pt}

def restartTail (k : Fin (n + 1)) (s : Side) : Set Pt :=
  {p | ∃ i, restartIndex R k ≤ i ∧ p ∈ arc C n (rightDisk i) s}

theorem restartTail_last (n : ℕ) (s : Side) :
    restartTail C (Fin.last n) s = arc C n (Fin.last _) s := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [restartIndex_last] at hi
    obtain rfl := le_antisymm hi (Fin.le_last i)
    exact hp
  · exact fun hp => ⟨Fin.last _, (restartIndex_last R n).le, hp⟩

theorem mem_restartTail_succ_iff (j : Fin n) :
    p ∈ restartTail C j.succ s ↔ ∃ i, switchIndex R j < i ∧ p ∈ arc C n (rightDisk i) s := by
  have h (i : Fin (wingCount R n)) : restartIndex R j.succ ≤ i ↔ switchIndex R j < i := by
    rw [← Fin.castSucc_le_castSucc_iff, ← switchIndex_succ, Fin.succ_le_castSucc_iff]
  simp only [restartTail, mem_ofPred_eq, h]

theorem restartTail_castSucc (j : Fin n) (s : Side) :
    restartTail C j.castSucc s = cycleRail C j s ∪ restartTail C j.succ s := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    rcases lt_or_ge i (restartIndex R j.succ) with h | h
    · exact Or.inl ⟨i, ⟨hi, h⟩, hp⟩
    · exact Or.inr ⟨i, h, hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
    · exact ⟨i, hi.1, hp⟩
    · exact ⟨i, (restartIndex_strictMono R n j.castSucc_lt_succ).le.trans hi, hp⟩

theorem pos_restart_entrance (k : Fin (n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag (rightDisk (restartIndex R k)).castSucc s) =
      (restartGate R k).endpoint s := by
  rw [rightDisk_castSucc, pos_right, CappedWing.pos_gate, CappedWing.gate_restart]

theorem exists_rightDisk_of_railLabel_le (hn : 0 < n) {i : Fin (wingCount R n)}
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ rightRail C n s)
    (hpq : railLabel C n p ≤ railLabel C n q) :
    ∃ l, i ≤ l ∧ q ∈ arc C n (rightDisk l) s := by
  have earlier {a} (ha : a < rightDisk i) (h : q ∈ arc C n a s) : q = p :=
    dist_le_zero.mp ((dist_le_railLabel_sub_of_lt C hn ha h hp).trans (sub_nonpos.mpr hpq))
  rcases hq with hr | hw
  · have hi : rootIndex _ < rightDisk i := (Fin.natAdd_lt_natAdd_iff _).mpr i.succ_pos
    rw [earlier hi (rootHalf_subset_arc C n s hr)]
    exact ⟨i, le_rfl, hp⟩
  obtain ⟨l, hl⟩ := mem_iUnion.mp hw
  rw [← arc_right C] at hl
  rcases le_or_gt i l with h | h
  · exact ⟨l, h, hl⟩
  rw [earlier (rightDisk_strictMono h) hl]
  exact ⟨i, le_rfl, hp⟩

theorem mem_restartTail_iff (hn : 0 < n) (k : Fin (n + 1)) :
    p ∈ restartTail C k s ↔ p ∈ rightRail C n s ∧
      railLabel C n ((restartGate R k).endpoint s) ≤ railLabel C n p := by
  rw [← pos_restart_entrance C k s]
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨Or.inr (mem_iUnion.mpr ⟨i, arc_right C i s ▸ hp⟩), ?_⟩
    rw [railLabel_tag C hn]
    exact (label_mono C n s (Fin.castSucc_le_castSucc_iff.mpr
      (rightDisk_strictMono.monotone hi))).trans (railLabel_mem_arc C hn hp).1
  · exact fun ⟨hp, ho⟩ =>
      exists_rightDisk_of_railLabel_le C hn (entrance_mem_arc C _ s) hp ho

theorem terminalShort_excess_015 (hn : 0 < n)
    (hp : p ∈ arc C n (Fin.last _) (shortSide n)) :
    let s := shortSide n
    0 ≤ railExcess C n s 0.15 ((restartGate R (Fin.last n)).endpoint s) p := by
  have hz := arcAngle_mem C hp
  have he := railExcess_prefix C hn 0.15 hp
  simp only [markedAngles_terminal, (terminalRailArc_sides R n).1, pos_terminal_entrance] at hz he
  dsimp only
  rw [he]
  exact mul_nonneg ((twoWingChain C n).disk _).radius_pos.le
    (R.terminal_short_prefix_excess_015 (wingTerminalControl_mem C n) hz)

theorem short_terminal_prefix_excess_015 (hn : 2 ≤ n) (j : Fin n)
    (hj : j.succ = Fin.last n) (hp : p ∈ restartTail C j.succ (shortSide j)) :
    let s := shortSide j
    0 < railExcess C n s 0.15 ((restartGate R j.castSucc).endpoint s) p := by
  have hv : j.val + 1 = n := congrArg Fin.val hj
  have hs : shortSide j = shortSide (n + 1) :=
    (shortSide_add_two j).symm.trans (congrArg (fun i => shortSide (i + 1)) hv)
  have hi : j.castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
    Fin.ext (show j.val = n - 1 by omega)
  rw [hj, restartTail_last, hs] at hp
  dsimp only
  rw [hs, hi]
  exact (last_short_terminal_excess C hn hp).1

theorem restartTail_excess_015 (hn : 2 ≤ n) (k : Fin (n + 1))
    (hp : p ∈ restartTail C k (shortSide k)) :
    let s := shortSide k
    0 ≤ railExcess C n s 0.15 ((restartGate R k).endpoint s) p := by
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    cases k using Fin.lastCases with
    | last =>
      rw [restartTail_last] at hp
      exact terminalShort_excess_015 C (by omega) hp
    | cast j =>
      rw [restartTail_castSucc] at hp
      rcases hp with hp | hp
      · exact (cycle_short_prefix_bounds C j hp).1
      cases e : j.succ using Fin.lastCases with
      | last => exact (short_terminal_prefix_excess_015 C hn j e hp).le
      | cast l =>
        rw [e, restartTail_castSucc] at hp
        rcases hp with hp | hp
        · exact (short_long_prefix_excess_015 C j l e hp).le
        have hlt : j.castSucc < l.succ := j.castSucc_lt_succ.trans (e ▸ l.castSucc_lt_succ)
        have hv : j.val + 1 = l.val := congrArg Fin.val e
        have hs : shortSide l.succ = shortSide j := by
          rw [Fin.val_succ, ← hv, shortSide_add_two]
        have ht := ih l.succ hlt
        rw [hs] at ht
        have hg := short_long_prefix_excess_015 C j l e (exit_mem_cycleRail C l (shortSide j))
        dsimp only
        rw [← railExcess_add C n _ _ _ ((restartGate R l.succ).endpoint (shortSide j)) p]
        exact add_nonneg hg.le (ht hp)

theorem switch_tail_excess_015 (hn : 2 ≤ n) (j : Fin n)
    (hp : p ∈ arc C n (rightDisk (switchIndex R j)) (shortSide (j.val + 1)))
    (hq : q ∈ restartTail C j.succ (shortSide (j.val + 1))) :
    0 ≤ railExcess C n (shortSide (j.val + 1)) 0.15 p q := by
  let b := (restartGate R j.succ).endpoint (shortSide (j.val + 1))
  rw [← railExcess_add C n _ _ p b q]
  exact add_nonneg (switch_excess_bounds C (by omega) j hp).2.1
    (restartTail_excess_015 C hn j.succ hq)

theorem switch_start_chord (hn : 2 ≤ n) (j : Fin n)
    (hp : p ∈ arc C n (rightDisk (switchIndex R j)) (shortSide (j.val + 1)))
    (hq : q ∈ rightRail C n (shortSide (j.val + 1)))
    (hpq : railLabel C n p ≤ railLabel C n q) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  have hn' : 0 < n := by omega
  obtain ⟨i, hi, hq'⟩ := exists_rightDisk_of_railLabel_le C hn' hp hq hpq
  rcases hi.eq_or_lt with rfl | hi
  · exact switch_chord C hn' j _ hp hq'
  have ht := (mem_restartTail_succ_iff C j).mpr ⟨i, hi, hq'⟩
  exact chord_of_railExcess_nonneg C hpq (switch_tail_excess_015 C hn j hp ht)

end DelaunayStretch.LowerBound.TwoWingChain
