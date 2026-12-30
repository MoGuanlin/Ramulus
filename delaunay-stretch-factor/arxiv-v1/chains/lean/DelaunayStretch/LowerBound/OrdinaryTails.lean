module

public import DelaunayStretch.LowerBound.SwitchChords
public import DelaunayStretch.NumericInterface.RailTransverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side Calibration Ladder

theorem Calibration.RailPortion.excess_split (P : RailPortion) (c : P.Cut) (B : ℝ) :
    (P.prefixes c).excess B + (P.suffixes c).excess B = P.excess B := by
  dsimp only [RailPortion.excess, RailPortion.prefixes, RailPortion.suffixes]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, RailArc.excess_split]

namespace LowerBound.TwoWingChain

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)
  {s : Side} {p q : Pt}

theorem ordinary_subarc_excess_060 (hn : 0 < n)
    {i : Fin (wingCount R n + wingCount R n + 1)}
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (ho : railLabel C n p ≤ railLabel C n q)
    (hl : 0.092 ≤ arcAngle C n i s q) (hu : arcAngle C n i s p ≤ 1.10) :
    0 ≤ railExcess C n s 0.60 p q := by
  simpa only [sub_self, zero_mul] using railExcess_ge C hn hp hq ho
    (fun _ hA => (ordinary_projection ⟨hl.trans hA.1, hA.2.trans hu⟩).le)

theorem terminalShort_excess_060 (hn : 0 < n)
    (hp : p ∈ arc C n (Fin.last _) (shortSide n)) :
    let s := shortSide n
    0 ≤ railExcess C n s 0.60 ((restartGate R (Fin.last n)).endpoint s) p := by
  have ha := entrance_mem_arc C (Fin.last _) (shortSide n) (n := n)
  have hz := (arcAngle_mem C hp).1
  have hx := (arcAngle_mem C ha).2
  simp only [markedAngles_terminal, (terminalRailArc_sides R n).1] at hz hx
  obtain ⟨hs, hf⟩ := R.terminal_short_angles (wingTerminalControl_mem C n)
  dsimp only
  rw [← pos_terminal_entrance C n]
  apply ordinary_subarc_excess_060 C hn ha hp
  · rw [railLabel_tag C hn]
    exact (railLabel_mem_arc C hn hp).1
  · exact le_trans (by norm_num) (hf.1.le.trans hz)
  · exact hx.trans (hs.2.le.trans (by norm_num))

theorem last_cycle_terminal_excess_060 (hn : 2 ≤ n) (j : Fin n)
    (hj : j.succ = Fin.last n) (hp : p ∈ restartTail C j.succ s) :
    0 ≤ railExcess C n s 0.60 ((restartGate R j.castSucc).endpoint s) p := by
  rw [hj, restartTail_last] at hp
  have hs : s = shortSide n ∨ s = shortSide (n + 1) := by
    cases s <;> by_cases h : Even n <;> simp [shortSide, Nat.even_add_one, h]
  rcases hs with rfl | rfl
  · rw [← railExcess_add C n _ _ _ ((restartGate R j.succ).endpoint (shortSide n)) p]
    refine add_nonneg (cycle_prefix_excess_060 C j (exit_mem_cycleRail C j _)) ?_
    rw [hj]
    exact terminalShort_excess_060 C (by omega) hp
  have hv : j.val + 1 = n := congrArg Fin.val hj
  have hi : j.castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
    Fin.ext (show j.val = n - 1 by omega)
  rw [hi]
  exact (last_short_terminal_excess C hn hp).2.le

theorem restartTail_excess_060 (hn : 2 ≤ n) (k : Fin (n + 1)) (hk : k.val < n)
    (hp : p ∈ restartTail C k s) :
    0 ≤ railExcess C n s 0.60 ((restartGate R k).endpoint s) p := by
  induction k using Fin.reverseInduction with
  | last => exact (lt_irrefl n hk).elim
  | cast j ih =>
    rw [restartTail_castSucc] at hp
    rcases hp with hp | hp
    · exact cycle_prefix_excess_060 C j hp
    rcases (show j.succ.val ≤ n from j.isLt).eq_or_lt with he | hl
    · exact last_cycle_terminal_excess_060 C hn j (Fin.ext he) hp
    rw [← railExcess_add C n _ _ _ ((restartGate R j.succ).endpoint s) p]
    exact add_nonneg (cycle_prefix_excess_060 C j (exit_mem_cycleRail C j s)) (ih hl hp)

theorem meshPortion_excess_suffix (hn : 0 < n) (k : Fin (n + 1)) (s : Side)
    (i : Fin (meshes R n k).count) (B : ℝ)
    (hp : p ∈ arc C n (rightDisk (meshIndex R k i)) s) :
    let P := meshPortion C k s
    (P.suffixes (P.cutAt i ⟨_, arcAngle_mem C hp⟩)).excess B =
      railExcess C n s B p ((nodeGate R k P.count).endpoint s) := by
  intro P
  let c := P.cutAt i ⟨_, arcAngle_mem C hp⟩
  apply add_left_cancel (a := (P.prefixes c).excess B)
  rw [P.excess_split, meshPortion_excess C hn, meshPortion_excess_prefix C hn k s i B hp,
    railExcess_add]

theorem cycle_short_suffix_cut (j : Fin n) (hp : p ∈ cycleRail C j (shortSide j)) :
    let s := shortSide j
    let P := meshPortion C j.succ s
    ∃ c : P.Cut, ∀ B, railExcess C n s B p ((restartGate R j.succ).endpoint s) =
      (P.suffixes c).excess B := by
  intro s P
  rw [← (switchDisk_endpoint_eq_iff C j s).mpr rfl]
  rcases (mem_cycleRail_iff C j).mp hp with ⟨i, hi⟩ | ht
  · exact ⟨P.cutAt i ⟨_, arcAngle_mem C hi⟩, fun B =>
      (meshPortion_excess_suffix C (Nat.zero_lt_of_lt j.isLt) j.succ s i B hi).symm⟩
  rw [arc_right, CappedWing.arc_switch, switchDisk_tied_arc C j, mem_singleton_iff] at ht
  refine ⟨P.fullCut, fun B => ?_⟩
  rw [ht]
  simp [s, railExcess, railProjection, RailPortion.excess, RailPortion.suffixes,
    RailPortion.fullCut, RailArc.suffix, RailArc.excess, RailArc.projection, RailArc.span]

theorem cycle_short_suffix_bounds (j : Fin n) (hp : p ∈ cycleRail C j (shortSide j)) :
    let s := shortSide j
    let b := (restartGate R j.succ).endpoint s
    0 ≤ railExcess C n s 0.60 p b ∧ 0 ≤ railExcess C n s 0.68 p b := by
  obtain ⟨c, he⟩ := cycle_short_suffix_cut C j hp
  have hA := (cycle_short_angles C j).suffixes c
  dsimp only
  rw [he, he]
  refine ⟨?_, RailPortion.short_excess_068 hA⟩
  exact (mul_nonneg (by linarith only [short_gain_060]) (RailPortion.length_nonneg _)).trans
    (RailPortion.short_excess_060 hA)

theorem last_short_terminal_excess_068 (j : Fin n) (hj : j.succ = Fin.last n)
    (hp : p ∈ cycleRail C j (shortSide j)) (hq : q ∈ restartTail C j.succ (shortSide j)) :
    0 ≤ railExcess C n (shortSide j) 0.68 p q := by
  have hv : j.val + 1 = n := congrArg Fin.val hj
  have hs : shortSide j = shortSide (n + 1) :=
    (shortSide_add_two j).symm.trans (congrArg (fun i => shortSide (i + 1)) hv)
  rw [← railExcess_add C n _ _ p ((restartGate R j.succ).endpoint (shortSide j)) q]
  refine add_nonneg (cycle_short_suffix_bounds C j hp).2 ?_
  rw [hj, restartTail_last, hs] at hq
  rw [hj, hs]
  exact (terminalLong_excess_bounds C (Nat.zero_lt_of_lt j.isLt) hq).1

theorem last_short_terminal_chord (j : Fin n) (hj : j.succ = Fin.last n)
    (hp : p ∈ cycleRail C j (shortSide j)) (hq : q ∈ restartTail C j.succ (shortSide j)) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  refine chord_of_railExcess_nonneg C ?_ (last_short_terminal_excess_068 C j hj hp hq)
  obtain ⟨i, hi, hp⟩ := hp
  obtain ⟨l, hl, hq⟩ := hq
  have h := rightDisk_strictMono (hi.2.trans_le hl)
  exact sub_nonneg.mp (dist_nonneg.trans
    (dist_le_railLabel_sub_of_lt C (Nat.zero_lt_of_lt j.isLt) h hp hq))

end LowerBound.TwoWingChain
end DelaunayStretch
