module

public import DelaunayStretch.LowerBound.OrdinaryTails
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ}

theorem shortSide_cases (j : ℕ) (s : Side) :
    s = shortSide j ∨ s = shortSide (j + 1) := by
  cases s <;> by_cases h : Even j <;> simp [shortSide, Nat.even_add_one, h]

theorem lt_restartIndex_succ_iff (R : ODERootData) (j : Fin n) {i : Fin (wingCount R n)} :
    i < restartIndex R j.succ ↔ i ≤ switchIndex R j := by
  rw [← Fin.castSucc_lt_castSucc_iff, ← switchIndex_succ, Fin.castSucc_lt_succ_iff]

namespace TwoWingChain

variable (C : LowerNumericCertificate R) {s : Side} {p q : Pt} {i l : Fin (wingCount R n)}

theorem right_excess_of_prefixes (hn : 0 < n) {B : ℝ}
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ arc C n (rightDisk l) s)
    (hpq : railLabel C n p ≤ railLabel C n q)
    (first : ∀ ⦃a⦄, a ∈ arc C n (rightDisk i) s → railLabel C n p ≤ railLabel C n a →
      0 ≤ railExcess C n s B p a)
    (later : ∀ m ∈ Ioc i l, ∀ ⦃a⦄, a ∈ arc C n (rightDisk m) s →
      0 ≤ railExcess C n s B ((twoWingChain C n).pos (tag (rightDisk m).castSucc s)) a) :
    0 ≤ railExcess C n s B p q := by
  rcases lt_or_ge l i with h | h
  · have hd := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hq hp
    rw [dist_le_zero.mp (hd.trans (sub_nonpos.mpr hpq))]
    simp [railExcess, railProjection]
  induction l using Fin.induction generalizing q with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le i)
    exact first hq hpq
  | succ l ih =>
    rcases h.eq_or_lt with rfl | h
    · exact first hq hpq
    let r := (twoWingChain C n).pos (tag (rightDisk l.succ).castSucc s)
    have hr := entrance_mem_arc C (rightDisk l.succ) s
    have hpr : railLabel C n p ≤ railLabel C n r := sub_nonneg.mp
      (dist_nonneg.trans (dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hp hr))
    rw [← railExcess_add C n s B p r q]
    refine add_nonneg (ih (q := r) (exit_mem_arc C (rightDisk l.castSucc) s) hpr ?_
      (Fin.le_castSucc_iff.mpr h)) (later _ ⟨h, le_rfl⟩ hq)
    exact fun m hm => later m ⟨hm.1, hm.2.trans l.castSucc_lt_succ.le⟩

theorem cycle_mesh_angle_mem (j : Fin n)
    (hi : i ∈ Ico (restartIndex R j.castSucc) (switchIndex R j))
    (hp : p ∈ arc C n (rightDisk i) s) :
    arcAngle C n (rightDisk i) s p ∈ Icc 0.092 1.10 := by
  have ha : (meshStartIndex R j.succ).val ≤ i.val := hi.1
  have hb : i.val < (meshStartIndex R j.succ).val + (meshes R n j.succ).count := hi.2
  let a : Fin (meshes R n j.succ).count :=
    ⟨i.val - (meshStartIndex R j.succ).val, by omega⟩
  have he : meshIndex R j.succ a = i := Fin.ext (Nat.add_sub_of_le ha)
  rw [← he] at hp ⊢
  rcases shortSide_cases j s with rfl | rfl
  · exact Icc_subset_Icc (by norm_num) (by norm_num)
      (cycle_short_angles C j a (arcAngle_mem C hp))
  · exact Icc_subset_Icc (by norm_num) le_rfl
      (meshPortion_cycle_long_angles C j a (arcAngle_mem C hp))

theorem switch_rail_prefix_excess_060 (j : Fin n)
    (hp : p ∈ arc C n (rightDisk (switchIndex R j)) s) :
    0 ≤ railExcess C n s 0.60 ((switchGate R j).endpoint s) p := by
  rcases shortSide_cases j s with rfl | rfl
  · rw [arc_right, CappedWing.arc_switch, switchDisk_tied_arc C j, mem_singleton_iff] at hp
    simp [hp, railExcess, railProjection]
  · exact (switch_excess_bounds C (Nat.zero_lt_of_lt j.isLt) j hp).1

theorem cycle_mesh_start_excess_060 (j : Fin n)
    (hi : i ∈ Ico (restartIndex R j.castSucc) (switchIndex R j))
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ cycleRail C j s)
    (hpq : railLabel C n p ≤ railLabel C n q) :
    0 ≤ railExcess C n s 0.60 p q := by
  have hn := Nat.zero_lt_of_lt j.isLt
  obtain ⟨l, hl, hq⟩ := hq
  refine right_excess_of_prefixes C hn hp hq hpq ?_ ?_
  · intro a ha hpa
    exact ordinary_subarc_excess_060 C hn hp ha hpa
      (cycle_mesh_angle_mem C j hi ha).1 (cycle_mesh_angle_mem C j hi hp).2
  · intro m hm a ha
    rcases (hm.2.trans ((lt_restartIndex_succ_iff R j).mp hl.2)).eq_or_lt with rfl | h
    · rw [pos_switch_entrance]
      exact switch_rail_prefix_excess_060 C j ha
    have hm' : m ∈ Ico (restartIndex R j.castSucc) (switchIndex R j) :=
      ⟨hi.1.trans hm.1.le, h⟩
    have he := entrance_mem_arc C (rightDisk m) s
    refine ordinary_subarc_excess_060 C hn he ha ?_
      (cycle_mesh_angle_mem C j hm' ha).1 (cycle_mesh_angle_mem C j hm' he).2
    rw [railLabel_tag C hn]
    exact (railLabel_mem_arc C hn ha).1

theorem cycle_mesh_start_chord (hn : 2 ≤ n) (j : Fin n)
    (hi : i ∈ Ico (restartIndex R j.castSucc) (switchIndex R j))
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ rightRail C n s)
    (hpq : railLabel C n p ≤ railLabel C n q) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  have hn' := Nat.zero_lt_of_lt j.isLt
  obtain ⟨l, hil, hl⟩ := exists_rightDisk_of_railLabel_le C hn' hp hq hpq
  rcases lt_or_ge l (restartIndex R j.succ) with h | h
  · have hq' : q ∈ cycleRail C j s := ⟨l, ⟨hi.1.trans hil, h⟩, hl⟩
    exact chord_of_railExcess_nonneg C hpq (cycle_mesh_start_excess_060 C j hi hp hq' hpq)
  have ht : q ∈ restartTail C j.succ s := ⟨l, h, hl⟩
  by_cases hv : j.succ = Fin.last n ∧ s = shortSide j
  · obtain ⟨hj, rfl⟩ := hv
    exact last_short_terminal_chord C j hj
      ⟨i, ⟨hi.1, (lt_restartIndex_succ_iff R j).mpr hi.2.le⟩, hp⟩ ht
  let b := (restartGate R j.succ).endpoint s
  have hb := exit_mem_arc C (rightDisk (switchIndex R j)) s
  rw [pos_switch_exit] at hb
  have hpb : railLabel C n p ≤ railLabel C n b := sub_nonneg.mp
    (dist_nonneg.trans (dist_le_railLabel_sub_of_lt C hn' (rightDisk_strictMono hi.2) hp hb))
  refine chord_of_railExcess_nonneg C hpq (s := s) (B := 0.60) ?_
  rw [← railExcess_add C n s 0.60 p b q]
  refine add_nonneg (cycle_mesh_start_excess_060 C j hi hp (exit_mem_cycleRail C j s) hpb) ?_
  rcases (show j.succ.val ≤ n from j.isLt).eq_or_lt with he | hk
  · have hj : j.succ = Fin.last n := Fin.ext he
    have hs : s = shortSide n :=
      ((shortSide_cases j s).resolve_left (fun e => hv ⟨hj, e⟩)).trans (congrArg shortSide he)
    rw [hj, restartTail_last, hs] at ht
    dsimp only [b]
    rw [hj, hs]
    exact terminalShort_excess_060 C hn' ht
  · exact restartTail_excess_060 C hn j.succ hk ht

theorem restartTail_start_chord (hn : 2 ≤ n) (k : Fin (n + 1))
    (hp : p ∈ restartTail C k s) (hq : q ∈ rightRail C n s)
    (hpq : railLabel C n p ≤ railLabel C n q) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  have hn' : 0 < n := by omega
  induction k using Fin.reverseInduction with
  | last =>
    have hbp := ((mem_restartTail_iff C hn' (Fin.last n)).mp hp).2
    have ht : q ∈ restartTail C (Fin.last n) s :=
      (mem_restartTail_iff C hn' _).mpr ⟨hq, hbp.trans hpq⟩
    rw [restartTail_last] at hp ht
    exact terminal_chord C hn' s hp ht
  | cast j ih =>
    rw [restartTail_castSucc] at hp
    rcases hp with ⟨i, hi, hp⟩ | hp
    · rcases ((lt_restartIndex_succ_iff R j).mp hi.2).eq_or_lt with rfl | h
      · rcases shortSide_cases j s with rfl | rfl
        · rw [arc_right, CappedWing.arc_switch, switchDisk_tied_arc C j, mem_singleton_iff,
            (switchDisk_endpoint_eq_iff C j _).mpr rfl] at hp
          apply ih
          rw [hp, ← pos_restart_entrance C j.succ]
          exact ⟨_, le_rfl, entrance_mem_arc C _ _⟩
        · exact switch_start_chord C hn j hp hq hpq
      · exact cycle_mesh_start_chord C hn j ⟨hi.1, h⟩ hp hq hpq
    · exact ih hp

theorem ChordBound.of_le {S : Set Pt}
    (h : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → railLabel C n a ≤ railLabel C n b →
      railK * |railLabel C n a - railLabel C n b| ≤ dist a b) :
    ChordBound C n S := by
  intro a ha b hb
  rcases le_total (railLabel C n a) (railLabel C n b) with ho | ho
  · exact h ha hb ho
  rw [abs_sub_comm, dist_comm]
  exact h hb ha ho

end TwoWingChain
end DelaunayStretch.LowerBound
