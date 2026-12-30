module

public import DelaunayStretch.LowerBound.MeshProjections
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ}

theorem shortSide_add_two (j : ℕ) : shortSide (j + 2) = shortSide j := by
  simp [shortSide, Nat.even_add_one, show j + 2 = j + 1 + 1 by rfl]

namespace TwoWingChain

variable (C : LowerNumericCertificate R) (j : Fin n) {s : Side} {p : Pt}

def cycleRail (s : Side) : Set Pt :=
  {p | ∃ i ∈ Ico (restartIndex R j.castSucc) (restartIndex R j.succ),
    p ∈ arc C n (rightDisk i) s}

theorem mem_cycleRail_iff :
    p ∈ cycleRail C j s ↔
      (∃ k, p ∈ arc C n (rightDisk (meshIndex R j.succ k)) s) ∨
        p ∈ arc C n (rightDisk (switchIndex R j)) s := by
  have he (i : Fin (wingCount R n)) :
      i < restartIndex R j.succ ↔ i ≤ switchIndex R j := by
    rw [← Fin.castSucc_lt_castSucc_iff, ← switchIndex_succ, Fin.castSucc_lt_succ_iff]
  constructor
  · rintro ⟨i, ⟨hl, hu⟩, hp⟩
    rcases ((he i).mp hu).eq_or_lt with rfl | hi
    · exact Or.inr hp
    have ha : (meshStartIndex R j.succ).val ≤ i.val := hl
    have hb : i.val < (meshStartIndex R j.succ).val + (meshes R n j.succ).count := hi
    let k : Fin (meshes R n j.succ).count :=
      ⟨i.val - (meshStartIndex R j.succ).val, by omega⟩
    have h : meshIndex R j.succ k = i := Fin.ext (Nat.add_sub_of_le ha)
    exact Or.inl ⟨k, h.symm ▸ hp⟩
  · rintro (⟨k, hp⟩ | hp)
    · exact ⟨_, ⟨Nat.le_add_right _ _, (he _).mpr (Nat.add_le_add_left k.isLt.le _)⟩, hp⟩
    · exact ⟨_, ⟨(restartIndex_lt_switchIndex R j).le, (he _).mpr le_rfl⟩, hp⟩

theorem entrance_mem_cycleRail (s : Side) :
    (restartGate R j.castSucc).endpoint s ∈ cycleRail C j s := by
  refine ⟨_, left_mem_Ico.mpr (restartIndex_strictMono R n j.castSucc_lt_succ), ?_⟩
  rw [arc_right, ← CappedWing.gate_restart C, ← CappedWing.pos_gate]
  exact CappedWing.entrance_mem_arc C _ _

theorem exit_mem_cycleRail (s : Side) :
    (restartGate R j.succ).endpoint s ∈ cycleRail C j s := by
  rw [mem_cycleRail_iff, ← pos_switch_exit C j s]
  exact Or.inr (exit_mem_arc C _ _)

theorem cycle_excess_cut (hp : p ∈ cycleRail C j s) :
    let P := meshPortion C j.succ s
    let A := switchRailArc R j s
    ∃ c : P.Cut, ∃ z ∈ Icc A.finish A.start, (z = A.start ∨ c = P.fullCut) ∧
      ∀ B, railExcess C n s B ((restartGate R j.castSucc).endpoint s) p =
        (P.prefixes c).excess B + switchRadius R j * (A.prefix z).excess B := by
  intro P A
  have hn := Nat.zero_lt_of_lt j.isLt
  rcases (mem_cycleRail_iff C j).mp hp with ⟨k, hk⟩ | h
  · have hA : A.finish ≤ A.start := by
      unfold A
      rw [← markedAngles_switch C]
      exact sub_le_sub_left ((twoWingChain C n).ordered _ s) _
    refine ⟨P.cutAt k ⟨_, arcAngle_mem C hk⟩, A.start, right_mem_Icc.mpr hA, Or.inl rfl, ?_⟩
    intro B
    have he := meshPortion_excess_prefix C hn j.succ s k B hk
    rw [cycle_start_gate] at he
    simpa only [RailArc.prefix, RailArc.excess, RailArc.projection, RailArc.span, sub_self,
      mul_zero, add_zero] using he.symm
  · have hz := arcAngle_mem C h
    rw [markedAngles_switch] at hz
    refine ⟨P.fullCut, _, hz, Or.inr rfl, fun B => ?_⟩
    have he := railExcess_prefix C hn B h
    dsimp only at he
    rw [pos_switch_entrance, disk_switch, markedAngles_switch] at he
    rw [RailPortion.prefixes_fullCut, meshPortion_excess C hn, cycle_start_gate,
      ← railExcess_add C n s B _ ((switchGate R j).endpoint s) p, he]
    rfl

theorem cyclePortion_bounds :
    let S := meshPortion C j.succ (shortSide j)
    let L := meshPortion C j.succ (shortSide (j.val + 1))
    let h := R.cycleWidth j
    0.0435 * h < S.length ∧ L.length ∈ Ioo 0 (0.395 * h) ∧
      0.263 * h < L.projection 0.15 ∧ switchRadius R j / h ∈ Ioo (1.260 : ℝ) 1.263 := by
  have hs : sideSign (shortSide j) = meshSign j.succ := (sideSign_eq_iff _ j).mpr rfl
  have hl : sideSign (shortSide (j.val + 1)) ≠ meshSign j.succ :=
    mt (sideSign_eq_iff _ j).mp (shortSide_succ_ne j)
  dsimp only
  rw [meshPortion_length_frozen, ite_eq_left hs, meshPortion_length_frozen, ite_eq_right hl,
    meshPortion_long_projection C j.succ _ hl]
  obtain ⟨hS, hL, hP⟩ := C.repeat_block j.isLt.le ((cycleMesh R j).block_error C)
  exact ⟨hS, hL, hP, (C.repeat_switch j (f := railFlow R.sigma R.q (R.cycleWidth j) R.p) rfl).1⟩

theorem cycle_short_angles :
    (meshPortion C j.succ (shortSide j)).AnglesIn (Icc 0.27 0.34) :=
  meshPortion_short_angles C j.succ _ ((sideSign_eq_iff _ j).mpr rfl)

theorem cycle_short_prefix_bounds (hp : p ∈ cycleRail C j (shortSide j)) :
    let s := shortSide j
    let a := (restartGate R j.castSucc).endpoint s
    0 ≤ railExcess C n s 0.15 a p ∧ 0 ≤ railExcess C n s 0.60 a p ∧
      0 ≤ railExcess C n s 0.68 a p := by
  obtain ⟨c, z, hz, _, he⟩ := cycle_excess_cut C j hp
  have hA := (cycle_short_angles C j).prefixes c
  have hz' : z = (switchRailArc R j (shortSide j)).start := by
    rw [switchRailArc, ite_eq_left ((sideSign_eq_iff _ j).mpr rfl)] at hz ⊢
    exact le_antisymm hz.2 hz.1
  simp only [hz', RailArc.prefix, RailArc.excess, RailArc.projection, RailArc.span, sub_self,
    mul_zero, add_zero] at he
  dsimp only
  rw [he, he, he]
  refine ⟨RailPortion.short_excess_nonneg_015 hA, ?_, RailPortion.short_excess_068 hA⟩
  exact (mul_nonneg (by linarith only [short_gain_060]) (RailPortion.length_nonneg _)).trans
    (RailPortion.short_excess_060 hA)

theorem cycle_short_excess (B : ℝ) :
    let s := shortSide j
    railExcess C n s B ((restartGate R j.castSucc).endpoint s) ((restartGate R j.succ).endpoint s) =
      (meshPortion C j.succ s).excess B := by
  dsimp only
  rw [meshPortion_excess C (Nat.zero_lt_of_lt j.isLt), cycle_start_gate,
    ← (switchDisk_endpoint_eq_iff C j _).mpr rfl]
  rfl

theorem cycle_short_gains :
    let s := shortSide j
    let a := (restartGate R j.castSucc).endpoint s
    let b := (restartGate R j.succ).endpoint s
    0.0050 * R.cycleWidth j < railExcess C n s 0.15 a b ∧
      0.123 * R.cycleWidth (j.val + 1) < railExcess C n s 0.15 a b ∧
      0.002 * R.cycleWidth (j.val + 1) < railExcess C n s 0.60 a b := by
  have ha := cycle_short_angles C j
  have hl := (cyclePortion_bounds C j).1
  have hu := R.cycleWidth_pos j
  have hw := (C.cycleWidth_succ_mem j).2
  dsimp only
  rw [cycle_short_excess, cycle_short_excess]
  exact ⟨RailPortion.short_complete_gain_015 ha hu hl,
    RailPortion.short_covers_next_015 ha hu hl hw,
    RailPortion.short_covers_terminal_060 ha hu hl hw⟩

theorem cycle_long_prefix_bounds (hp : p ∈ cycleRail C j (shortSide (j.val + 1))) :
    let s := shortSide (j.val + 1)
    let a := (restartGate R j.castSucc).endpoint s
    (-railExcess C n s 0.15 a p) < 0.120 * R.cycleWidth j ∧
      0 ≤ railExcess C n s 0.60 a p := by
  obtain ⟨c, z, hz, _, he⟩ := cycle_excess_cut C j hp
  rw [switchRailArc_long] at hz he
  have ha := meshPortion_cycle_long_angles C j
  obtain ⟨_, hl, hP, hr⟩ := cyclePortion_bounds C j
  dsimp only
  rw [he, he]
  refine ⟨R.long_switch_prefix_loss_015 (R.cycleWidth_pos j) ha hl.2 hP hr c hz,
    add_nonneg (R.ordinary_switch_excess_060 _ ?_) (mul_nonneg (switchRadius_pos R j).le
      (RailArc.prefix_excess_nonneg hz fun _ => R.switch_prefix_excess_060))⟩
  exact fun i => Or.inl (((ha.prefixes c) i).trans (Icc_subset_Icc (by norm_num) le_rfl))

theorem cycle_prefix_excess_060 (hp : p ∈ cycleRail C j s) :
    0 ≤ railExcess C n s 0.60 ((restartGate R j.castSucc).endpoint s) p := by
  have hs : s = shortSide j ∨ s = shortSide (j.val + 1) := by
    cases s <;> by_cases h : Even j.val <;> simp [shortSide, Nat.even_add_one, h]
  rcases hs with rfl | rfl
  · exact (cycle_short_prefix_bounds C j hp).2.1
  · exact (cycle_long_prefix_bounds C j hp).2

theorem short_long_prefix_excess_015 (k : Fin n) (hjk : j.succ = k.castSucc)
    (hp : p ∈ cycleRail C k (shortSide j)) :
    let s := shortSide j
    0 < railExcess C n s 0.15 ((restartGate R j.castSucc).endpoint s) p := by
  have hv : j.val + 1 = k.val := congrArg Fin.val hjk
  have hs : shortSide (k.val + 1) = shortSide j := by rw [← hv, shortSide_add_two]
  have hl := (cycle_long_prefix_bounds C k (p := p) (hs.symm ▸ hp)).1
  rw [hs, ← hjk, ← hv] at hl
  have hg := (cycle_short_gains C j).2.1
  dsimp only
  rw [← railExcess_add C n _ _ _ ((restartGate R j.succ).endpoint (shortSide j)) p]
  linarith only [hg, hl, R.cycleWidth_pos (j.val + 1)]

theorem last_short_gains (hn : 2 ≤ n) :
    let s := shortSide (n + 1)
    let a := (restartGate R (n := n) ⟨n - 1, by omega⟩).endpoint s
    let b := (restartGate R (Fin.last n)).endpoint s
    0.123 * R.cycleWidth n < railExcess C n s 0.15 a b ∧
      0.002 * R.cycleWidth n < railExcess C n s 0.60 a b := by
  cases n with
  | zero => omega
  | succ i =>
    have h := (cycle_short_gains C (Fin.last i)).2
    rw [Fin.val_last, Fin.succ_last, ← shortSide_add_two i] at h
    exact h

theorem last_short_terminal_excess (hn : 2 ≤ n)
    (hp : p ∈ arc C n (Fin.last _) (shortSide (n + 1))) :
    let s := shortSide (n + 1)
    let a := (restartGate R (n := n) ⟨n - 1, by omega⟩).endpoint s
    0 < railExcess C n s 0.15 a p ∧ 0 < railExcess C n s 0.60 a p := by
  intro s a
  let b := (restartGate R (Fin.last n)).endpoint s
  obtain ⟨hg, hg'⟩ := last_short_gains C hn
  obtain ⟨_, hl', hl⟩ := terminalLong_excess_bounds C (by omega) hp
  rw [← railExcess_add C n s 0.15 a b p, ← railExcess_add C n s 0.60 a b p]
  exact ⟨neg_lt_iff_pos_add.mp (hl.trans hg), neg_lt_iff_pos_add.mp (hl'.trans hg')⟩

end TwoWingChain
end DelaunayStretch.LowerBound
