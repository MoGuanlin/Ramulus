module

public import DelaunayStretch.LowerBound.RailArcOrder
public import DelaunayStretch.LowerBound.RailTails
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Set Side Calibration

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

private theorem prefix_entry_width (R : ODERootData) (n : ℕ)
    (i : Fin (meshes R n 0).count) :
    R.cycleWidth 0 < (nodeGate R (n := n) 0 i).h := by
  let M := meshes R n 0
  rw [nodeGate_h, R.cycleWidth_zero]
  have h := M.node_strictMono i.isLt
  rw [M.node_count] at h
  exact strictAntiOn_railWidth R.ode M.start_mem M.input.1
    (M.domain (M.node_mem i.isLt.le)) (M.domain (right_mem_Icc.mpr M.ordered.le)) h

private theorem switch_entry_width (R : ODERootData) (j : Fin n) :
    (switchGate R j).h < R.cycleWidth 0 := by
  rw [switchGate_h, ← (switch_widths R j).2.1]
  exact (railFlow_width_mem R.ode R.q_mem (right_mem_Icc.mpr R.neg_D_le_p)
    R.phase_order.2.1 (R.cycleWidth_pos j)).2.trans_le
      (R.strictAnti_cycleWidth.antitone (Nat.zero_le j))

theorem rightWingBlock_arc_order (n : ℕ) (s : Side) :
    (rightWingBlock C n).AllSteps fun A O B =>
      let S := gateArc O A.gate B.gate s
      RightOfEntry (A.gate.endpoint s) S ∧
      (s = upper ∨ A.gate.h ≤ R.cycleWidth 0 → HeightDecreasesOn O s S) ∧
      (R.cycleWidth 0 < A.gate.h → XIncreasesOn O s S) := by
  rw [rightWingBlock_allSteps]
  constructor
  · intro k i
    refine ⟨cellDisk_rightOfEntry C k i.isLt s, fun hs =>
      cellDisk_heightDecreasesOn C k i.isLt s ?_, fun _ => cellDisk_xIncreasesOn C k i.isLt s⟩
    by_cases hk : k = 0
    · subst k
      have he := hs.resolve_right (not_le.mpr (prefix_entry_width R n i))
      subst s
      exact Or.inl rfl
    · exact Or.inr hk
  · intro j
    obtain ⟨hh, hx⟩ := switchDisk_arc_order C j s
    exact ⟨hx, fun _ => hh, fun h => ((switch_entry_width R j).not_gt h).elim⟩

def switchIndex (R : ODERootData) (j : Fin n) : Fin (wingCount R n) :=
  ⟨restartCount R j.castSucc + (meshes R n j.succ).count, by
    apply lt_trans _ (restartIndex R j.succ).isLt
    change _ < restartCount R j.succ
    rw [restartCount_succ, ← Nat.add_assoc]
    exact Nat.lt_succ_self _⟩

theorem restartIndex_lt_switchIndex (R : ODERootData) (j : Fin n) :
    restartIndex R j.castSucc < switchIndex R j :=
  Nat.lt_add_of_pos_right (meshes R n j.succ).count_pos

theorem switchIndex_succ (R : ODERootData) (j : Fin n) :
    (switchIndex R j).succ = (restartIndex R j.succ).castSucc :=
  Fin.ext (Nat.add_assoc _ _ _)

namespace CappedWing

variable {i j : Fin (wingCount R n)} {s : Side} {p q : Pt}

theorem switch_occurrence (j : Fin n) :
    (rightWingBlock C n).level (switchIndex R j) = switchLevel R j ∧
      disk C n (switchIndex R j) = switchDisk R j := by
  let B := rightWingBlock C n
  have h : B.AllSteps fun A O T =>
      ∃ k, B.level k.castSucc = A ∧ B.disk k = O ∧ B.level k.succ = T :=
    fun k => ⟨k, rfl, rfl, rfl⟩
  obtain ⟨k, ha, ho, ht⟩ := ((rightWingBlock_allSteps C n _).mp h).2 j
  have hk : k.succ = restartIndex R j.succ :=
    (rightWingBlock_widths C n).injective (congrArg (fun T => T.gate.h)
      (ht.trans (rightWingBlock_level_restart C j.succ).symm))
  have hi : k.castSucc = switchIndex R j := by
    rw [← Fin.succ_inj, switchIndex_succ, ← Fin.castSucc_succ, hk]
  rw [← hi, disk_castSucc]
  exact ⟨ha, ho⟩

theorem gate_switch (j : Fin n) : gate C n (switchIndex R j) = switchGate R j :=
  congrArg WingLevel.gate (switch_occurrence C j).1

theorem rail_eq_zero_iff_switch (i : Fin (wingCount R n)) (s : Side) :
    rail C n i s = 0 ↔ ∃ j : Fin n, i = switchIndex R j ∧ s = shortSide j := by
  constructor
  · intro hz
    cases i using Fin.lastCases with
    | last =>
      rw [rail_last] at hz
      exact ((terminalDisk_rail_pos C n s).ne' hz).elim
    | cast k =>
      have h : (rightWingBlock C n).AllSteps fun A O B =>
          A.gate.endpoint s = B.gate.endpoint s →
            ∃ j : Fin n, O = switchDisk R j ∧ s = shortSide j := by
        rw [rightWingBlock_allSteps]
        constructor
        · intro l r he
          exact ((meshBlock_endpoints C l s r.castSucc_lt_succ).ne (congrArg x he)).elim
        · exact fun j he => ⟨j, rfl, (switchDisk_endpoint_eq_iff C j s).mp he⟩
      rw [rail_eq_zero_iff, ← Fin.castSucc_succ, pos_gate, pos_gate] at hz
      obtain ⟨j, ho, hs⟩ := h k hz
      refine ⟨j, (centers C n).injective ?_, hs⟩
      rw [disk_castSucc, ho, (switch_occurrence C j).2]
  · rintro ⟨j, rfl, rfl⟩
    rw [rail_eq_zero_iff, switchIndex_succ, pos_gate, pos_gate, gate_switch, gate_restart]
    exact (switchDisk_endpoint_eq_iff C j _).mpr rfl

theorem zero_rails_separated {t : Side} (hij : i < j)
    (hi : rail C n i s = 0) (hj : rail C n j t = 0) : i.succ < j.castSucc := by
  obtain ⟨k, rfl, _⟩ := (rail_eq_zero_iff_switch C i s).mp hi
  obtain ⟨l, rfl, _⟩ := (rail_eq_zero_iff_switch C j t).mp hj
  have h := Fin.succ_lt_succ_iff.mpr hij
  rw [switchIndex_succ, switchIndex_succ, Fin.castSucc_lt_castSucc_iff,
    (restartIndex_strictMono R n).lt_iff_lt, Fin.succ_lt_succ_iff] at h
  rw [switchIndex_succ, Fin.castSucc_lt_castSucc_iff]
  exact ((restartIndex_strictMono R n).monotone (Fin.succ_le_castSucc_iff.mpr h)).trans_lt
    (restartIndex_lt_switchIndex R l)

theorem gate_width_le_break_iff (i : Fin (wingCount R n)) :
    (gate C n i).h ≤ R.cycleWidth 0 ↔ restartIndex R 0 ≤ i := by
  have he : (gate C n (restartIndex R 0)).h = R.cycleWidth 0 := by
    rw [gate_restart, restartGate_h, Fin.val_zero]
  rw [← he]
  exact (rightWingBlock_widths C n).le_iff_ge

theorem arc_order (i : Fin (wingCount R n)) (s : Side) :
    RightOfEntry (pos C n i.castSucc s) (arc C n i s) ∧
    (s = upper ∨ restartIndex R 0 ≤ i → HeightDecreasesOn (disk C n i) s (arc C n i s)) ∧
    (i < restartIndex R 0 → XIncreasesOn (disk C n i) s (arc C n i s)) := by
  rw [pos_gate]
  cases i using Fin.lastCases with
  | cast k =>
    rw [arc_castSucc, disk_castSucc]
    obtain ⟨hx, hh, hm⟩ := rightWingBlock_arc_order C n s k
    have h := gate_width_le_break_iff C k.castSucc
    exact ⟨hx, fun hs => hh (hs.imp_right h.mpr),
      fun hi => hm (lt_of_not_ge fun he => hi.not_ge (h.mp he))⟩
  | last =>
    rw [disk_last, gate_last]
    obtain ⟨hh, hx⟩ := terminalDisk_arc_order C n s
    exact ⟨hx, fun _ => hh, fun h => ((Fin.le_last _).not_gt h).elim⟩

theorem arc_rightOfEntry (i : Fin (wingCount R n)) (s : Side) :
    RightOfEntry (pos C n i.castSucc s) (arc C n i s) :=
  (arc_order C i s).1

theorem arc_heightDecreasesOn (hs : s = upper ∨ restartIndex R 0 ≤ i) :
    HeightDecreasesOn (disk C n i) s (arc C n i s) :=
  (arc_order C i s).2.1 hs

theorem prefix_xIncreasesOn (hi : i < restartIndex R 0) (s : Side) :
    XIncreasesOn (disk C n i) s (arc C n i s) :=
  (arc_order C i s).2.2 hi

theorem entrance_mem_arc (i : Fin (wingCount R n)) (s : Side) :
    pos C n i.castSucc s ∈ arc C n i s :=
  (mem_arc_iff C).mpr ⟨entrance_on C n i s, left_mem_Icc.mpr (ordered C n i s)⟩

theorem exit_mem_arc (i : Fin (wingCount R n)) (s : Side) :
    pos C n i.succ s ∈ arc C n i s :=
  (mem_arc_iff C).mpr ⟨exit_on C n i s, right_mem_Icc.mpr (ordered C n i s)⟩

theorem entrance_arcPos_lt (hp : p ∈ arc C n i s) (hne : p ≠ pos C n i.castSucc s) :
    (disk C n i).arcPos s (pos C n i.castSucc s) < (disk C n i).arcPos s p := by
  obtain ⟨hc, hl, _⟩ := (mem_arc_iff C).mp hp
  exact hl.lt_of_ne fun he =>
    hne ((disk C n i).arcPos_injOn s hc (entrance_on C n i s) he.symm)

theorem arcPos_lt_exit (hp : p ∈ arc C n i s) (hne : p ≠ pos C n i.succ s) :
    (disk C n i).arcPos s p < (disk C n i).arcPos s (pos C n i.succ s) := by
  obtain ⟨hc, _, hu⟩ := (mem_arc_iff C).mp hp
  exact hu.lt_of_ne fun he => hne ((disk C n i).arcPos_injOn s hc (exit_on C n i s) he)

variable {a b : Fin (wingCount R n + 1)}

private theorem compare_levels (f : Pt → ℝ) (hab : a ≤ b)
    (step : ∀ k : Fin (wingCount R n), a ≤ k.castSucc →
      pos C n k.succ s ≠ pos C n k.castSucc s →
      f (pos C n k.castSucc s) < f (pos C n k.succ s)) :
    f (pos C n a s) < f (pos C n b s) ∨
      pos C n a s = pos C n b s ∧ railSum C n s a = railSum C n s b := by
  induction b using Fin.induction with
  | zero =>
    rw [le_antisymm hab (Fin.zero_le a)]
    exact Or.inr ⟨rfl, rfl⟩
  | succ k ih =>
    rcases hab.eq_or_lt with he | hl
    · rw [he]
      exact Or.inr ⟨rfl, rfl⟩
    have hk := Fin.le_castSucc_iff.mpr hl
    rcases eq_or_ne (pos C n k.succ s) (pos C n k.castSucc s) with he | hne
    · rw [he, railSum_succ, (rail_eq_zero_iff C n k s).mpr he.symm, add_zero]
      exact ih hk
    · refine Or.inl (lt_of_le_of_lt ?_ (step k hk hne))
      exact (ih hk).elim LT.lt.le (fun h => (congrArg f h.1).le)

theorem pos_x_order (s : Side) (hab : a ≤ b) :
    x (pos C n a s) < x (pos C n b s) ∨
      pos C n a s = pos C n b s ∧ railSum C n s a = railSum C n s b :=
  compare_levels C x hab fun k _ => arc_rightOfEntry C k s (exit_mem_arc C k s)

theorem rightOfEntry_of_le (hij : i ≤ j) (s : Side) :
    RightOfEntry (pos C n i.castSucc s) (arc C n j s) := by
  intro p hp hne
  rcases pos_x_order C s (Fin.castSucc_le_castSucc_iff.mpr hij) with hx | ⟨he, _⟩
  · rcases eq_or_ne p (pos C n j.castSucc s) with rfl | h
    · exact hx
    · exact hx.trans (arc_rightOfEntry C j s hp h)
  · rw [he] at hne ⊢
    exact arc_rightOfEntry C j s hp hne

theorem pos_eq_iff_railSum_eq (s : Side) (hab : a ≤ b) :
    pos C n a s = pos C n b s ↔ railSum C n s a = railSum C n s b := by
  constructor
  · intro he
    exact ((pos_x_order C s hab).resolve_left (congrArg x he).not_lt).2
  · intro he
    have h := dist_add_remaining_le C s hab
    rw [remaining, remaining, he] at h
    exact dist_le_zero.mp (add_le_iff_nonpos_left.mp h)

theorem railSum_eq_iff_zero_rails (s : Side) (hab : a ≤ b) :
    railSum C n s a = railSum C n s b ↔
      ∀ k : Fin (wingCount R n), a ≤ k.castSucc → k.succ ≤ b → rail C n k s = 0 := by
  constructor
  · intro he k hl hu
    have hm := railSum_mono C n s
    have h := (hm hu).trans (he.ge.trans (hm hl))
    rw [railSum_succ, add_le_iff_nonpos_right] at h
    exact le_antisymm h (rail_nonneg C n k s)
  · intro hz
    induction b using Fin.induction with
    | zero => rw [le_antisymm hab (Fin.zero_le a)]
    | succ k ih =>
      rcases hab.eq_or_lt with he | hl
      · rw [he]
      have hk := Fin.le_castSucc_iff.mpr hl
      rw [railSum_succ, hz k hk le_rfl, add_zero]
      exact ih hk fun l h₁ h₂ => hz l h₁ (h₂.trans k.castSucc_lt_succ.le)

private theorem compare_arcs (f : Pt → ℝ) (hij : i < j) (hq : q ∈ arc C n j s)
    (first : p ≠ pos C n i.succ s → f p < f (pos C n i.succ s))
    (later : ∀ k : Fin (wingCount R n), i < k → ∀ ⦃r⦄, r ∈ arc C n k s →
      r ≠ pos C n k.castSucc s → f (pos C n k.castSucc s) < f r) :
    f p < f q ∨ p = q ∧ p = pos C n i.succ s ∧ q = pos C n j.castSucc s := by
  have hl : f p < f (pos C n i.succ s) ∨ p = pos C n i.succ s :=
    or_iff_not_imp_right.mpr first
  have hr : f (pos C n j.castSucc s) < f q ∨ q = pos C n j.castSucc s :=
    or_iff_not_imp_right.mpr (later j hij hq)
  have hp' := hl.elim LT.lt.le fun he => (congrArg f he).le
  have hq' := hr.elim LT.lt.le fun he => (congrArg f he).ge
  have hm := compare_levels C (s := s) f (Fin.succ_le_castSucc_iff.mpr hij)
    fun k hk => later k (Fin.succ_le_castSucc_iff.mp hk) (exit_mem_arc C k s)
  rcases hm with h | ⟨he, _⟩
  · exact Or.inl (hp'.trans_lt (h.trans_le hq'))
  rcases hl with h | hl
  · exact Or.inl (h.trans_le ((congrArg f he).le.trans hq'))
  rcases hr with h | hr
  · exact Or.inl ((hp'.trans (congrArg f he).le).trans_lt h)
  exact Or.inr ⟨hl.trans (he.trans hr.symm), hl, hr⟩

theorem x_lt_or_shared (hi : i < restartIndex R 0) (hij : i < j)
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    x p < x q ∨ p = q ∧ p = pos C n i.succ s ∧ q = pos C n j.castSucc s :=
  compare_arcs C x hij hq
    (fun h => prefix_xIncreasesOn C hi s hp (exit_mem_arc C i s) (arcPos_lt_exit C hp h))
    (fun k _ => arc_rightOfEntry C k s)

theorem height_lt_or_shared (hs : s = upper ∨ restartIndex R 0 ≤ i) (hij : i < j)
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    s.height q < s.height p ∨ p = q ∧ p = pos C n i.succ s ∧ q = pos C n j.castSucc s := by
  rw [← neg_lt_neg_iff]
  refine compare_arcs C (fun r => -s.height r) hij hq ?_ ?_
  · intro h
    exact neg_lt_neg (arc_heightDecreasesOn C hs hp (exit_mem_arc C i s) (arcPos_lt_exit C hp h))
  · intro k hk r hr h
    have hs' := hs.imp_right fun hi => hi.trans hk.le
    exact neg_lt_neg (arc_heightDecreasesOn C hs' (entrance_mem_arc C k s) hr
      (entrance_arcPos_lt C hr h))

theorem arc_eq_iff (hij : i < j) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    p = q ↔ p = pos C n i.succ s ∧ q = pos C n j.castSucc s ∧
      railSum C n s i.succ = railSum C n s j.castSucc := by
  have h := pos_eq_iff_railSum_eq C s (Fin.succ_le_castSucc_iff.mpr hij)
  constructor
  · rintro rfl
    have he : p = pos C n i.succ s ∧ p = pos C n j.castSucc s := by
      rcases lt_or_ge i (restartIndex R 0) with hi | hi
      · exact ((x_lt_or_shared C hi hij hp hq).resolve_left (lt_irrefl _)).2
      · exact ((height_lt_or_shared C (.inr hi) hij hp hq).resolve_left (lt_irrefl _)).2
    exact ⟨he.1, he.2, h.mp (he.1.symm.trans he.2)⟩
  · rintro ⟨hl, hr, he⟩
    exact hl.trans ((h.mpr he).trans hr.symm)

theorem arc_eq_iff_zero_rails (hij : i < j) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    p = q ↔ p = pos C n i.succ s ∧ q = pos C n j.castSucc s ∧
      ∀ k ∈ Ioo i j, rail C n k s = 0 := by
  rw [arc_eq_iff C hij hp hq, railSum_eq_iff_zero_rails C s (Fin.succ_le_castSucc_iff.mpr hij)]
  simp only [Fin.succ_le_castSucc_iff, mem_Ioo, and_imp]

theorem shared_arc_gap (hij : i < j) (hp : p ∈ arc C n i s) (hq : p ∈ arc C n j s) :
    j.val ≤ i.val + 2 := by
  have hz := ((arc_eq_iff_zero_rails C hij hp hq).mp rfl).2.2
  by_contra! h
  have h₁ := (Nat.lt_succ_self _).trans h
  let k : Fin (wingCount R n) := ⟨i.val + 1, h₁.trans j.isLt⟩
  let l : Fin (wingCount R n) := ⟨i.val + 2, h.trans j.isLt⟩
  have hkl : k < l := Nat.lt_succ_self _
  have hik : i < k := Nat.lt_succ_self _
  exact (zero_rails_separated C hkl (hz k ⟨hik, h₁⟩) (hz l ⟨hik.trans hkl, h⟩)).ne rfl

end CappedWing
end DelaunayStretch.LowerBound
