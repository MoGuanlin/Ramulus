module

public import DelaunayStretch.LowerBound.RailWingOrder
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

theorem abs_x_sub_le_dist (p q : Pt) : |x p - x q| ≤ dist p q := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le p q 0

theorem abs_y_sub_le_dist (p q : Pt) : |y p - y q| ≤ dist p q := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le p q 1

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

theorem break_lt_first_switch (R : ODERootData) (hn : 0 < n) :
    restartIndex R 0 < switchIndex R ⟨0, hn⟩ :=
  restartIndex_lt_switchIndex R (⟨0, hn⟩ : Fin n)

theorem rootRightGate_upper_x (R : ODERootData) :
    x ((rootRightGate R).endpoint upper) ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · rw [rootRightGate_upper]
    exact mul_pos (mul_pos two_pos R.D_mem.1) (by linarith only [R.sin_D_query_bounds.1])
  · rw [← rootDisk_right_arcPoint, Disk.x_arcPoint]
    change 0 + 1 * sin (rootPos R upper) ≤ 1
    rw [zero_add, one_mul]
    exact sin_le_one _

theorem first_switch_lower_x (R : ODERootData) (hn : 0 < n) :
    x ((switchGate R ⟨0, hn⟩).endpoint lower) =
      (frozenInitialBlock R hn).longX R.D (-R.D) R.p := by
  rw [switchGate_eq, PlanarGate.endpoint, PlanarGate.x_line]
  have h : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
  simp [planarGate, x, switchInput, h, frozenInitialBlock, advance, rightRoot, RailState.longX]
  ring

theorem first_switch_radius (R : ODERootData) (hn : 0 < n) :
    (frozenInitialBlock R hn).switchRadius R.s = switchRadius R 0 := by
  change (cycleMesh R ⟨0, hn⟩).frozenEnd.h / R.s = _
  rw [(switch_widths R ⟨0, hn⟩).1, mul_div_cancel_right₀ _ R.s_mem.1.ne']

include C in
theorem switchDisk_long_x_at (j : Fin n) (A : ℝ) :
    let s := shortSide (j.val + 1)
    x ((switchDisk R j).arcPoint s (π / 2 - A)) =
      x ((switchGate R j).endpoint s) + switchRadius R j * (cos A - cos R.switchArc.start) := by
  intro s
  rw [← Disk.arcPoint_arcPos _ s ((switchDisk_chords C j).1.on_circle s),
    (switchDisk_arcPos R j s).1, switchRailArc_long, Disk.x_arcPoint, Disk.x_arcPoint,
    sin_pi_div_two_sub, sin_pi_div_two_sub,
    show (switchDisk R j).radius = switchRadius R j from rfl]
  ring

namespace CappedWing

variable {i j : Fin (wingCount R n)} {s : Side} {p q : Pt}

theorem arc_switch (j : Fin n) (s : Side) :
    arc C n (switchIndex R j) s =
      gateArc (switchDisk R j) (switchGate R j) (restartGate R j.succ) s := by
  rw [arc, (switch_occurrence C j).2, switchIndex_succ, pos_gate, gate_switch, pos_gate,
    gate_restart]
  rfl

theorem railSum_first_switch (hn : 0 < n) (s : Side) :
    railSum C n s (switchIndex R ⟨0, hn⟩).castSucc = ∑ k, (initialBlock C hn).rail k s := by
  rw [railSum_castSucc, WingBlock.railSum_eq, (switch_occurrence C _).1, rightWingBlock_entry,
    ← WingBlock.railSum_last, WingBlock.railSum_eq, initialBlock_entry, ← initialBlock_exit C hn]
  rfl

theorem dist_through_arc_le_railSum {b : Fin (wingCount R n + 1)} (hib : i.succ ≤ b)
    (hp : p ∈ arc C n i s) :
    dist ((rootRightGate R).endpoint s) p + dist p (pos C n b s) ≤ railSum C n s b := by
  have hl := dist_add_remaining_le C s (Fin.zero_le i.castSucc)
  have hr := dist_add_remaining_le C s hib
  rw [pos_zero, remaining_zero, remaining_step] at hl
  rw [remaining] at hr
  refine (add_le_add (dist_triangle _ (pos C n i.castSucc s) _)
    (dist_triangle _ (pos C n i.succ s) _)).trans ?_
  linarith only [hl, hr, dist_add_dist_le_rail C hp]

theorem initial_upper_dist_le (hn : 0 < n) (hi : i ≤ switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i upper) :
    dist ((rootRightGate R).endpoint upper) p ≤ (frozenInitialBlock R hn).shortLength R.D := by
  have hz : rail C n (switchIndex R ⟨0, hn⟩) upper = 0 :=
    (rail_eq_zero_iff_switch C _ _).mpr ⟨⟨0, hn⟩, rfl, by simp [shortSide]⟩
  have h := dist_through_arc_le_railSum C (Fin.succ_le_succ_iff.mpr hi) hp
  rw [railSum_succ, hz, add_zero, railSum_first_switch, initialBlock_total, ite_eq_left rfl] at h
  exact (le_add_of_nonneg_right dist_nonneg).trans h

theorem initial_lower_dist_lt (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i lower) : dist (rootW R) p < 0.89 := by
  have h := dist_through_arc_le_railSum C (Fin.succ_le_castSucc_iff.mpr hi) hp
  rw [rootRightGate_lower, railSum_first_switch] at h
  exact (le_add_of_nonneg_right dist_nonneg).trans_lt (h.trans_lt
    (initialBlock_length_bounds C hn).2.2)

theorem initial_lower_y_mem (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i lower) : y p + R.y₀ ∈ Ioo (-1.89 : ℝ) (-0.11) := by
  have hd := initial_lower_dist_lt C hn hi hp
  obtain ⟨hl, hu⟩ := abs_lt.mp ((abs_y_sub_le_dist _ _).trans_lt hd)
  rw [show y (rootW R) = -1 - R.y₀ from rfl] at hl hu
  constructor <;> linarith only [hl, hu]

theorem first_switch_lower_x_lt (hn : 0 < n)
    (hp : p ∈ arc C n (switchIndex R ⟨0, hn⟩) lower) : x p + 0.064 < 1.25 := by
  rw [arc_switch, switchDisk_gateArc] at hp
  obtain ⟨A, _, rfl⟩ := hp
  have hx := switchDisk_long_x_at C (⟨0, hn⟩ : Fin n) A
  simp only [shortSide, Nat.zero_add, Nat.not_even_one, ite_false, first_switch_lower_x] at hx
  have hb := (C.right_x_bounds (initial_block_error C hn) A).2
  rw [first_switch_radius] at hb
  rw [hx]
  exact hb

theorem arc_x_through_first_switch (hn : 0 < n) (hi : i ≤ switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i s) : x p + 0.064 < 1.25 := by
  cases s with
  | upper =>
    have hd := initial_upper_dist_le C hn hi hp
    have hx := (abs_sub_le_iff.mp ((abs_x_sub_le_dist _ _).trans hd)).2
    linarith only [hx, (rootRightGate_upper_x R).2,
      (C.right_x_bounds (initial_block_error C hn) 0).1]
  | lower =>
    rcases hi.eq_or_lt with rfl | hi
    · exact first_switch_lower_x_lt C hn hp
    have hd := initial_lower_dist_lt C hn hi hp
    have hx := (abs_sub_lt_iff.mp ((abs_x_sub_le_dist _ _).trans_lt hd)).2
    rw [show x (rootW R) = 0 from rfl] at hx
    linarith only [hx]

theorem arc_x_lt (hn : 0 < n) (hp : p ∈ arc C n i s) : x p < 1.25 := by
  rcases le_or_gt i (switchIndex R ⟨0, hn⟩) with hi | hi
  · linarith only [arc_x_through_first_switch C hn hi hp]
  have hj := Fin.succ_le_castSucc_iff.mpr hi
  rw [switchIndex_succ, Fin.castSucc_le_castSucc_iff] at hj
  have hd := dist_through_arc_first_switch_lt C hn hj hp
  have he := arc_x_through_first_switch C hn le_rfl (exit_mem_arc C _ s)
  rw [switchIndex_succ, pos_gate, gate_restart] at he
  have hx := (abs_sub_le_iff.mp (abs_x_sub_le_dist
    ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint s) p)).2
  linarith only [he, hd, hx, dist_nonneg (x := p) (y := rightTerminal R n)]

theorem root_endpoint_mem_arc_iff (i : Fin (wingCount R n)) (s : Side) :
    (rootRightGate R).endpoint s ∈ arc C n i s ↔ i = 0 := by
  rw [← pos_zero C n, ← Fin.castSucc_zero (n := wingCount R n)]
  refine ⟨fun hp => ?_, fun he => he.symm ▸ entrance_mem_arc C 0 s⟩
  rcases (Fin.zero_le i).eq_or_lt with h | hi
  · exact h.symm
  have he := ((arc_eq_iff C hi (entrance_mem_arc C 0 s) hp).mp rfl).1
  obtain ⟨j, hj, _⟩ := (rail_eq_zero_iff_switch C 0 s).mp ((rail_eq_zero_iff C n 0 s).mpr he)
  exact ((restartIndex_lt_switchIndex R j).not_ge (hj.ge.trans (Fin.zero_le _))).elim

theorem arc_x_pos_or_root (hp : p ∈ arc C n i s) :
    0 < x p ∨ i = 0 ∧ s = lower ∧ p = rootW R := by
  have hx := rightOfEntry_of_le C (Fin.zero_le i) s
  rw [Fin.castSucc_zero, pos_zero] at hx
  rcases eq_or_ne p ((rootRightGate R).endpoint s) with rfl | h
  · cases s with
    | upper => exact Or.inl (rootRightGate_upper_x R).1
    | lower => exact Or.inr ⟨(root_endpoint_mem_arc_iff C i lower).mp hp, rfl,
        rootRightGate_lower R⟩
  · left
    refine lt_of_le_of_lt ?_ (hx hp h)
    cases s with
    | upper => exact (rootRightGate_upper_x R).1.le
    | lower => rw [rootRightGate_lower]; exact le_rfl

theorem height_le_entrance_of_le (hs : s = upper ∨ restartIndex R 0 ≤ i) (hij : i ≤ j)
    (hp : p ∈ arc C n j s) : s.height p ≤ s.height (pos C n i.castSucc s) := by
  rcases hij.eq_or_lt with rfl | hij
  · rcases eq_or_ne p (pos C n i.castSucc s) with rfl | h
    · exact le_rfl
    exact (arc_heightDecreasesOn C hs (entrance_mem_arc C i s) hp
      (entrance_arcPos_lt C hp h)).le
  rcases height_lt_or_shared C hs hij (entrance_mem_arc C i s) hp with h | ⟨he, _⟩
  · exact h.le
  · exact (congrArg s.height he).ge

theorem arc_height_pos_or_terminal (hn : 0 < n) (hp : p ∈ arc C n i s) :
    0 < s.height p ∨ i = Fin.last _ ∧ p = rightTerminal R n := by
  by_cases hs : s = upper ∨ restartIndex R 0 ≤ i
  · rcases eq_or_ne p (pos C n i.succ s) with rfl | h
    · cases i using Fin.lastCases with
      | last => exact Or.inr ⟨rfl, by rw [Fin.succ_last, pos_last]⟩
      | cast k =>
        rw [← Fin.castSucc_succ, pos_gate]
        exact Or.inl ((pencil C n k.succ).crosses.height_endpoint s)
    exact Or.inl ((pos_height C n i.succ s).trans_lt
      (arc_heightDecreasesOn C hs hp (exit_mem_arc C i s) (arcPos_lt_exit C hp h)))
  obtain ⟨hs, hi⟩ := not_or.mp hs
  cases s with
  | upper => exact (hs rfl).elim
  | lower =>
    have hj := (lt_of_not_ge hi).trans (break_lt_first_switch R hn)
    have hy := (initial_lower_y_mem C hn hj hp).2
    exact Or.inl (neg_pos.mpr (by linarith only [hy, R.y₀_mem.1] : y p < 0))

theorem arc_height_nonneg (hn : 0 < n) (hp : p ∈ arc C n i s) : 0 ≤ s.height p := by
  rcases arc_height_pos_or_terminal C hn hp with h | ⟨_, rfl⟩
  · exact h.le
  · exact ((s.height_eq_zero_iff _).mpr (rightTerminal_axis C n)).ge

theorem arc_axis_iff (hn : 0 < n) (hp : p ∈ arc C n i s) :
    y p = 0 ↔ i = Fin.last _ ∧ p = rightTerminal R n := by
  constructor
  · intro h
    exact (arc_height_pos_or_terminal C hn hp).resolve_left ((s.height_eq_zero_iff p).mpr h).not_gt
  · rintro ⟨_, rfl⟩
    exact rightTerminal_axis C n

theorem arc_y_mem (hn : 0 < n) (hp : p ∈ arc C n i s) :
    y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  have h := arc_height_nonneg C hn hp
  cases s with
  | upper =>
    have he := height_le_entrance_of_le C (.inl rfl) (Fin.zero_le i) hp
    rw [Fin.castSucc_zero, pos_zero, ← rootDisk_right_arcPoint, Disk.height_arcPoint] at he
    change y p ≤ -R.y₀ + 1 * cos (rootPos R upper) at he
    change 0 ≤ y p at h
    exact ⟨by linarith only [h, R.y₀_mem.1], by linarith only [he, cos_le_one (rootPos R upper)]⟩
  | lower =>
    change 0 ≤ -y p at h
    refine ⟨?_, by linarith only [h, R.y₀_mem.2]⟩
    have hj := break_lt_first_switch R hn
    rcases lt_or_ge i (restartIndex R 0) with hi | hi
    · linarith only [(initial_lower_y_mem C hn (hi.trans hj) hp).1]
    have he := height_le_entrance_of_le C (.inr le_rfl) hi hp
    have hq := (initial_lower_y_mem C hn hj (entrance_mem_arc C _ lower)).1
    simp only [Side.height, neg_le_neg_iff] at he
    linarith only [he, hq]

theorem arc_coordinate_bounds (hn : 0 < n) (hp : p ∈ arc C n i s) :
    x p ∈ Ico (0 : ℝ) 1.25 ∧ y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  refine ⟨⟨?_, arc_x_lt C hn hp⟩, arc_y_mem C hn hp⟩
  rcases arc_x_pos_or_root C hp with hx | ⟨_, _, rfl⟩
  · exact hx.le
  · exact le_rfl

theorem opposite_arc_eq_iff (hn : 0 < n) (hp : p ∈ arc C n i upper) (hq : q ∈ arc C n j lower) :
    p = q ↔ i = Fin.last _ ∧ j = Fin.last _ ∧ p = rightTerminal R n ∧ q = rightTerminal R n := by
  constructor
  · rintro rfl
    have hu : 0 ≤ y p := arc_height_nonneg C hn hp
    have hl : 0 ≤ -y p := arc_height_nonneg C hn hq
    have hy := le_antisymm (neg_nonneg.mp hl) hu
    obtain ⟨hi, he⟩ := (arc_axis_iff C hn hp).mp hy
    exact ⟨hi, ((arc_axis_iff C hn hq).mp hy).1, he, he⟩
  · rintro ⟨_, _, rfl, rfl⟩
    rfl

theorem terminal_mem_arc (n : ℕ) (s : Side) :
    rightTerminal R n ∈ arc C n (Fin.last _) s := by
  simpa only [Fin.succ_last, pos_last] using exit_mem_arc C (n := n) (Fin.last _) s

theorem terminal_mem_arc_iff (hn : 0 < n) (i : Fin (wingCount R n)) (s : Side) :
    rightTerminal R n ∈ arc C n i s ↔ i = Fin.last _ := by
  refine ⟨fun hp => ((arc_axis_iff C hn hp).mp (rightTerminal_axis C n)).1, ?_⟩
  rintro rfl
  exact terminal_mem_arc C n s

theorem sides_inter (hn : 0 < n) :
    (⋃ i, arc C n i upper) ∩ (⋃ i, arc C n i lower) = {rightTerminal R n} := by
  ext p
  simp only [mem_inter_iff, mem_iUnion, mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hp⟩, ⟨j, hq⟩⟩
    exact ((opposite_arc_eq_iff C hn hp hq).mp rfl).2.2.1
  · rintro rfl
    exact ⟨⟨_, terminal_mem_arc C n upper⟩, ⟨_, terminal_mem_arc C n lower⟩⟩

end CappedWing
end DelaunayStretch.LowerBound
