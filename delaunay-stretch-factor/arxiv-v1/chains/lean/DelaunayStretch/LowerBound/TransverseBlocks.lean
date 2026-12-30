module

public import DelaunayStretch.LowerBound.TransverseMeshes
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)
  {s : Side} {p : Pt} {i : Fin (wingCount R n)}

include C in
theorem switch_long_lower_projection_pos (j : Fin n) :
    let s := shortSide (j.val + 1)
    0 < railProjection s (π / 2 - 0.4) ((switchGate R j).endpoint s)
      ((restartGate R j.succ).endpoint s) := by
  intro s
  let d := rightDisk (switchIndex R j)
  rw [← pos_switch_entrance C, ← pos_switch_exit C,
    railProjection_eq_projection C _ (entrance_mem_arc C d s) (exit_mem_arc C d s)]
  refine mul_pos ((twoWingChain C n).disk d).radius_pos ?_
  change 0 < (markedAngles C n d s).projection _
  rw [markedAngles_switch, switchRailArc_long]
  obtain ⟨hx, hy⟩ := R.switch_angles
  exact RailArc.lower_projection_pos (hy.2.trans (lt_trans (by norm_num) hx.1))
    (le_trans (by norm_num) hy.1.le) (hx.2.le.trans (by norm_num))

include C in
theorem long_switch_projection_bounds (j : Fin n) {L : ℝ}
    (hgap : 0.311 * L < 0.57 * switchRadius R j)
    (hm :
      let s := shortSide (j.val + 1)
      let a := (switchGate R j).endpoint s
      0 ≤ railProjection s (π / 2 - 0.4) p a ∧
        railProjection s (π / 4 + π / 2) p a ≤ 0.311 * L) :
    let s := shortSide (j.val + 1)
    let b := (restartGate R j.succ).endpoint s
    0 < railProjection s (π / 2 - 0.4) p b ∧ railProjection s (π / 4 + π / 2) p b < 0 := by
  intro s b
  let a := (switchGate R j).endpoint s
  rw [← railProjection_add s _ p a b, ← railProjection_add s (π / 4 + π / 2) p a b]
  refine ⟨add_pos_of_nonneg_of_pos hm.1 (switch_long_lower_projection_pos C j), ?_⟩
  have ht := switch_transverse_lt C j
  rw [neg_mul] at ht
  exact (add_lt_add (hm.2.trans_lt hgap) ht).trans_eq (add_neg_cancel _)

theorem cycle_transverse_gap (j : Fin n) :
    0.311 * (meshPortion C j.succ (shortSide (j.val + 1))).length <
      0.57 * switchRadius R j := by
  obtain ⟨_, hL, _, hr⟩ := cyclePortion_bounds C j
  have hw := R.cycleWidth_pos j
  calc
    _ < 0.311 * (0.395 * R.cycleWidth j) := mul_lt_mul_of_pos_left hL.2 (by norm_num)
    _ < 0.57 * (1.260 * R.cycleWidth j) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right repeat_transverse_pair hw
    _ < _ := mul_lt_mul_of_pos_left ((lt_div_iff₀ hw).mp hr.1) (by norm_num)

theorem cycle_long_mesh_switch_bounds (j : Fin n) (k : Fin (meshes R n j.succ).count)
    (hp : p ∈ arc C n (rightDisk (meshIndex R j.succ k)) (shortSide (j.val + 1))) :
    let s := shortSide (j.val + 1)
    let b := (restartGate R j.succ).endpoint s
    0 < railProjection s (π / 2 - 0.4) p b ∧ railProjection s (π / 4 + π / 2) p b < 0 :=
  long_switch_projection_bounds C j (cycle_transverse_gap C j)
    (cycle_long_mesh_suffix_bounds C j k hp)

theorem cycle_suffix_inTerminalCone (j : Fin n) (hp : p ∈ cycleRail C j s) :
    InTerminalCone s p ((restartGate R j.succ).endpoint s) := by
  rcases shortSide_cases j s with rfl | rfl
  · exact cycle_short_suffix_inTerminalCone C j hp
  rcases (mem_cycleRail_iff C j).mp hp with ⟨k, hk⟩ | h
  · obtain ⟨hl, ht⟩ := cycle_long_mesh_switch_bounds C j k hk
    exact ⟨hl.le, ht.le⟩
  · exact switch_suffix_inTerminalCone C j h

include C in
theorem cycle_inTerminalCone (j : Fin n) (s : Side) :
    InTerminalCone s ((restartGate R j.castSucc).endpoint s)
      ((restartGate R j.succ).endpoint s) :=
  cycle_suffix_inTerminalCone C j (entrance_mem_cycleRail C j s)

variable (hn : 0 < n)

theorem initial_meshPortion_length (s : Side) :
    (meshPortion C (n := n) 0 s).length + (meshPortion C (Fin.succ ⟨0, hn⟩) s).length =
      ∑ k, (initialBlock C hn).rail k s := by
  rw [initialBlock, WingBlock.join_total, meshBlock_total, meshBlock_total,
    meshPortion_length_frozen, meshPortion_length_frozen]

theorem initialBlock_transverse_gap :
    0.311 * ((meshPortion C (n := n) 0 lower).length +
      (meshPortion C (Fin.succ ⟨0, hn⟩) lower).length) < 0.57 * switchRadius R 0 := by
  rw [initial_meshPortion_length, ← first_switch_radius R hn]
  have hr := (C.initial_switch (initial_block_error C hn).width).1.1
  calc
    _ < 0.311 * 0.89 := mul_lt_mul_of_pos_left (initialBlock_length_bounds C hn).2.2 (by norm_num)
    _ < 0.57 * 0.590 := initial_transverse_pair
    _ < _ := mul_lt_mul_of_pos_left hr (by norm_num)

theorem prefix_long_switch_bounds (hi : i < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk i) lower)
    (hb : railLabel C n (lowerRightSupport C hn) ≤ railLabel C n p) :
    let b := (restartGate R (Fin.succ ⟨0, hn⟩)).endpoint lower
    0 < railProjection lower (π / 2 - 0.4) p b ∧
      railProjection lower (π / 4 + π / 2) p b < 0 := by
  let j : Fin n := ⟨0, hn⟩
  let q := (restartGate R (n := n) 0).endpoint lower
  let a := (switchGate R j).endpoint lower
  have h₁ := prefix_long_suffix_bounds C hn hi hp hb
  have h₂ := cycle_long_mesh_bounds C j
  refine long_switch_projection_bounds C j (initialBlock_transverse_gap C hn) ?_
  change 0 ≤ railProjection lower (π / 2 - 0.4) p a ∧
    railProjection lower (π / 4 + π / 2) p a ≤ _
  rw [← railProjection_add lower _ p q a, ← railProjection_add lower (π / 4 + π / 2) p q a,
    mul_add]
  exact ⟨add_nonneg h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

theorem prefix_upper_first_switch_inTerminalCone (hi : i < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk i) upper) :
    InTerminalCone upper p ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint upper) :=
  (prefix_short_suffix_inTerminalCone C hi hp).trans (cycle_inTerminalCone C ⟨0, hn⟩ upper)

theorem root_first_switch_inTerminalCone (hp : p ∈ rootHalf R upper)
    (hb : railLabel C n (upperRightSupport R) ≤ railLabel C n p) :
    InTerminalCone upper p ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint upper) := by
  have he : (rootRightGate R).endpoint upper ∈ arc C n (rightDisk 0) upper := by
    rw [arc_right]
    exact (CappedWing.root_endpoint_mem_arc_iff C 0 upper).mpr rfl
  exact (root_remainder_inTerminalCone C hn hp hb).trans
    (prefix_upper_first_switch_inTerminalCone C hn (meshes R n 0).count_pos he)

theorem supportTail_first_block_inTerminalCone (hp : p ∈ supportTail C hn s)
    (hle : railLabel C n p ≤ railLabel C n ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint s)) :
    InTerminalCone s p ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint s) := by
  rcases rightRail_cases C hp.1 with ⟨rfl, hr⟩ | ⟨i, hi⟩
  · exact root_first_switch_inTerminalCone C hn hr hp.2
  rcases lt_or_ge i (restartIndex R 0) with h | h
  · cases s with
    | upper => exact prefix_upper_first_switch_inTerminalCone C hn h hi
    | lower =>
      obtain ⟨hl, ht⟩ := prefix_long_switch_bounds C hn h hi hp.2
      exact ⟨hl.le, ht.le⟩
  let j : Fin n := ⟨0, hn⟩
  rcases le_or_gt i (switchIndex R j) with hj | hj
  · exact cycle_suffix_inTerminalCone C j ⟨i, ⟨h, (lt_restartIndex_succ_iff R j).mpr hj⟩, hi⟩
  have he := exit_mem_arc C (rightDisk (switchIndex R j)) s
  rw [pos_switch_exit] at he
  have hd := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono hj) he hi
  rw [dist_le_zero.mp (hd.trans (sub_nonpos.mpr hle))]
  exact InTerminalCone.refl _ _

end DelaunayStretch.LowerBound.TwoWingChain
