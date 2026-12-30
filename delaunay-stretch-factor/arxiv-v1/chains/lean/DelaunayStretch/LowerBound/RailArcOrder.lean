module

public import DelaunayStretch.LowerBound.FiniteLadders
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

def HeightDecreasesOn (O : Disk) (s : Side) (S : Set Pt) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → O.arcPos s p < O.arcPos s q → s.height q < s.height p

def XIncreasesOn (O : Disk) (s : Side) (S : Set Pt) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → O.arcPos s p < O.arcPos s q → x p < x q

def RightOfEntry (a : Pt) (S : Set Pt) : Prop :=
  ∀ ⦃p⦄, p ∈ S → p ≠ a → x a < x p

section Arc

variable {O : Disk} {s : Side} {a b : ℝ} {p q : Pt}

theorem heightDecreasesOn_arc (ha : 0 ≤ a) (hb : b ≤ π) :
    HeightDecreasesOn O s (O.arcPoint s '' Icc a b) := by
  have h := Icc_subset_Ioc ((neg_lt_zero.mpr pi_pos).trans_le ha) hb
  rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ htu
  rw [O.arcPos_arcPoint s (h ht), O.arcPos_arcPoint s (h hu)] at htu
  rw [O.height_arcPoint, O.height_arcPoint]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (cos_lt_cos_of_nonneg_of_le_pi (ha.trans ht.1) (hu.2.trans hb) htu) O.radius_pos) _

theorem xIncreasesOn_arc (ha : -(π / 2) ≤ a) (hb : b ≤ π / 2) :
    XIncreasesOn O s (O.arcPoint s '' Icc a b) := by
  have h : Icc a b ⊆ Ioc (-π) π :=
    Icc_subset_Ioc (by linarith only [ha, pi_pos]) (by linarith only [hb, pi_pos])
  rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ htu
  rw [O.arcPos_arcPoint s (h ht), O.arcPos_arcPoint s (h hu)] at htu
  rw [O.x_arcPoint, O.x_arcPoint]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (sin_lt_sin_of_lt_of_le_pi_div_two (ha.trans ht.1) (hu.2.trans hb) htu) O.radius_pos) _

theorem XIncreasesOn.rightOfEntry
    (h : XIncreasesOn O s (O.arcPoint s '' Icc (O.arcPos s p) (O.arcPos s q)))
    (hp : p ∈ O.circle) :
    RightOfEntry p (O.arcPoint s '' Icc (O.arcPos s p) (O.arcPos s q)) := by
  rintro _ ⟨t, ht, rfl⟩ hne
  have hl : O.arcPos s p < t := ht.1.lt_of_ne fun he =>
    hne (he ▸ O.arcPoint_arcPos s hp)
  have htπ : t ∈ Ioc (-π) π := ⟨(Complex.neg_pi_lt_arg _).trans hl,
    ht.2.trans (Complex.arg_le_pi _)⟩
  refine h ⟨_, left_mem_Icc.mpr (ht.1.trans ht.2), O.arcPoint_arcPos s hp⟩
    (mem_image_of_mem _ ht) ?_
  rwa [O.arcPos_arcPoint s htπ]

theorem strictAntiOn_arcPoint_x (O : Disk) (s : Side) :
    StrictAntiOn (fun t => x (O.arcPoint s t)) (Icc (π / 2) π) := by
  intro t ht u hu htu
  dsimp only
  rw [O.x_arcPoint, O.x_arcPoint, ← sin_pi_sub u, ← sin_pi_sub t]
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ O.radius_pos
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hu.2, pi_pos])
    (by linarith only [ht.1]) (sub_lt_sub_left htu _)

theorem rightOfEntry_of_exit (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (ha : 0 ≤ O.arcPos s p) (hx : x p < x q) :
    RightOfEntry p (O.arcPoint s '' Icc (O.arcPos s p) (O.arcPos s q)) := by
  rintro _ ⟨t, ht, rfl⟩ hne
  rcases le_total t (π / 2) with h | h
  · have hl : O.arcPos s p < t := ht.1.lt_of_ne fun he =>
      hne (he ▸ O.arcPoint_arcPos s hp)
    rw [← O.arcPoint_arcPos s hp, O.x_arcPoint, O.x_arcPoint]
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (sin_lt_sin_of_lt_of_le_pi_div_two ((neg_nonpos.mpr (half_pos pi_pos).le).trans ha)
        h hl) O.radius_pos) _
  · refine hx.trans_le ?_
    rw [← O.arcPoint_arcPos s hq]
    have hb : O.arcPos s q ≤ π := Complex.arg_le_pi _
    exact (strictAntiOn_arcPoint_x O s).antitoneOn ⟨h, ht.2.trans hb⟩ ⟨h.trans ht.2, hb⟩ ht.2

end Arc

def rootRightArc (R : ODERootData) : Set Pt :=
  (rootDisk R).arcPoint upper '' Icc 0 (2 * R.D)

theorem rootRightArc_eq (R : ODERootData) :
    rootRightArc R =
      (fun a => (rootDisk R).arcPoint upper (π / 2 - a)) '' Icc R.rootEnd (π / 2) := by
  rw [← image_image ((rootDisk R).arcPoint upper) (fun a => π / 2 - a), image_const_sub_Icc,
    sub_self, ODERootData.rootEnd, sub_sub_cancel]
  rfl

theorem rootRightArc_order (R : ODERootData) :
    HeightDecreasesOn (rootDisk R) upper (rootRightArc R) ∧
      XIncreasesOn (rootDisk R) upper (rootRightArc R) := by
  have ha : 0.092 < π / 2 - 2 * R.D := R.rootEnd_mem.1
  exact ⟨heightDecreasesOn_arc le_rfl (by linarith only [ha, pi_pos]),
    xIncreasesOn_arc (neg_nonpos.mpr (half_pos pi_pos).le) (by linarith only [ha])⟩

variable {R : ODERootData} {n i : ℕ} (C : LowerNumericCertificate R)

section Cells

variable (k : Fin (n + 1)) (hi : i < (meshes R n k).count) (s : Side)

theorem cellDisk_xIncreasesOn :
    XIncreasesOn (cellDisk C k hi) s
      (gateArc (cellDisk C k hi) (nodeGate R k i) (nodeGate R k (i + 1)) s) := by
  rw [gateArc, ← cellGate_endpoint_image C k hi s]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact strictMonoOn_cellGate_x C k hi s ha hb
    (((strictMonoOn_cellGate_arcPos C k hi s).lt_iff_lt ha hb).mp hab)

theorem cellDisk_rightOfEntry :
    RightOfEntry ((nodeGate R k i).endpoint s)
      (gateArc (cellDisk C k hi) (nodeGate R k i) (nodeGate R k (i + 1)) s) := by
  apply (cellDisk_xIncreasesOn C k hi s).rightOfEntry
  exact (nodeGate_crossesAxis C k hi.le).isChord (nodeGate_lt_radius C k hi) |>.on_circle s

theorem cellDisk_heightDecreasesOn (hs : sideSign s = meshSign k ∨ k ≠ 0) :
    HeightDecreasesOn (cellDisk C k hi) s
      (gateArc (cellDisk C k hi) (nodeGate R k i) (nodeGate R k (i + 1)) s) := by
  refine heightDecreasesOn_arc ?_ (Complex.arg_le_pi _)
  have ht := left_mem_Icc.mpr ((meshes R n k).node_strictMono (Nat.lt_succ_self i)).le
  rw [← cellGate_left, cellGate_arcPos C k hi ht, sub_nonneg]
  split
  · linarith only [((meshes R n k).angles C hi ht).1.2, pi_gt_three]
  · rename_i h
    have hk := hs.resolve_left h
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ j =>
      have hu := (cycle_angles C j hi ht).2.2
      exact hu.le.trans (by linarith only [pi_gt_three])

end Cells

section Switch

variable (j : Fin n)

include C in
theorem switchDisk_tied_arc :
    let s := shortSide j
    gateArc (switchDisk R j) (switchGate R j) (restartGate R j.succ) s =
      {(switchGate R j).endpoint s} :=
  (switchDisk_chords C j).1.gateArc_singleton _ ((switchDisk_endpoint_eq_iff C j _).mpr rfl)

theorem switchDisk_long_positions (R : ODERootData) (j : Fin n) :
    let s := shortSide (j.val + 1)
    let O := switchDisk R j
    O.arcPos s ((switchGate R j).endpoint s) ∈ Ioo 0 (π / 2) ∧
      π / 2 < O.arcPos s ((restartGate R j.succ).endpoint s) := by
  intro s O
  obtain ⟨hs, hf⟩ := switchDisk_arcPos R j s
  rw [hs, hf, switchRailArc_long]
  obtain ⟨ha, hb⟩ := R.switch_angles
  exact ⟨⟨by linarith only [ha.2, pi_gt_three], by linarith only [ha.1]⟩,
    by linarith only [hb.2]⟩

include C in
theorem switchDisk_arc_order (s : Side) :
    let O := switchDisk R j
    let S := gateArc O (switchGate R j) (restartGate R j.succ) s
    HeightDecreasesOn O s S ∧ RightOfEntry ((switchGate R j).endpoint s) S := by
  have hs : s = shortSide j ∨ s = shortSide (j.val + 1) := by
    cases s <;> by_cases h : Even j.val <;> simp [shortSide, Nat.even_add_one, h]
  dsimp only
  rcases hs with rfl | rfl
  · rw [switchDisk_tied_arc C j]
    simp [HeightDecreasesOn, RightOfEntry]
  · obtain ⟨ha, hb⟩ := switchDisk_chords C j
    have h := (switchDisk_long_positions R j).1.1.le
    exact ⟨heightDecreasesOn_arc h (Complex.arg_le_pi _),
      rightOfEntry_of_exit (ha.on_circle _) (hb.on_circle _) h (switchDisk_long_x C j).2⟩

end Switch

section Terminal

variable (n : ℕ)

theorem terminalDisk_entry_position (s : Side) :
    (terminalDisk C n).arcPos s ((restartGate R (Fin.last n)).endpoint s) ∈ Ioo 0 (π / 2) := by
  rw [(terminalDisk_arcPos C n s).1, terminalRailArc]
  have ha := wingTerminalControl_mem C n
  split
  · have h := (R.terminal_short_angles ha).1
    constructor <;> linarith only [h.1, h.2, pi_gt_three]
  · have h := (R.terminal_long_angles ha).1
    constructor <;> linarith only [h.1, h.2, pi_gt_three]

theorem terminalDisk_arc_order (s : Side) :
    let S := CappedWing.arc C n (Fin.last _) s
    HeightDecreasesOn (terminalDisk C n) s S ∧
      RightOfEntry ((restartGate R (Fin.last n)).endpoint s) S := by
  simp only [CappedWing.arc, CappedWing.disk_last, CappedWing.pos_gate, CappedWing.gate_last,
    Fin.succ_last, CappedWing.pos_last]
  have h := (terminalDisk_entry_position C n s).1.le
  exact ⟨heightDecreasesOn_arc h (Complex.arg_le_pi _),
    rightOfEntry_of_exit ((terminalDisk_pencil C n).chords.2.on_circle s) (rightTerminal_on C n)
      h (terminalDisk_rail_x C n s).2⟩

end Terminal

end DelaunayStretch.LowerBound
