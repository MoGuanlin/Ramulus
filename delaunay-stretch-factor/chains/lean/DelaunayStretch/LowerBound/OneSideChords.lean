module

public import DelaunayStretch.LowerBound.CycleChords
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)
  {s : Side} {p q : Pt} {i l : Fin (wingCount R n)}

section Support

variable (hn : 0 < n)

def rightSupport : Side → Pt
  | upper => upperRightSupport R
  | lower => lowerRightSupport C hn

def supportTail (s : Side) : Set Pt :=
  {p ∈ rightRail C n s | railLabel C n (rightSupport C hn s) ≤ railLabel C n p}

theorem rightSupport_mem_rightRail (s : Side) : rightSupport C hn s ∈ rightRail C n s := by
  cases s
  · exact Or.inl (upperRightSupport_mem_rootHalf R)
  · exact lowerRightSupport_mem_rightRail C hn

theorem rightTerminal_mem_supportTail (s : Side) : rightTerminal R n ∈ supportTail C hn s := by
  refine ⟨rightTerminal_mem_rightRail C n s, ?_⟩
  rw [railLabel_rightTerminal C hn]
  exact (railLabel_mem C hn (fullRail_subset_railCurve C n s
    (Or.inr (rightSupport_mem_rightRail C hn s)))).2

theorem railLabel_bijOn_supportTail (s : Side) :
    BijOn (railLabel C n) (supportTail C hn s)
      (Icc (railLabel C n (rightSupport C hn s)) (twoWingChain C n).P) := by
  have hs : rightRail C n s ⊆ railCurve C n :=
    subset_union_right.trans (fullRail_subset_railCurve C n s)
  refine ⟨fun _ hp => ⟨hp.2, (railLabel_mem C hn (hs hp.1)).2⟩,
    (railLabel_bijOn C hn s).injOn.mono (fun _ h => Or.inr h.1), ?_⟩
  have h := (isPathConnected_rightRail C n s).isConnected.isPreconnected.intermediate_value
    (rightSupport_mem_rightRail C hn s) (rightTerminal_mem_rightRail C n s)
    ((continuousOn_railLabel C hn).mono hs)
  rw [railLabel_rightTerminal C hn] at h
  intro t ht
  obtain ⟨a, ha, rfl⟩ := h ht
  exact ⟨a, ⟨ha, ht.1⟩, rfl⟩

theorem rightRail_split_at_support (s : Side) :
    let b := rightSupport C hn s
    rightPrefix C n s b ∪ supportTail C hn s = rightRail C n s ∧
    rightPrefix C n s b ∩ supportTail C hn s = {b} := by
  intro b
  have hb := rightSupport_mem_rightRail C hn s
  constructor
  · refine Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1)) ?_
    intro a ha
    exact (le_total (railLabel C n a) (railLabel C n b)).imp
      (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)
  · ext a
    rw [mem_singleton_iff]
    refine ⟨fun h => ?_, fun e => e.symm ▸ ⟨⟨hb, le_rfl⟩, ⟨hb, le_rfl⟩⟩⟩
    exact (railLabel_bijOn C hn s).injOn (Or.inr h.1.1) (Or.inr hb)
      (le_antisymm h.1.2 h.2.2)

include hn in
theorem root_remainder_angle_mem (hp : p ∈ rootHalf R upper)
    (hb : railLabel C n (upperRightSupport R) ≤ railLabel C n p) :
    arcAngle C n (rootIndex _) upper p ∈ Icc R.rootEnd 0.60 := by
  have hs := rootHalf_subset_arc C n upper (upperRightSupport_mem_rootHalf R)
  have ha := (railLabel_le_iff_arcAngle_le C hn hs (rootHalf_subset_arc C n upper hp)).mp hb
  rw [arcAngle, arcAngle, disk_root, upperRightSupport_arcPos, sub_sub_cancel] at ha
  rw [arcAngle, disk_root]
  exact ⟨sub_le_sub_left (mem_rootHalf_iff.mp hp).2.2 _, ha⟩

theorem lowerSupport_suffix_order (hp : p ∈ arc C n (rightDisk i) lower)
    (hb : railLabel C n (lowerRightSupport C hn) ≤ railLabel C n p) :
    lowerSupportIndex C hn ≤ i ∧
      (lowerSupportIndex C hn = i → π / 2 - 1.08 ≤ (CappedWing.disk C n i).arcPos lower p) := by
  have hs := lowerRightSupport_mem_arc C hn
  rw [← arc_right C] at hs
  constructor
  · by_contra! h
    have hd := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hp hs
    have he := dist_le_zero.mp (hd.trans (sub_nonpos.mpr hb))
    have hx := ((arc_eq_iff C (rightDisk_strictMono h) hp hs).mp he).2.1
    rw [rightDisk_castSucc, pos_right] at hx
    have ha := lowerRightSupport_arcPos C hn
    rw [hx] at ha
    have ht := lowerRightSupport_position C hn
    rw [CappedWing.arcInterval, interior_Icc] at ht
    exact ht.1.ne ha
  · intro h
    subst i
    rw [railLabel_le_iff_arcPos_le C hn hs hp, disk_right, lowerRightSupport_arcPos] at hb
    exact hb

theorem initial_lower_suffix_angle (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n (rightDisk i) lower)
    (hb : railLabel C n (lowerRightSupport C hn) ≤ railLabel C n p) :
    arcAngle C n (rightDisk i) lower p ∈ Ioo 0.87 1.10 := by
  obtain ⟨ho, he⟩ := lowerSupport_suffix_order C hn hp hb
  rw [arc_right] at hp
  rw [arcAngle, disk_right]
  have ht := ((CappedWing.mem_arc_iff C).mp hp).2
  exact ⟨(CappedWing.initial_lower_angle C hn hi ht).1,
    ((lowerSupport_bounds C hn hi ht).2 ho he).1⟩

theorem initial_mesh_angle_mem (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n (rightDisk i) s)
    (hb : railLabel C n (rightSupport C hn s) ≤ railLabel C n p) :
    arcAngle C n (rightDisk i) s p ∈ Icc 0.092 1.10 := by
  cases s with
  | upper =>
    rw [arc_right] at hp
    rw [arcAngle, disk_right]
    have ha := CappedWing.initial_upper_angle C hn hi ((CappedWing.mem_arc_iff C).mp hp).2
    exact ⟨le_trans (by norm_num) ha.1.le, ha.2.le.trans (by norm_num)⟩
  | lower =>
    have ha := initial_lower_suffix_angle C hn hi hp hb
    exact ⟨le_trans (by norm_num) ha.1.le, ha.2.le⟩

include hn in
theorem root_remainder_excess_060 (hp : p ∈ rootHalf R upper) (hq : q ∈ rootHalf R upper)
    (hb : railLabel C n (upperRightSupport R) ≤ railLabel C n p)
    (hpq : railLabel C n p ≤ railLabel C n q) : 0 ≤ railExcess C n upper 0.60 p q := by
  have hs := rootHalf_subset_arc C n upper
  exact ordinary_subarc_excess_060 C hn (hs hp) (hs hq) hpq
    (R.rootEnd_mem.1.le.trans (root_remainder_angle_mem C hn hq (hb.trans hpq)).1)
    ((root_remainder_angle_mem C hn hp hb).2.trans (by norm_num))

private theorem initial_subarc_excess_060 (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ arc C n (rightDisk i) s)
    (hb : railLabel C n (rightSupport C hn s) ≤ railLabel C n p)
    (hpq : railLabel C n p ≤ railLabel C n q) : 0 ≤ railExcess C n s 0.60 p q :=
  ordinary_subarc_excess_060 C hn hp hq hpq
    (initial_mesh_angle_mem C hn hi hq (hb.trans hpq)).1
    (initial_mesh_angle_mem C hn hi hp hb).2

theorem initial_mesh_excess_060 (hi : i < switchIndex R ⟨0, hn⟩)
    (hl : l < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ arc C n (rightDisk l) s)
    (hb : railLabel C n (rightSupport C hn s) ≤ railLabel C n p)
    (hpq : railLabel C n p ≤ railLabel C n q) : 0 ≤ railExcess C n s 0.60 p q := by
  refine right_excess_of_prefixes C hn hp hq hpq
    (fun _ ha => initial_subarc_excess_060 C hn hi hp ha hb) ?_
  intro m hm a ha
  have he := entrance_mem_arc C (rightDisk m) s
  have hpe := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono hm.1) hp he
  refine initial_subarc_excess_060 C hn (hm.2.trans_lt hl) he ha
    (hb.trans (sub_nonneg.mp (dist_nonneg.trans hpe))) ?_
  rw [railLabel_tag C hn]
  exact (railLabel_mem_arc C hn ha).1

end Support

theorem prefix_start_excess_060 (hn : 2 ≤ n) (hi : i < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk i) s) (hq : q ∈ rightRail C n s)
    (hb : railLabel C n (rightSupport C (by omega : 0 < n) s) ≤ railLabel C n p)
    (hpq : railLabel C n p ≤ railLabel C n q) : 0 ≤ railExcess C n s 0.60 p q := by
  have hn' : 0 < n := by omega
  have h₀ := break_lt_first_switch R hn'
  obtain ⟨l, _, hl⟩ := exists_rightDisk_of_railLabel_le C hn' hp hq hpq
  rcases lt_or_ge l (restartIndex R 0) with h | h
  · exact initial_mesh_excess_060 C hn' (hi.trans h₀) (h.trans h₀) hp hl hb hpq
  have ht : q ∈ restartTail C 0 s := ⟨l, h, hl⟩
  have he := entrance_mem_arc C (rightDisk (restartIndex R (n := n) 0)) s
  rw [pos_restart_entrance] at he
  have hpe := dist_le_railLabel_sub_of_lt C hn' (rightDisk_strictMono hi) hp he
  rw [← railExcess_add C n s 0.60 p ((restartGate R (n := n) 0).endpoint s) q]
  exact add_nonneg (initial_mesh_excess_060 C hn' (hi.trans h₀) h₀ hp he hb
    (sub_nonneg.mp (dist_nonneg.trans hpe))) (restartTail_excess_060 C hn 0 hn' ht)

theorem root_start_excess_060 (hn : 2 ≤ n) (hp : p ∈ rootHalf R upper)
    (hq : q ∈ rightRail C n upper)
    (hb : railLabel C n (upperRightSupport R) ≤ railLabel C n p)
    (hpq : railLabel C n p ≤ railLabel C n q) : 0 ≤ railExcess C n upper 0.60 p q := by
  have hn' : 0 < n := by omega
  rcases hq with hr | hw
  · exact root_remainder_excess_060 C hn' hp hr hb hpq
  obtain ⟨l, hl⟩ := mem_iUnion.mp hw
  rw [← arc_right C] at hl
  have he := root_endpoint_mem_rootHalf R upper
  have hs := rootHalf_subset_arc C n upper
  have hpe : railLabel C n p ≤ railLabel C n ((rootRightGate R).endpoint upper) := by
    rw [railLabel_le_iff_arcPos_le C hn' (hs hp) (hs he), disk_root, (rootDisk_arcPos R _).2]
    exact (mem_rootHalf_iff.mp hp).2.2
  have hlt : rootIndex _ < rightDisk l := (Fin.natAdd_lt_natAdd_iff _).mpr l.succ_pos
  have heq := dist_le_railLabel_sub_of_lt C hn' hlt (hs he) hl
  have h₀ : (rootRightGate R).endpoint upper ∈ arc C n (rightDisk 0) upper := by
    rw [arc_right]
    exact (CappedWing.root_endpoint_mem_arc_iff C 0 upper).mpr rfl
  rw [← railExcess_add C n upper 0.60 p ((rootRightGate R).endpoint upper) q]
  exact add_nonneg (root_remainder_excess_060 C hn' hp he hb hpe)
    (prefix_start_excess_060 C hn (meshes R n 0).count_pos h₀ (Or.inr hw)
      (hb.trans hpe) (sub_nonneg.mp (dist_nonneg.trans heq)))

theorem rightRail_cases (hp : p ∈ rightRail C n s) :
    (s = upper ∧ p ∈ rootHalf R upper) ∨ ∃ i, p ∈ arc C n (rightDisk i) s := by
  simp only [arc_right, ← mem_iUnion]
  cases s with
  | upper => exact hp.imp_left fun h => ⟨rfl, h⟩
  | lower => exact Or.inr (by rwa [rightRail_lower_eq_iUnion] at hp)

theorem supportTail_start_chord (hn : 2 ≤ n) (hp : p ∈ supportTail C (by omega : 0 < n) s)
    (hq : q ∈ rightRail C n s) (hpq : railLabel C n p ≤ railLabel C n q) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  rcases rightRail_cases C hp.1 with ⟨rfl, hr⟩ | ⟨i, hi⟩
  · exact chord_of_railExcess_nonneg C hpq (root_start_excess_060 C hn hr hq hp.2 hpq)
  rcases lt_or_ge i (restartIndex R 0) with h | h
  · exact chord_of_railExcess_nonneg C hpq (prefix_start_excess_060 C hn h hi hq hp.2 hpq)
  exact restartTail_start_chord C hn 0 ⟨i, h, hi⟩ hq hpq

theorem supportTail_chordBound (hn : 2 ≤ n) (s : Side) :
    ChordBound C n (supportTail C (by omega : 0 < n) s) :=
  ChordBound.of_le C fun _ hp _ hq => supportTail_start_chord C hn hp hq.1

theorem supportTail_chord_to_terminal (hn : 2 ≤ n)
    (hp : p ∈ supportTail C (by omega : 0 < n) s) :
    railK * ((twoWingChain C n).P - railLabel C n p) ≤ dist p (rightTerminal R n) := by
  have hn' : 0 < n := by omega
  have h := supportTail_chordBound C hn s hp (rightTerminal_mem_supportTail C hn' s)
  have hl := (railLabel_mem C hn' (fullRail_subset_railCurve C n s (Or.inr hp.1))).2
  rwa [railLabel_rightTerminal C hn', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)] at h

end DelaunayStretch.LowerBound.TwoWingChain
