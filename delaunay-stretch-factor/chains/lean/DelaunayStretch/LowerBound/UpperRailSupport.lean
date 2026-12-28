module

public import DelaunayStretch.LowerBound.RailSupportValues
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

def meshStartIndex (R : ODERootData) : Fin (n + 1) → Fin (wingCount R n) :=
  Fin.cases 0 (fun j => restartIndex R j.castSucc)

theorem meshStartIndex_level (k : Fin (n + 1)) :
    (rightWingBlock C n).level (meshStartIndex R k) = (meshBlock C k).entry := by
  cases k using Fin.cases with
  | zero => exact (rightWingBlock_entry C n).trans (prefixBlock_entry C n).symm
  | succ j => exact (rightWingBlock_level_restart C j.castSucc).trans (cycleBlock_entry C j).symm

namespace CappedWing

variable {i : Fin (wingCount R n)} {s : Side} {p : Pt} {t : ℝ}

theorem mesh_occurrence (k : Fin (n + 1)) (j : Fin (meshes R n k).count)
    (hi : i.val = (meshStartIndex R k).val + j.val) :
    disk C n i = cellDisk C k j.isLt ∧ gate C n i = nodeGate R k j ∧
      ∀ s, pos C n i.succ s = (nodeGate R k (j.val + 1)).endpoint s := by
  let B := rightWingBlock C n
  let M := meshBlock C k
  have h : B.AllSteps fun A O T =>
      ∃ b, B.level b.castSucc = A ∧ B.disk b = O ∧ B.level b.succ = T :=
    fun b => ⟨b, rfl, rfl, rfl⟩
  have steps := ((rightWingBlock_allSteps C n _).mp h).1 k
  have levels (a : Fin ((meshes R n k).count + 1)) :
      ∃ b, b.val = (meshStartIndex R k).val + a.val ∧ B.level b = M.level a := by
    induction a using Fin.induction with
    | zero => exact ⟨meshStartIndex R k, rfl, meshStartIndex_level C k⟩
    | succ a ih =>
      obtain ⟨b, hb, he⟩ := ih
      obtain ⟨l, hl, _, ht⟩ := steps a
      have hbl : b = l.castSucc := B.contacts.injective
        (congrArg (fun A => x A.gate.contact) (he.trans hl.symm))
      subst b
      exact ⟨l.succ, congrArg Nat.succ hb, ht⟩
  obtain ⟨b, hb, he⟩ := levels j.castSucc
  obtain ⟨l, hl, ho, ht⟩ := steps j
  have hbl : b = l.castSucc := B.contacts.injective
    (congrArg (fun A => x A.gate.contact) (he.trans hl.symm))
  subst b
  have hil : i = l.castSucc := Fin.ext (hi.trans hb.symm)
  rw [hil, disk_castSucc, ← Fin.castSucc_succ]
  refine ⟨ho, congrArg WingLevel.gate hl, fun s => ?_⟩
  rw [pos_gate]
  exact congrArg (fun A => A.gate.endpoint s) ht

theorem initial_mesh (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩) :
    ∃ k : Fin (n + 1), k.val ≤ 1 ∧ ∃ j : Fin (meshes R n k).count,
      i.val = (meshStartIndex R k).val + j.val := by
  rcases lt_or_ge i (restartIndex R 0) with h | h
  · exact ⟨0, Nat.zero_le _, ⟨i.val, h⟩, (Nat.zero_add _).symm⟩
  let k := Fin.succ (⟨0, hn⟩ : Fin n)
  have hl : (meshStartIndex R k).val ≤ i.val := h
  have hu : i.val < (meshStartIndex R k).val + (meshes R n k).count := hi
  exact ⟨k, le_rfl, ⟨i.val - (meshStartIndex R k).val, by omega⟩, (Nat.add_sub_of_le hl).symm⟩

def arcInterval (n : ℕ) (i : Fin (wingCount R n)) (s : Side) : Set ℝ :=
  let O := disk C n i
  Icc (O.arcPos s (pos C n i.castSucc s)) (O.arcPos s (pos C n i.succ s))

theorem mesh_arcInterval (k : Fin (n + 1)) (j : Fin (meshes R n k).count)
    (hi : i.val = (meshStartIndex R k).val + j.val) (s : Side) :
    let M := meshes R n k
    arcInterval C n i s =
      (fun θ => (cellDisk C k j.isLt).arcPos s ((cellGate R k j θ).endpoint s)) ''
        Icc (M.node j) (M.node (j.val + 1)) := by
  intro M
  obtain ⟨ho, ha, hb⟩ := mesh_occurrence C k j hi
  rw [arcInterval, pos_gate, ho, ha, hb]
  have he := (continuousOn_cellGate_arcPos C k j.isLt s).image_Icc_of_monotoneOn
    (M.node_strictMono (Nat.lt_succ_self j.val)).le
    (strictMonoOn_cellGate_arcPos C k j.isLt s).monotoneOn
  rw [cellGate_left, cellGate_right] at he
  exact he.symm

theorem initial_angle (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩)
    (ht : t ∈ arcInterval C n i s) :
    ∃ θ ∈ Icc (-R.D) R.p, ∃ z, |arcsin z - arcsin (R.sigma θ)| < 0.001 ∧
      π / 2 - t = railAngle s θ z := by
  obtain ⟨k, hk, j, hj⟩ := initial_mesh hn hi
  rw [mesh_arcInterval C k j hj] at ht
  obtain ⟨θ, hθ, rfl⟩ := ht
  let M := meshes R n k
  refine ⟨θ, M.domain (M.cell_subset j.isLt hθ), M.control j θ, M.angle_error C j.isLt hθ, ?_⟩
  have he : meshSign k = 1 := by rw [meshSign, Nat.sub_eq_zero_of_le hk, pow_zero]
  dsimp only
  rw [cellGate_arcPos C k j.isLt hθ, sub_sub_cancel, ← railAngle_signed (abs_meshSign k),
    he, one_mul]

theorem initial_upper_angle (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩)
    (ht : t ∈ arcInterval C n i upper) : π / 2 - t ∈ Ioo (0.27 : ℝ) 0.34 := by
  obtain ⟨θ, hθ, z, hz, he⟩ := initial_angle C hn hi ht
  rw [he, railAngle, sideSign, one_mul]
  exact (C.initial_angles hθ hz.le).1

end CappedWing

theorem strictAntiOn_normalValue_arcPoint (O : Disk) (s : Side) (R : ODERootData)
    (B : ℝ) {a b : ℝ} (h : ∀ t ∈ Icc a b, π / 2 - t - B ∈ Ioo (-π) 0) :
    StrictAntiOn (fun t => normalValue R s B (O.arcPoint s t)) (Icc a b) := by
  have hd := hasDerivAt_normalValue_arcPoint O s R B
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) ?_
  intro t ht
  obtain ⟨hl, hu⟩ := h t (interior_subset ht)
  rw [(hd t).deriv]
  exact mul_neg_of_pos_of_neg O.radius_pos (sin_neg_of_neg_of_neg_pi_lt hu hl)

namespace CappedWing

variable {i : Fin (wingCount R n)} {p : Pt}

theorem strictAntiOn_initial_upper (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩) :
    StrictAntiOn (fun t => normalValue R upper 0.60 ((disk C n i).arcPoint upper t))
      (arcInterval C n i upper) := by
  apply strictAntiOn_normalValue_arcPoint
  intro t ht
  obtain ⟨hl, hu⟩ := initial_upper_angle C hn hi ht
  constructor <;> linarith only [hl, hu, pi_gt_three]

theorem first_switch_upper_arc (hn : 0 < n) :
    arc C n (switchIndex R ⟨0, hn⟩) upper =
      {pos C n (switchIndex R ⟨0, hn⟩).castSucc upper} := by
  rw [arc_switch, pos_gate, gate_switch]
  simpa [shortSide] using switchDisk_tied_arc C (⟨0, hn⟩ : Fin n)

theorem initial_upper_le_entrance (hn : 0 < n) (hi : i ≤ switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i upper) :
    normalValue R upper 0.60 p ≤ normalValue R upper 0.60 (pos C n i.castSucc upper) := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [first_switch_upper_arc C hn, mem_singleton_iff] at hp
    exact (congrArg _ hp).le
  obtain ⟨t, ht, rfl⟩ := hp
  have h := (strictAntiOn_initial_upper C hn hi).antitoneOn
    (left_mem_Icc.mpr (ordered C n i upper)) ht ht.1
  rwa [Disk.arcPoint_arcPos _ upper (entrance_on C n i upper)] at h

theorem upper_normalValue_le_rootExit (hn : 0 < n) (hi : i ≤ switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i upper) :
    normalValue R upper 0.60 p ≤ normalValue R upper 0.60 ((rootRightGate R).endpoint upper) := by
  refine (initial_upper_le_entrance C hn hi hp).trans ?_
  clear hp
  induction i using Fin.induction with
  | zero => rw [Fin.castSucc_zero, pos_zero]
  | succ i ih =>
    have hl := i.castSucc_lt_succ.le.trans hi
    have he := initial_upper_le_entrance C hn hl (exit_mem_arc C _ upper)
    rw [← Fin.castSucc_succ] at he
    exact he.trans (ih hl)

theorem upper_normalValue_lt_one (hn : 0 < n) (hp : p ∈ arc C n i upper) :
    normalValue R upper 0.60 p < 1 := by
  rcases le_or_gt i (switchIndex R ⟨0, hn⟩) with hi | hi
  · exact (upper_normalValue_le_rootExit C hn hi hp).trans_lt
      ((normalValue_rootExit_lt R).trans (by norm_num))
  have hj := Fin.succ_le_castSucc_iff.mpr hi
  rw [switchIndex_succ, Fin.castSucc_le_castSucc_iff] at hj
  have he := upper_normalValue_le_rootExit C hn le_rfl (exit_mem_arc C _ upper)
  rw [switchIndex_succ, pos_gate, gate_restart] at he
  apply upper_normalValue_lt_one_of_dist_le he
  rw [dist_comm]
  exact (le_add_of_nonneg_right dist_nonneg).trans (dist_through_arc_first_switch_lt C hn hj hp).le

end CappedWing

section Reflection

variable (R : ODERootData)

def upperLeftSupport : Pt := mirrorPoint (upperRightSupport R)

theorem upperLeftSupport_x_neg : x (upperLeftSupport R) < 0 :=
  neg_lt_zero.mpr (upperRightSupport_x_pos R)

end Reflection

namespace TwoWingChain

variable {p : Pt}

theorem upperRight_support (hn : 0 < n) :
    upperRightSupport R ∈ (twoWingChain C n).diskUnion ∧
      IsMaxOn (normalValue R upper 0.60) (twoWingChain C n).diskUnion (upperRightSupport R) :=
  ⟨upperRightSupport_mem_diskUnion C n, (isMaxOn_upperRightSupport_iff C hn).mpr
    fun _ _ hp => (CappedWing.upper_normalValue_lt_one C hn hp).le⟩

theorem upperLeft_support (hn : 0 < n) :
    upperLeftSupport R ∈ (twoWingChain C n).diskUnion ∧
      IsMaxOn (normalValue R upper (π - 0.60)) (twoWingChain C n).diskUnion (upperLeftSupport R) :=
  ⟨mirrorPoint_mem_diskUnion C (upperRightSupport_mem_diskUnion C n),
    isMaxOn_normalValue_mirror C (upperRight_support C hn).2⟩

theorem mem_rightRail_of_isMaxOn_normalValue (hn : 0 < n) {s : Side} {B : ℝ}
    (hB : 0 < cos B) (hp : p ∈ (twoWingChain C n).diskUnion)
    (hm : IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p) :
    ∃ t, p ∈ rightRail C n t := by
  obtain ⟨t, q, hq, hy, hx⟩ := exists_rightRail_at_height C hn hp
  have h : normalValue R s B q ≤ normalValue R s B p := hm (rightRail_subset_diskUnion C n t hq)
  rw [normalValue_eq, normalValue_eq, hy, add_le_add_iff_right, mul_le_mul_iff_left₀ hB] at h
  exact ⟨t, pt_ext (le_antisymm h hx) hy ▸ hq⟩

end TwoWingChain

end DelaunayStretch.LowerBound
