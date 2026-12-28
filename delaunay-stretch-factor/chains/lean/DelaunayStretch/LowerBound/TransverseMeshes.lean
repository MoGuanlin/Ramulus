module

public import DelaunayStretch.LowerBound.TransverseArcs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side Calibration Ladder

namespace Calibration.RailPortion

variable (P : RailPortion)

theorem projection_split (c : P.Cut) (B : ℝ) :
    (P.prefixes c).projection B + (P.suffixes c).projection B = P.projection B := by
  dsimp only [projection, prefixes, suffixes]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  simp only [RailArc.projection, RailArc.prefix, RailArc.suffix, sub_add_sub_cancel]

theorem projection_prefix_cutAt (j : Fin P.count) (z : Icc (P.arc j).finish (P.arc j).start)
    (B : ℝ) :
    (P.prefixes (P.cutAt j z)).projection B =
      (∑ i : Fin P.count with i < j, P.radius i * (P.arc i).projection B) +
        P.radius j * ((P.arc j).prefix z).projection B := by
  have he := Fintype.sum_ite_eq' j (fun i => P.radius i * ((P.arc i).prefix z).projection B)
  change (∑ i : Fin P.count, P.radius i * ((P.arc i).prefix (P.cutAt j z i)).projection B) = _
  rw [Finset.sum_filter, ← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | e | h
  · simp [cutAt, h.ne, h, fullCut, RailArc.prefix]
  · simp [e, cutAt]
  · simp [cutAt, h.ne', h.not_gt, RailArc.prefix, RailArc.projection]

theorem lower_projection_nonneg
    (ha : ∀ i, Ioo (P.arc i).finish (P.arc i).start ⊆ Icc (-0.4) 1.20) :
    0 ≤ P.projection (π / 2 - 0.4) := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (P.radius_nonneg i) ?_
  rcases (P.ordered i).eq_or_lt with he | ht
  · rw [RailArc.projection, he, sub_self]
  have hc := closure_minimal (ha i) isClosed_Icc
  rw [closure_Ioo ht.ne] at hc
  exact RailArc.lower_projection_nonneg ht.le (hc (left_mem_Icc.mpr ht.le)).1
    (hc (right_mem_Icc.mpr ht.le)).2

end Calibration.RailPortion

namespace LowerBound.TwoWingChain

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) {p : Pt}

section Mesh

variable (k : Fin (n + 1)) (s : Side) (i : Fin (meshes R n k).count)

theorem meshPortion_projection_prefix (B : ℝ)
    (hp : p ∈ arc C n (rightDisk (meshIndex R k i)) s) :
    let P := meshPortion C k s
    (P.prefixes (P.cutAt i ⟨_, arcAngle_mem C hp⟩)).projection B =
      railProjection s B ((nodeGate R k 0).endpoint s) p := by
  intro P
  rw [RailPortion.projection_prefix_cutAt]
  have he := meshPortion_projection_to_node C k s i.isLt.le B
  rw [← pos_mesh_entrance C k s i] at he
  have hp' := railProjection_eq_projection C B (entrance_mem_arc C _ s) hp
  exact (congrArg₂ (· + ·) he hp'.symm).trans (railProjection_add s B _ _ _)

theorem meshPortion_projection_suffix (B : ℝ)
    (hp : p ∈ arc C n (rightDisk (meshIndex R k i)) s) :
    let P := meshPortion C k s
    (P.suffixes (P.cutAt i ⟨_, arcAngle_mem C hp⟩)).projection B =
      railProjection s B p ((nodeGate R k P.count).endpoint s) := by
  intro P
  let c := P.cutAt i ⟨_, arcAngle_mem C hp⟩
  apply add_left_cancel (a := (P.prefixes c).projection B)
  rw [P.projection_split, meshPortion_projection, meshPortion_projection_prefix C k s i B hp,
    railProjection_add]

theorem mesh_short_suffix_inTerminalCone (hs : sideSign s = meshSign k)
    (hp : p ∈ arc C n (rightDisk (meshIndex R k i)) s) :
    InTerminalCone s p ((nodeGate R k (meshes R n k).count).endpoint s) := by
  let P := meshPortion C k s
  let c := P.cutAt i ⟨_, arcAngle_mem C hp⟩
  have ha := meshPortion_short_angles C k s hs
  unfold InTerminalCone
  rw [← meshPortion_projection_suffix C k s i _ hp, ← meshPortion_projection_suffix C k s i _ hp]
  refine ⟨(P.suffixes c).lower_projection_nonneg ?_, RailPortion.short_suffix_transverse ha c⟩
  exact fun j => Ioo_subset_Icc_self.trans (((ha.suffixes c) j).trans
    (Icc_subset_Icc (by norm_num) (by norm_num)))

theorem mesh_long_suffix_bounds (hp : p ∈ arc C n (rightDisk (meshIndex R k i)) s)
    (ha :
      let L := meshPortion C k s
      let c := L.cutAt i ⟨_, arcAngle_mem C hp⟩
      ∀ j, Ioo (L.arc j).finish (c j : ℝ) ⊆ Icc 0.87 1.10) :
    let L := meshPortion C k s
    let b := (nodeGate R k L.count).endpoint s
    0 ≤ railProjection s (π / 2 - 0.4) p b ∧
      railProjection s (π / 4 + π / 2) p b ≤ 0.311 * L.length := by
  let L := meshPortion C k s
  let c := L.cutAt i ⟨_, arcAngle_mem C hp⟩
  dsimp only
  rw [← meshPortion_projection_suffix C k s i _ hp, ← meshPortion_projection_suffix C k s i _ hp]
  exact ⟨(L.suffixes c).lower_projection_nonneg fun j =>
    (ha j).trans (Icc_subset_Icc (by norm_num) (by norm_num)),
    RailPortion.long_suffix_transverse_le c ha⟩

end Mesh

theorem cycle_short_suffix_inTerminalCone (j : Fin n) (hp : p ∈ cycleRail C j (shortSide j)) :
    InTerminalCone (shortSide j) p ((restartGate R j.succ).endpoint (shortSide j)) := by
  rcases (mem_cycleRail_iff C j).mp hp with ⟨i, hi⟩ | h
  · rw [← (switchDisk_endpoint_eq_iff C j _).mpr rfl]
    exact mesh_short_suffix_inTerminalCone C j.succ _ i ((sideSign_eq_iff _ j).mpr rfl) hi
  · exact switch_suffix_inTerminalCone C j h

theorem cycle_long_mesh_suffix_bounds (j : Fin n) (i : Fin (meshes R n j.succ).count)
    (hp : p ∈ arc C n (rightDisk (meshIndex R j.succ i)) (shortSide (j.val + 1))) :
    let s := shortSide (j.val + 1)
    let b := (switchGate R j).endpoint s
    0 ≤ railProjection s (π / 2 - 0.4) p b ∧
      railProjection s (π / 4 + π / 2) p b ≤ 0.311 * (meshPortion C j.succ s).length := by
  apply mesh_long_suffix_bounds C j.succ _ i hp
  intro L c a
  exact Ioo_subset_Icc_self.trans ((meshPortion_cycle_long_angles C j).suffixes c a)

theorem cycle_long_mesh_bounds (j : Fin n) :
    let s := shortSide (j.val + 1)
    let a := (restartGate R j.castSucc).endpoint s
    let b := (switchGate R j).endpoint s
    0 ≤ railProjection s (π / 2 - 0.4) a b ∧
      railProjection s (π / 4 + π / 2) a b ≤ 0.311 * (meshPortion C j.succ s).length := by
  let i : Fin (meshes R n j.succ).count := ⟨0, (meshes R n j.succ).count_pos⟩
  have h := cycle_long_mesh_suffix_bounds C j i (entrance_mem_arc C _ _)
  rw [pos_mesh_entrance, show i.val = 0 from rfl, cycle_start_gate] at h
  exact h

theorem prefix_long_suffix_angles (hn : 0 < n) (i : Fin (meshes R n 0).count)
    (hp : p ∈ arc C n (rightDisk (meshIndex R 0 i)) lower)
    (hb : railLabel C n (lowerRightSupport C hn) ≤ railLabel C n p) :
    let L := meshPortion C (n := n) 0 lower
    let c := L.cutAt i ⟨_, arcAngle_mem C hp⟩
    ∀ j, Ioo (L.arc j).finish (c j : ℝ) ⊆ Icc 0.87 1.10 := by
  have hi (a : Fin (meshes R n 0).count) : meshIndex R 0 a < switchIndex R ⟨0, hn⟩ := by
    apply lt_trans _ (break_lt_first_switch R hn)
    change 0 + a.val < (meshes R n 0).count
    rw [Nat.zero_add]
    exact a.isLt
  have ha := meshPortion_long_angles C (n := n) 0 lower (by norm_num [sideSign, meshSign])
  refine RailPortion.long_suffix_angles_cutAt ha i ⟨_, arcAngle_mem C hp⟩
    (initial_lower_suffix_angle C hn (hi i) hp hb).2.le ?_
  intro j hij
  have he := entrance_mem_arc C (rightDisk (meshIndex R 0 j)) lower
  have hd := dist_le_railLabel_sub_of_lt C hn
    (rightDisk_strictMono (meshIndex_strictMono R 0 hij)) hp he
  exact (initial_lower_suffix_angle C hn (hi j) he
    (hb.trans (sub_nonneg.mp (dist_nonneg.trans hd)))).2.le

variable {l : Fin (wingCount R n)}

theorem prefix_mesh_arc {s : Side} (hl : l < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk l) s) :
    ∃ i : Fin (meshes R n 0).count, p ∈ arc C n (rightDisk (meshIndex R 0 i)) s := by
  let i : Fin (meshes R n 0).count := ⟨l.val, hl⟩
  have he : meshIndex R 0 i = l := Fin.ext (Nat.zero_add _)
  exact ⟨i, he.symm ▸ hp⟩

theorem prefix_short_suffix_inTerminalCone (hl : l < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk l) upper) :
    InTerminalCone upper p ((restartGate R (n := n) 0).endpoint upper) := by
  obtain ⟨i, hi⟩ := prefix_mesh_arc C hl hp
  rw [← prefix_end_gate]
  exact mesh_short_suffix_inTerminalCone C 0 upper i (by norm_num [sideSign, meshSign]) hi

theorem prefix_long_suffix_bounds (hn : 0 < n) (hl : l < restartIndex R 0)
    (hp : p ∈ arc C n (rightDisk l) lower)
    (hb : railLabel C n (lowerRightSupport C hn) ≤ railLabel C n p) :
    let b := (restartGate R (n := n) 0).endpoint lower
    0 ≤ railProjection lower (π / 2 - 0.4) p b ∧
      railProjection lower (π / 4 + π / 2) p b ≤
        0.311 * (meshPortion C (n := n) 0 lower).length := by
  obtain ⟨i, hi⟩ := prefix_mesh_arc C hl hp
  rw [← prefix_end_gate]
  exact mesh_long_suffix_bounds C 0 lower i hi (prefix_long_suffix_angles C hn i hi hb)

end LowerBound.TwoWingChain
end DelaunayStretch
