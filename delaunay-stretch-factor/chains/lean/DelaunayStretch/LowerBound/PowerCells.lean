module

public import DelaunayStretch.Transfer.AlignedCrossings
import Mathlib.Data.Fintype.Lattice

@[expose] public noncomputable section

namespace DelaunayStretch
open Set AffineMap Ladder Side

namespace Disk

theorem continuous_power (O : Disk) : Continuous O.power :=
  ((continuous_id.dist continuous_const).pow 2).sub continuous_const

theorem powerDiff_surjective {A B : Disk} (h : x A.center ≠ x B.center) :
    Function.Surjective (A.powerDiff B) := by
  intro t
  let c := 2 * (x B.center - x A.center)
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr h.symm)
  let p : Pt := !₂[(t - A.powerDiff B 0) / c, 0]
  refine ⟨p, (sub_left_inj (a := A.powerDiff B 0)).mp ?_⟩
  calc
    A.powerDiff B p - A.powerDiff B 0 = c * (x p - x 0) :=
      A.powerDiff_sub_of_y_eq B (show y p = y 0 from rfl)
    _ = t - A.powerDiff B 0 := by
      rw [show x (0 : Pt) = 0 from rfl, sub_zero]
      exact mul_div_cancel₀ _ hc

theorem interior_power_le {A B : Disk} (h : x A.center ≠ x B.center) :
    interior {p | A.power p ≤ B.power p} = {p | A.power p < B.power p} := by
  have hc := (A.powerDiff B).continuous_of_finiteDimensional
  have ho := (A.powerDiff B).isOpenMap hc (powerDiff_surjective h)
  simpa only [interior_Iic, preimage, mem_Iic, mem_Iio, powerDiff_apply, sub_nonpos, sub_neg]
    using (ho.preimage_interior_eq_interior_preimage hc (Iic 0)).symm

end Disk

namespace DiskChain

variable {n : ℕ} (Q : DiskChain n) {i j : Fin (n + 1)} {p : Pt}

inductive Neighbor : Fin (n + 1) → Fin (n + 1) → Prop
  | next (k : Fin n) : Neighbor k.castSucc k.succ
  | prev (k : Fin n) : Neighbor k.succ k.castSucc

theorem Neighbor.symm (h : Neighbor i j) : Neighbor j i := by
  cases h with
  | next k => exact .prev k
  | prev k => exact .next k

theorem Neighbor.ne (h : Neighbor i j) : i ≠ j := by
  cases h with
  | next k => exact k.castSucc_lt_succ.ne
  | prev k => exact k.castSucc_lt_succ.ne'

theorem neighbor_iff : Neighbor i j ↔ i.succ = j.castSucc ∨ j.succ = i.castSucc := by
  have step {a b : Fin (n + 1)} (h : a.succ = b.castSucc) : Neighbor a b := by
    cases a using Fin.lastCases with
    | last =>
      rw [Fin.succ_last] at h
      exact ((Fin.castSucc_lt_last b).ne h.symm).elim
    | cast k =>
      rw [← Fin.castSucc_succ] at h
      rw [← Fin.strictMono_castSucc.injective h]
      exact .next k
  constructor
  · intro h
    cases h with
    | next k => exact Or.inl (Fin.castSucc_succ k).symm
    | prev k => exact Or.inr (Fin.castSucc_succ k).symm
  · exact fun h => h.elim step fun he => (step he).symm

def diskUnion : Set Pt := ⋃ i, (Q.disk i).closedDisk

def powerCell (i : Fin (n + 1)) : Set Pt :=
  (Q.disk i).closedDisk ∩ ⋂ j, ⋂ (_ : Neighbor i j), {p | (Q.disk i).power p ≤ (Q.disk j).power p}

theorem mem_powerCell_iff :
    p ∈ Q.powerCell i ↔ p ∈ (Q.disk i).closedDisk ∧
      ∀ j, Neighbor i j → (Q.disk i).power p ≤ (Q.disk j).power p := by
  simp only [powerCell, mem_inter_iff, mem_iInter, mem_ofPred]

theorem powerCell_subset_closedDisk (i : Fin (n + 1)) :
    Q.powerCell i ⊆ (Q.disk i).closedDisk := inter_subset_left

theorem convex_powerCell (i : Fin (n + 1)) : Convex ℝ (Q.powerCell i) :=
  (convex_closedBall _ _).inter (convex_iInter₂ fun j _ => (Q.disk i).convex_power_le (Q.disk j))

theorem isCompact_powerCell (i : Fin (n + 1)) : IsCompact (Q.powerCell i) :=
  (isCompact_closedBall _ _).inter_right (isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (Q.disk i).continuous_power (Q.disk j).continuous_power)

theorem isClosed_powerCell (i : Fin (n + 1)) : IsClosed (Q.powerCell i) :=
  (Q.isCompact_powerCell i).isClosed

theorem isCompact_diskUnion : IsCompact Q.diskUnion :=
  isCompact_iUnion fun _ => isCompact_closedBall _ _

theorem isClosed_diskUnion : IsClosed Q.diskUnion := Q.isCompact_diskUnion.isClosed

theorem closedDisk_subset_diskUnion (i : Fin (n + 1)) :
    (Q.disk i).closedDisk ⊆ Q.diskUnion := subset_iUnion (fun j => (Q.disk j).closedDisk) i

theorem powerCell_subset_diskUnion (i : Fin (n + 1)) : Q.powerCell i ⊆ Q.diskUnion :=
  (Q.powerCell_subset_closedDisk i).trans (Q.closedDisk_subset_diskUnion i)

theorem mem_powerCell_of_min (hp : p ∈ Q.diskUnion)
    (hmin : ∀ j, (Q.disk i).power p ≤ (Q.disk j).power p) : p ∈ Q.powerCell i := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hp
  exact Q.mem_powerCell_iff.mpr ⟨((Q.disk i).power_nonpos_iff p).mp
    ((hmin k).trans (((Q.disk k).power_nonpos_iff p).mpr hk)), fun j _ => hmin j⟩

theorem diskUnion_eq_iUnion_powerCell : Q.diskUnion = ⋃ i, Q.powerCell i := by
  refine Subset.antisymm (fun p hp => ?_) (iUnion_subset Q.powerCell_subset_diskUnion)
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => (Q.disk i).power p
  exact mem_iUnion.mpr ⟨i, Q.mem_powerCell_of_min hp hi⟩

theorem mem_powerCell_of_mem_circle_iff (hp : p ∈ (Q.disk i).circle) :
    p ∈ Q.powerCell i ↔ ∀ j, Neighbor i j → p ∉ (Q.disk j).openDisk := by
  have hd : p ∈ (Q.disk i).closedDisk := Metric.sphere_subset_closedBall hp
  rw [Q.mem_powerCell_iff, and_iff_right hd]
  simp only [((Q.disk i).power_eq_zero_iff p).mpr hp, ← Disk.power_neg_iff, not_lt]

theorem mem_interior_powerCell_iff :
    p ∈ interior (Q.powerCell i) ↔ p ∈ (Q.disk i).openDisk ∧
      ∀ j, Neighbor i j → (Q.disk i).power p < (Q.disk j).power p := by
  simp only [powerCell, interior_inter, Disk.closedDisk, interior_closedBall (Q.disk i).center
    (Q.disk i).radius_pos.ne', interior_iInter_of_finite, mem_inter_iff, mem_iInter]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h => ?_
  rw [Disk.interior_power_le (Q.centers.injective.ne h.ne)]
  rfl

theorem disjoint_interior_powerCell_of_neighbor (h : Neighbor i j) :
    Disjoint (interior (Q.powerCell i)) (Q.powerCell j) :=
  disjoint_left.mpr fun _ hi hj =>
    ((Q.mem_interior_powerCell_iff.mp hi).2 j h).not_ge ((Q.mem_powerCell_iff.mp hj).2 i h.symm)

theorem powerCell_entrance_gate_subset_closedDisk (i : Fin (n + 1)) :
    Q.G i.castSucc ⊆ (Q.disk i).closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (Q.entrance_on i upper))
    (Metric.sphere_subset_closedBall (Q.entrance_on i lower))

theorem powerCell_exit_gate_subset_closedDisk (i : Fin (n + 1)) :
    Q.G i.succ ⊆ (Q.disk i).closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (Q.exit_on i upper))
    (Metric.sphere_subset_closedBall (Q.exit_on i lower))

theorem power_eq_on_gateLine (k : Fin n)
    (hp : p ∈ line[ℝ, Q.pos (.gate k upper), Q.pos (.gate k lower)]) :
    (Q.disk k.castSucc).power p = (Q.disk k.succ).power p := by
  have hz (s : Side) : (Q.disk k.castSucc).powerDiff (Q.disk k.succ) (Q.pos (.gate k s)) = 0 := by
    rw [Disk.powerDiff_apply, (Disk.power_eq_zero_iff _ _).mpr (Q.gate_on k s).1,
      (Disk.power_eq_zero_iff _ _).mpr (Q.gate_on k s).2, sub_self]
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [← sub_eq_zero, ← Disk.powerDiff_apply, apply_lineMap, hz, hz, lineMap_same_apply]

theorem power_eq_iff_mem_gateLine (k : Fin n) :
    (Q.disk k.castSucc).power p = (Q.disk k.succ).power p ↔
      p ∈ line[ℝ, Q.pos (.gate k upper), Q.pos (.gate k lower)] := by
  refine ⟨fun hp => ?_, Q.power_eq_on_gateLine k⟩
  let a := Q.pos (.gate k upper)
  let b := Q.pos (.gate k lower)
  let t := (y p - y a) / (y b - y a)
  let q := lineMap a b t
  have hab : y b < y a := (Q.straddle k).2.trans (Q.straddle k).1
  have hy : y q = y p := by
    rw [show q = lineMap a b t from rfl, lineMap_apply_module']
    change t * (y b - y a) + y a = y p
    rw [show t * (y b - y a) = y p - y a from div_mul_cancel₀ _ (sub_neg.mpr hab).ne,
      sub_add_cancel]
  have hq : q ∈ line[ℝ, a, b] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, rfl⟩
  have hd := (Q.disk k.castSucc).powerDiff_sub_of_y_eq (Q.disk k.succ) hy
  rw [Disk.powerDiff_apply, Disk.powerDiff_apply, Q.power_eq_on_gateLine k hq, hp,
    sub_self, sub_self, sub_self] at hd
  have hc := mul_pos zero_lt_two (sub_pos.mpr (Q.centers k.castSucc_lt_succ))
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hc.ne')
  have he : q = p := PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  exact he ▸ hq

theorem mem_gate_iff_power_eq (k : Fin n) :
    p ∈ Q.G k.castSucc.succ ↔ p ∈ (Q.disk k.castSucc).closedDisk ∧
      (Q.disk k.castSucc).power p = (Q.disk k.succ).power p := by
  rw [Q.power_eq_iff_mem_gateLine]
  have hg := Q.powerCell_exit_gate_subset_closedDisk k.castSucc
  rw [G, tag_gate, tag_gate] at hg ⊢
  refine ⟨fun hp => ⟨hg hp, (mem_segment_iff_wbtw.mp hp).mem_affineSpan⟩, ?_⟩
  rintro ⟨hd, hl⟩
  have hc := collinear_insert_of_mem_affineSpan_pair hl
  rw [Set.insert_comm] at hc
  exact (hc.wbtw_of_dist_eq_of_dist_le ((Disk.mem_circle _ _).mp (Q.gate_on k upper).1)
    ((Disk.mem_closedDisk _ _).mp hd) ((Disk.mem_circle _ _).mp (Q.gate_on k lower).1)
    (fun h => ((Q.straddle k).2.trans (Q.straddle k).1).ne (congrArg y h.symm))).mem_segment

theorem power_eq_on_gate (k : Fin n) (hp : p ∈ Q.G k.castSucc.succ) :
    (Q.disk k.castSucc).power p = (Q.disk k.succ).power p :=
  ((Q.mem_gate_iff_power_eq k).mp hp).2

theorem powerCell_inter_subset_gate (k : Fin n) :
    Q.powerCell k.castSucc ∩ Q.powerCell k.succ ⊆ Q.G k.castSucc.succ := by
  rintro p ⟨hl, hr⟩
  obtain ⟨hd, hle⟩ := Q.mem_powerCell_iff.mp hl
  exact (Q.mem_gate_iff_power_eq k).mpr ⟨hd, (hle _ (.next k)).antisymm
    ((Q.mem_powerCell_iff.mp hr).2 _ (.prev k))⟩

theorem powerCell_power_sub_on_axis (k : Fin n) (hp : y p = 0) :
    (Q.disk k.castSucc).power p - (Q.disk k.succ).power p =
      2 * (x (Q.disk k.succ).center - x (Q.disk k.castSucc).center) *
        (x p - x (Q.contact k.castSucc.succ)) := by
  have h := (Q.disk k.castSucc).powerDiff_sub_of_y_eq (Q.disk k.succ)
    (hp.trans (Q.axis k.castSucc.succ).symm)
  rwa [Disk.powerDiff_apply, Disk.powerDiff_apply, Q.power_eq_on_gate k (Q.contact_mem_G _),
    sub_self, sub_zero] at h

theorem powerCell_power_eq_iff_on_axis (k : Fin n) (hp : y p = 0) :
    (Q.disk k.castSucc).power p = (Q.disk k.succ).power p ↔ p = Q.contact k.castSucc.succ := by
  have hs := mul_pos zero_lt_two (sub_pos.mpr (Q.centers k.castSucc_lt_succ))
  rw [← sub_eq_zero, Q.powerCell_power_sub_on_axis k hp, mul_eq_zero, or_iff_right hs.ne', sub_eq_zero]
  exact ⟨fun h => PiLp.ext (Fin.forall_fin_two.mpr ⟨h, hp.trans (Q.axis _).symm⟩), congrArg x⟩

theorem powerCell_power_lt_iff_on_axis (k : Fin n) (hp : y p = 0) :
    ((Q.disk k.castSucc).power p < (Q.disk k.succ).power p ↔ x p < x (Q.contact k.castSucc.succ)) ∧
    ((Q.disk k.succ).power p < (Q.disk k.castSucc).power p ↔ x (Q.contact k.castSucc.succ) < x p) := by
  have hs := mul_pos zero_lt_two (sub_pos.mpr (Q.centers k.castSucc_lt_succ))
  constructor
  · rw [← sub_neg, Q.powerCell_power_sub_on_axis k hp]
    exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hs.le),
      fun h => mul_neg_of_pos_of_neg hs (sub_neg.mpr h)⟩
  · rw [← sub_pos, Q.powerCell_power_sub_on_axis k hp, mul_pos_iff_of_pos_left hs, sub_pos]

theorem openSegment_subset_interior_powerCell (i : Fin (n + 1)) :
    openSegment ℝ (Q.contact i.castSucc) (Q.contact i.succ) ⊆ interior (Q.powerCell i) := by
  have hlt := Q.contacts i.castSucc_lt_succ
  have hd := openSegment_subset_ball_of_ne
    (Q.powerCell_entrance_gate_subset_closedDisk i (Q.contact_mem_G _))
    (Q.powerCell_exit_gate_subset_closedDisk i (Q.contact_mem_G _)) (ne_of_apply_ne x hlt.ne)
  intro p hp
  refine Q.mem_interior_powerCell_iff.mpr ⟨hd hp, ?_⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hp
  have hx : x p ∈ Ioo (x (Q.contact i.castSucc)) (x (Q.contact i.succ)) := by
    rw [← openSegment_eq_Ioo hlt]
    exact ⟨a, b, ha, hb, hab, congrArg x he⟩
  have hy : y p = 0 := by
    rw [← he]
    change a * y (Q.contact i.castSucc) + b * y (Q.contact i.succ) = 0
    simp only [Q.axis, mul_zero, add_zero]
  intro j hij
  cases hij with
  | next k => exact (Q.powerCell_power_lt_iff_on_axis k hy).1.mpr hx.2
  | prev k => exact (Q.powerCell_power_lt_iff_on_axis k hy).2.mpr hx.1

theorem segment_subset_powerCell (i : Fin (n + 1)) :
    segment ℝ (Q.contact i.castSucc) (Q.contact i.succ) ⊆ Q.powerCell i :=
  segment_subset_closure_openSegment.trans (closure_minimal
    ((Q.openSegment_subset_interior_powerCell i).trans interior_subset) (Q.isClosed_powerCell i))

theorem contact_mem_powerCell_inter (k : Fin n) :
    Q.contact k.castSucc.succ ∈ Q.powerCell k.castSucc ∩ Q.powerCell k.succ :=
  ⟨Q.segment_subset_powerCell k.castSucc (right_mem_segment ..),
    Q.segment_subset_powerCell k.succ (left_mem_segment ..)⟩

theorem interior_powerCell_nonempty (i : Fin (n + 1)) : (interior (Q.powerCell i)).Nonempty :=
  ⟨_, Q.openSegment_subset_interior_powerCell i (midpoint_mem_openSegment ..)⟩

theorem closure_interior_powerCell (i : Fin (n + 1)) :
    closure (interior (Q.powerCell i)) = Q.powerCell i :=
  ((Q.convex_powerCell i).closure_interior_eq_closure_of_nonempty_interior
    (Q.interior_powerCell_nonempty i)).trans (Q.isClosed_powerCell i).closure_eq

theorem closure_iUnion_interior_powerCell :
    closure (⋃ i, interior (Q.powerCell i)) = Q.diskUnion := by
  rw [closure_iUnion_of_finite, Q.diskUnion_eq_iUnion_powerCell]
  simp_rw [Q.closure_interior_powerCell]

end DiskChain
end DelaunayStretch
