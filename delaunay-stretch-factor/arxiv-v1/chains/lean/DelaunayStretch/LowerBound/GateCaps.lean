module

public import DelaunayStretch.LowerBound.FrozenRails
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Filter
open scoped Topology

def capInterior (O : Disk) (K : Set Pt) : Set Pt := {p ∈ O.circle | K ∈ 𝓝[O.circle] p}

def StrongCaps (O : Disk) (L R : Set Pt) : Prop :=
  Disjoint L (capInterior O R) ∧ Disjoint (capInterior O L) R

def gateArc (O : Disk) (A B : PlanarGate) (s : Side) : Set Pt :=
  O.arcPoint s '' Icc (O.arcPos s (A.endpoint s)) (O.arcPos s (B.endpoint s))

theorem exists_side_height_nonneg (p : Pt) : ∃ s : Side, 0 ≤ s.height p := by
  rcases le_total 0 (y p) with h | h
  · exact ⟨upper, h⟩
  · exact ⟨lower, neg_nonneg.mpr h⟩

namespace PlanarGate

variable {G : PlanarGate} {O : Disk} {p : Pt}

theorem continuous_normalCoord (G : PlanarGate) : Continuous G.normalCoord := by
  have hx : Continuous x := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hy : Continuous y := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact ((hx.sub continuous_const).mul continuous_const).add
    ((hy.sub continuous_const).mul continuous_const)

@[simp] theorem normalCoord_endpoint (G : PlanarGate) (s : Side) :
    G.normalCoord (G.endpoint s) = 0 := by
  cases s <;> simp [endpoint]

theorem CrossesAxis.normalCoord_of_axis (hc : G.CrossesAxis) (hp : y p = 0) :
    G.normalCoord p = (x p - x G.contact) * cos G.angle := by
  have h : G.normalCoord G.contact = 0 := by rw [hc.contact_eq, normalCoord_line]
  rw [← sub_zero (G.normalCoord p), ← h, normalCoord, normalCoord, hp, y_contact]
  ring

theorem CrossesAxis.height_endpoint (hc : G.CrossesAxis) (s : Side) :
    0 < s.height (G.endpoint s) := by
  cases s
  · exact hc.straddle.1
  · exact neg_pos.mpr hc.straddle.2

structure IsChord (G : PlanarGate) (O : Disk) : Prop where
  crosses : G.CrossesAxis
  on_circle : ∀ s, G.endpoint s ∈ O.circle

theorem CrossesAxis.isChord (hc : G.CrossesAxis) {r : ℝ} (hr : G.h < r) :
    G.IsChord (G.disk r (hc.1.trans hr)) :=
  ⟨hc, G.endpoint_mem_circle hc.1 hr⟩

namespace IsChord

variable (H : G.IsChord O)
include H

theorem endpoints_ne : G.endpoint upper ≠ G.endpoint lower :=
  fun he => (H.crosses.straddle.2.trans H.crosses.straddle.1).ne (congrArg y he.symm)

theorem contact_interior : G.contact ∈ O.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (H.on_circle upper))
    (Metric.sphere_subset_closedBall (H.on_circle lower)) H.endpoints_ne H.crosses.contact_mem

theorem center_height : |y O.center| < O.radius := by
  have hd := (O.mem_openDisk _).mp H.contact_interior
  rw [← sq_lt_sq₀ dist_nonneg O.radius_pos.le, dist_sq_coordinates, y_contact,
    zero_sub, neg_sq] at hd
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd) O.radius_pos.le

theorem circle_inter_line :
    O.circle ∩ range G.line = {G.endpoint upper, G.endpoint lower} := by
  have hline : Collinear ℝ (range G.line) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      ⟨G.mid, !₂[-sin G.angle, cos G.angle], ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨t, add_comm _ _⟩
  have ha : G.endpoint upper ∈ range G.line := ⟨G.h, rfl⟩
  have hb : G.endpoint lower ∈ range G.line := ⟨-G.h, rfl⟩
  refine Subset.antisymm ?_ (insert_subset ⟨H.on_circle upper, ha⟩
    (singleton_subset_iff.mpr ⟨H.on_circle lower, hb⟩))
  rintro p ⟨hp, hl⟩
  rw [mem_insert_iff, mem_singleton_iff]
  by_contra! hn
  have hs : EuclideanGeometry.Cospherical O.circle := ⟨O.center, O.radius, fun _ h => h⟩
  exact affineIndependent_iff_not_collinear_set.mp
    (hs.affineIndependent_of_mem_of_ne hp (H.on_circle upper) (H.on_circle lower)
      hn.1 hn.2 H.endpoints_ne)
    (hline.subset (insert_subset hl (insert_subset ha (singleton_subset_iff.mpr hb))))

theorem eq_endpoint (s : Side) (hp : p ∈ O.circle) (hs : 0 ≤ s.height p)
    (hz : G.normalCoord p = 0) : p = G.endpoint s := by
  have h : p ∈ O.circle ∩ range G.line := ⟨hp, (G.normalCoord_eq_zero_iff p).mp hz⟩
  rw [H.circle_inter_line, mem_insert_iff, mem_singleton_iff] at h
  obtain ⟨ha, hb⟩ := H.crosses.straddle
  cases s
  · exact h.resolve_right fun he => hb.not_ge (he ▸ hs : 0 ≤ y (G.endpoint lower))
  · exact h.resolve_left fun he => ha.not_ge (he ▸ neg_nonneg.mp hs)

theorem arcPoint_spec (s : Side) {t : ℝ}
    (ht : t ∈ Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s)) :
    0 ≤ s.height (O.arcPoint s t) ∧ O.arcPos s (O.arcPoint s t) = t := by
  have htπ := (abs_le.mpr ht).trans_lt (O.arcHalfAngle_spec s H.center_height).1.2
  exact ⟨(O.height_arcPoint_nonneg_iff s H.center_height htπ.le).mpr ht,
    O.arcPos_arcPoint s (Ioo_subset_Ioc_self (abs_lt.mp htπ))⟩

theorem endpoint_between (s : Side) {a b : ℝ} (ha : -(O.arcHalfAngle s) ≤ a)
    (hb : b ≤ O.arcHalfAngle s) (hab : a ≤ b)
    (hla : G.normalCoord (O.arcPoint s a) ≤ 0) (hlb : 0 ≤ G.normalCoord (O.arcPoint s b)) :
    O.arcPos s (G.endpoint s) ∈ Icc a b := by
  have hc := G.continuous_normalCoord.comp (O.continuous_arcPoint s)
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hla, hlb⟩
  obtain ⟨hs, he⟩ := H.arcPoint_spec s (Icc_subset_Icc ha hb ht)
  rwa [← H.eq_endpoint s (O.arcPoint_mem_circle s t) hs hz, he]

theorem normalCoord_sign (s : Side) (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) :
    (G.normalCoord p < 0 ↔ O.arcPos s p < O.arcPos s (G.endpoint s)) ∧
    (0 < G.normalCoord p ↔ O.arcPos s (G.endpoint s) < O.arcPos s p) := by
  obtain ⟨⟨hyl, hxl⟩, hyr, hxr⟩ := O.axis_ends s H.center_height G.y_contact H.contact_interior
  have ht := (O.arcPos_mem_iff s H.center_height hp).mpr hs
  have left : G.normalCoord p ≤ 0 → O.arcPos s p ≤ O.arcPos s (G.endpoint s) := by
    intro h
    refine (H.endpoint_between s ht.1 le_rfl ht.2 ?_ ?_).1
    · rwa [O.arcPoint_arcPos s hp]
    · rw [H.crosses.normalCoord_of_axis hyr]
      exact mul_nonneg (sub_nonneg.mpr hxr.le) H.crosses.cos_pos.le
  have right : 0 ≤ G.normalCoord p → O.arcPos s (G.endpoint s) ≤ O.arcPos s p := by
    intro h
    refine (H.endpoint_between s le_rfl ht.2 ht.1 ?_ ?_).2
    · rw [H.crosses.normalCoord_of_axis hyl]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl.le) H.crosses.cos_pos.le
    · rwa [O.arcPoint_arcPos s hp]
  have ne : G.normalCoord p ≠ 0 → O.arcPos s p ≠ O.arcPos s (G.endpoint s) := by
    intro hn he
    exact hn (by rw [O.arcPos_injOn s hp (H.on_circle s) he, normalCoord_endpoint])
  exact ⟨⟨fun h => (left h.le).lt_of_ne (ne h.ne), fun h => lt_of_not_ge (mt right h.not_ge)⟩,
    ⟨fun h => (right h.le).lt_of_ne (ne h.ne').symm, fun h => lt_of_not_ge (mt left h.not_ge)⟩⟩

theorem normalCoord_nonpos_iff (s : Side) (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) :
    G.normalCoord p ≤ 0 ↔ O.arcPos s p ≤ O.arcPos s (G.endpoint s) := by
  simpa only [not_lt] using not_congr (H.normalCoord_sign s hp hs).2

theorem normalCoord_nonneg_iff (s : Side) (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) :
    0 ≤ G.normalCoord p ↔ O.arcPos s (G.endpoint s) ≤ O.arcPos s p := by
  simpa only [not_lt] using not_congr (H.normalCoord_sign s hp hs).1

theorem endpoint_arcPos_mem (s : Side) :
    O.arcPos s (G.endpoint s) ∈ Ioo (-(O.arcHalfAngle s)) (O.arcHalfAngle s) := by
  have hp := H.on_circle s
  have hs := H.crosses.height_endpoint s
  have hy := mt (s.height_eq_zero_iff _).mpr hs.ne'
  obtain ⟨hl, hr⟩ := O.axis_ends s H.center_height G.y_contact H.contact_interior
  have ht := (O.arcPos_mem_iff s H.center_height hp).mpr hs.le
  refine ⟨ht.1.lt_of_ne (fun he => hy ?_), ht.2.lt_of_ne (fun he => hy ?_)⟩
  · rw [← O.arcPoint_arcPos s hp, ← he, hl.1]
  · rw [← O.arcPoint_arcPos s hp, he, hr.1]

theorem endpoint_not_interior (s : Side) :
    (O.circle ∩ {p | G.normalCoord p ≤ 0} ∉ 𝓝[O.circle] (G.endpoint s)) ∧
    (O.circle ∩ {p | 0 ≤ G.normalCoord p} ∉ 𝓝[O.circle] (G.endpoint s)) := by
  let t := O.arcPos s (G.endpoint s)
  have hI : Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s) ∈ 𝓝 t :=
    Icc_mem_nhds_iff.mpr (H.endpoint_arcPos_mem s)
  have hf : Tendsto (O.arcPoint s) (𝓝 t) (𝓝[O.circle] (G.endpoint s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (O.arcPoint_mem_circle s)⟩
    exact (O.arcPoint_arcPos s (H.on_circle s)) ▸ (O.continuous_arcPoint s).tendsto t
  constructor
  · intro h
    have hm : Icc (-(O.arcHalfAngle s)) t ∈ 𝓝 t := by
      refine mem_of_superset (inter_mem hI (hf h)) ?_
      rintro b ⟨hb, hp, hn⟩
      obtain ⟨hs, he⟩ := H.arcPoint_spec s hb
      exact ⟨hb.1, he.ge.trans ((H.normalCoord_nonpos_iff s hp hs).mp hn)⟩
    exact lt_irrefl t (Icc_mem_nhds_iff.mp hm).2
  · intro h
    have hm : Icc t (O.arcHalfAngle s) ∈ 𝓝 t := by
      refine mem_of_superset (inter_mem hI (hf h)) ?_
      rintro b ⟨hb, hp, hn⟩
      obtain ⟨hs, he⟩ := H.arcPoint_spec s hb
      exact ⟨((H.normalCoord_nonneg_iff s hp hs).mp hn).trans_eq he, hb.2⟩
    exact lt_irrefl t (Icc_mem_nhds_iff.mp hm).1

theorem back_interior :
    capInterior O (O.circle ∩ {p | G.normalCoord p ≤ 0}) =
      O.circle ∩ {p | G.normalCoord p < 0} := by
  ext p
  refine and_congr_right fun hp => ⟨fun h => ?_, fun hn => ?_⟩
  · have hn : G.normalCoord p ≤ 0 := (mem_of_mem_nhdsWithin hp h).2
    refine hn.lt_of_ne fun hz => ?_
    obtain ⟨s, hs⟩ := exists_side_height_nonneg p
    rw [H.eq_endpoint s hp hs hz] at h
    exact (H.endpoint_not_interior s).1 h
  · exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (G.continuous_normalCoord.continuousAt.preimage_mem_nhds (Iic_mem_nhds hn)))

theorem front_interior :
    capInterior O (O.circle ∩ {p | 0 ≤ G.normalCoord p}) =
      O.circle ∩ {p | 0 < G.normalCoord p} := by
  ext p
  refine and_congr_right fun hp => ⟨fun h => ?_, fun hn => ?_⟩
  · have hn : 0 ≤ G.normalCoord p := (mem_of_mem_nhdsWithin hp h).2
    refine hn.lt_of_ne fun hz => ?_
    obtain ⟨s, hs⟩ := exists_side_height_nonneg p
    rw [H.eq_endpoint s hp hs hz.symm] at h
    exact (H.endpoint_not_interior s).2 h
  · exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (G.continuous_normalCoord.continuousAt.preimage_mem_nhds (Ici_mem_nhds hn)))

end IsChord

namespace IsChord

variable {A B : PlanarGate} (ha : A.IsChord O) (hb : B.IsChord O)
include ha hb

theorem strongCaps_iff :
    StrongCaps O (O.circle ∩ {p | A.normalCoord p ≤ 0}) (O.circle ∩ {p | 0 ≤ B.normalCoord p}) ↔
      ∀ s, O.arcPos s (A.endpoint s) ≤ O.arcPos s (B.endpoint s) := by
  rw [StrongCaps, ha.back_interior, hb.front_interior, Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h s
    have hp := ha.on_circle s
    apply (hb.normalCoord_nonpos_iff s hp (ha.crosses.height_endpoint s).le).mp
    exact le_of_not_gt fun h' => h.1 ⟨hp, (A.normalCoord_endpoint s).le⟩ ⟨hp, h'⟩
  · intro h
    constructor
    · rintro p ⟨hp, hl⟩ ⟨_, hr⟩
      obtain ⟨s, hs⟩ := exists_side_height_nonneg p
      exact ((hb.normalCoord_sign s hp hs).2.mp hr).not_ge
        (((ha.normalCoord_nonpos_iff s hp hs).mp hl).trans (h s))
    · rintro p ⟨hp, hl⟩ ⟨_, hr⟩
      obtain ⟨s, hs⟩ := exists_side_height_nonneg p
      exact ((ha.normalCoord_sign s hp hs).1.mp hl).not_ge
        ((h s).trans ((hb.normalCoord_nonneg_iff s hp hs).mp hr))

theorem caps_touch (h : ∀ s, O.arcPos s (A.endpoint s) ≤ O.arcPos s (B.endpoint s))
    (k : Side) (he : ∀ s, A.endpoint s = B.endpoint s ↔ s = k) :
    let incoming := O.circle ∩ {p | A.normalCoord p ≤ 0}
    let outgoing := O.circle ∩ {p | 0 ≤ B.normalCoord p}
    StrongCaps O incoming outgoing ∧ incoming ∩ outgoing = {A.endpoint k} := by
  refine ⟨(ha.strongCaps_iff hb).mpr h, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · refine ⟨⟨ha.on_circle _, (A.normalCoord_endpoint _).le⟩, ha.on_circle _, ?_⟩
    rw [(he k).mpr rfl]
    exact (B.normalCoord_endpoint _).ge
  · rintro p ⟨⟨hp, hl⟩, _, hr⟩
    obtain ⟨s, hs⟩ := exists_side_height_nonneg p
    have h₁ := (ha.normalCoord_nonpos_iff s hp hs).mp hl
    have h₂ := (hb.normalCoord_nonneg_iff s hp hs).mp hr
    have heq := O.arcPos_injOn s (ha.on_circle s) (hb.on_circle s)
      ((h s).antisymm (h₂.trans h₁))
    rw [← (he s).mp heq]
    exact O.arcPos_injOn s hp (ha.on_circle s) (h₁.antisymm ((h s).trans h₂))

theorem rail_on_side (s : Side) :
    {p ∈ O.circle | 0 ≤ s.height p ∧ 0 ≤ A.normalCoord p ∧ B.normalCoord p ≤ 0} =
      gateArc O A B s := by
  have hl := (ha.endpoint_arcPos_mem s).1.le
  have hr := (hb.endpoint_arcPos_mem s).2.le
  ext p
  constructor
  · rintro ⟨hp, hs, ha', hb'⟩
    exact ⟨O.arcPos s p, ⟨(ha.normalCoord_nonneg_iff s hp hs).mp ha',
      (hb.normalCoord_nonpos_iff s hp hs).mp hb'⟩, O.arcPoint_arcPos s hp⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hs, he⟩ := ha.arcPoint_spec s (Icc_subset_Icc hl hr ht)
    have hp := O.arcPoint_mem_circle s t
    exact ⟨hp, hs, (ha.normalCoord_nonneg_iff s hp hs).mpr (ht.1.trans_eq he.symm),
      (hb.normalCoord_nonpos_iff s hp hs).mpr (he.trans_le ht.2)⟩

theorem remaining_rails :
    O.circle \ ((O.circle ∩ {p | A.normalCoord p < 0}) ∪ (O.circle ∩ {p | 0 < B.normalCoord p})) =
      ⋃ s, gateArc O A B s := by
  simp_rw [← ha.rail_on_side hb]
  ext p
  rw [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨s, hs⟩ := exists_side_height_nonneg p
    exact ⟨s, hp, hs, le_of_not_gt fun h => hn (.inl ⟨hp, h⟩),
      le_of_not_gt fun h => hn (.inr ⟨hp, h⟩)⟩
  · rintro ⟨s, hp, _, hl, hr⟩
    exact ⟨hp, fun h => h.elim (fun h => hl.not_gt h.2) (fun h => hr.not_gt h.2)⟩

end IsChord

theorem IsChord.gateArc_singleton {A B : PlanarGate} (ha : A.IsChord O) (s : Side)
    (he : A.endpoint s = B.endpoint s) : gateArc O A B s = {A.endpoint s} := by
  rw [gateArc, ← he, Icc_self, image_singleton, O.arcPoint_arcPos s (ha.on_circle s)]

namespace Pencil

variable {A B : PlanarGate} {L R : Disk}

theorem chords (H : G.Pencil L R) : G.IsChord L ∧ G.IsChord R := by
  have h (s : Side) : G.endpoint s ∈ L.circle ∩ R.circle := by
    rw [H.crossing]
    cases s <;> simp
  exact ⟨⟨H.crosses, fun s => (h s).1⟩, ⟨H.crosses, fun s => (h s).2⟩⟩

theorem cap_interiors (H : G.Pencil L R) :
    capInterior L (L.circle ∩ R.closedDisk) = L.circle ∩ R.openDisk ∧
    capInterior R (R.circle ∩ L.closedDisk) = R.circle ∩ L.openDisk := by
  rw [H.outgoing_cap, H.incoming_cap, H.outgoing_open_cap, H.incoming_open_cap]
  exact ⟨H.chords.1.front_interior, H.chords.2.back_interior⟩

theorem connecting_caps (ha : A.Pencil L O) (hb : B.Pencil O R)
    (h : ∀ s, O.arcPos s (A.endpoint s) ≤ O.arcPos s (B.endpoint s)) :
    StrongCaps O (O.circle ∩ L.closedDisk) (O.circle ∩ R.closedDisk) ∧
    O.circle \ (L.openDisk ∪ R.openDisk) = ⋃ s, gateArc O A B s := by
  rw [ha.incoming_cap, hb.outgoing_cap, ← sdiff_self_inter, inter_union_distrib_left,
    ha.incoming_open_cap, hb.outgoing_open_cap]
  exact ⟨(ha.chords.2.strongCaps_iff hb.chords.1).mpr h,
    ha.chords.2.remaining_rails hb.chords.1⟩

end Pencil
end PlanarGate

variable {R : ODERootData} {n i : ℕ} (C : LowerNumericCertificate R)
  (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
include C hi

theorem cellDisk_chords :
    (nodeGate R k i).IsChord (cellDisk C k hi) ∧
    (nodeGate R k (i + 1)).IsChord (cellDisk C k hi) := by
  let M := meshes R n k
  have h := (M.node_strictMono (Nat.lt_succ_self i)).le
  have chord (t : ℝ) (ht : t ∈ Icc (M.node i) (M.node (i + 1))) :
      (cellGate R k i t).IsChord (cellDisk C k hi) :=
    ⟨cellGate_crossesAxis C k hi ht, cellGate_endpoint_mem_circle C k hi ht⟩
  rw [← cellGate_left, ← cellGate_right]
  exact ⟨chord _ (left_mem_Icc.mpr h), chord _ (right_mem_Icc.mpr h)⟩

end DelaunayStretch.LowerBound
