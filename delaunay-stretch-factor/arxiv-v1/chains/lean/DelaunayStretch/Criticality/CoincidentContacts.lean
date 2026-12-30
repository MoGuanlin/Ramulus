module

public import DelaunayStretch.Criticality.MergeWalks

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Set Side

theorem Disk.arcPos_le_entrance_of_power_nonpos (O Q : Disk) (s : Side) {c a p : Pt}
    (hx : x Q.center < x O.center) (hy : y c = 0) (hc : c ∈ O.openDisk)
    (he : Q.power c = O.power c)
    (ha : ∀ q ∈ O.circle ∩ Q.circle, 0 ≤ s.height q → q = a)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) (hpQ : Q.power p ≤ 0) :
    O.arcPos s p ≤ O.arcPos s a := by
  obtain ⟨hl, hr⟩ := (O.mem_openDisk_on_axis_iff hy).mp hc
  have h := O.axialLeft_lt_axialRight_iff.mp (hl.trans hr)
  obtain ⟨hz, hright⟩ := (O.axis_ends s h hy hc).2
  have hd := Q.powerDiff_sub_of_y_eq O (hz.trans hy.symm)
  rw [powerDiff_apply, powerDiff_apply, he, sub_self, sub_zero,
    (O.power_eq_zero_iff _).mpr (O.arcPoint_mem_circle s _), sub_zero] at hd
  have hpos : 0 < Q.power (O.arcPoint s (O.arcHalfAngle s)) := by
    rw [hd]
    exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr hx)) (sub_pos.mpr hright)
  have hm := (O.arcPos_mem_iff s h hp).mpr hs
  have hp' : Q.power (O.arcPoint s (O.arcPos s p)) ≤ 0 := by rwa [O.arcPoint_arcPos s hp]
  have hcross := O.arcPos_mem_of_power s h ha hm hp' (O.arcPoint_mem_circle s _)
    ((s.height_eq_zero_iff _).mpr hz).ge hpos.le
  have hθ := (O.arcHalfAngle_spec s h).1
  rw [O.arcPos_arcPoint s ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.le⟩,
    uIcc_of_le hm.2] at hcross
  exact hcross.1

namespace DiskChain.WeakChain

variable {n : ℕ} (W : WeakChain n)

theorem x_contact_eq_iff (k l : Fin (n + 2)) :
    x (W.contact k) = x (W.contact l) ↔ W.contact k = W.contact l :=
  ⟨fun hx => PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, (W.axis _).trans (W.axis _).symm⟩),
    congrArg x⟩

def openGate (k : Fin (n + 2)) : Set Pt :=
  openSegment ℝ (W.pos (tag k upper)) (W.pos (tag k lower))

theorem contact_mem_openGate (k : Fin (n + 2)) : W.contact k ∈ W.openGate k := by
  cases k using Fin.cases with
  | zero => simp only [openGate, tag_zero, openSegment_same, mem_singleton_iff, W.start]
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, openGate, tag_last, openSegment_same, mem_singleton_iff, W.finish]
    | cast j => simpa only [openGate, tag_gate] using W.contact_mem j

theorem tag_height_nonneg (k : Fin (n + 2)) (s : Side) : 0 ≤ s.height (W.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => rw [tag_zero, ← W.start]; exact ((s.height_eq_zero_iff _).mpr (W.axis _)).ge
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, ← W.finish]
      exact ((s.height_eq_zero_iff _).mpr (W.axis _)).ge
    | cast j =>
      rw [tag_gate]
      cases s
      · exact (W.straddle j).1.le
      · exact neg_nonneg.mpr (W.straddle j).2.le

theorem powerDiff_eq_zero_of_mem_openGate (j : Fin n) {p : Pt}
    (hp : p ∈ W.openGate j.castSucc.succ) :
    (W.disk j.castSucc).powerDiff (W.disk j.succ) p = 0 := by
  have hz (s : Side) :
      (W.disk j.castSucc).powerDiff (W.disk j.succ) (W.pos (.gate j s)) = 0 := by
    rw [Disk.powerDiff_apply, ((W.disk _).power_eq_zero_iff _).mpr (W.gate_on j s).1,
      ((W.disk _).power_eq_zero_iff _).mpr (W.gate_on j s).2, sub_self]
  have hm := mem_image_of_mem ((W.disk j.castSucc).powerDiff (W.disk j.succ)) hp
  rwa [openGate, tag_gate, tag_gate, image_openSegment, hz, hz, openSegment_same,
    mem_singleton_iff] at hm

variable (hd : StrictMono fun i => x (W.disk i).center)

include hd

theorem eq_gate_of_height (j : Fin n) (s : Side) (p : Pt)
    (hp : p ∈ (W.disk j.succ).circle ∩ (W.disk j.castSucc).circle)
    (hs : 0 ≤ s.height p) : p = W.pos (.gate j s) := by
  rw [inter_comm, W.crossing_of_ne j (W.strictMono_centers_iff.mp hd j),
    mem_insert_iff, mem_singleton_iff] at hp
  obtain ⟨ha, hb⟩ := W.straddle j
  cases s
  · exact hp.resolve_right fun he => hb.not_ge (he ▸ hs : 0 ≤ y (W.pos (.gate j lower)))
  · exact hp.resolve_left fun he => ha.not_ge (he ▸ neg_nonneg.mp hs)

theorem exit_powerDiff (j : Fin n) (s : Side) :
    let d := (W.disk j.castSucc).powerDiff (W.disk j.succ) (W.pos (tag j.succ.succ s))
    0 ≤ d ∧ (d = 0 ↔ W.pos (tag j.succ.castSucc s) = W.pos (tag j.succ.succ s)) := by
  have hp := W.exit_on j.succ s
  have he := W.powerDiff_eq_zero_of_mem_openGate j (W.contact_mem_openGate _)
  rw [Disk.powerDiff_apply, sub_eq_zero] at he
  dsimp only
  rw [Disk.powerDiff_apply, ((W.disk _).power_eq_zero_iff _).mpr hp, sub_zero]
  have hle (h : (W.disk j.castSucc).power (W.pos (tag j.succ.succ s)) ≤ 0) :
      W.pos (tag j.succ.castSucc s) = W.pos (tag j.succ.succ s) := by
    have hrev := (W.disk j.succ).arcPos_le_entrance_of_power_nonpos (W.disk j.castSucc) s
      (hd j.castSucc_lt_succ) (W.axis _) (W.contact_interior j).2 he (W.eq_gate_of_height hd j s)
      hp (W.tag_height_nonneg _ s) h
    refine (W.disk j.succ).arcPos_injOn s (W.entrance_on _ _) hp ((W.ordered _ _).antisymm ?_)
    rwa [Fin.castSucc_succ, tag_gate]
  have hz (h : W.pos (tag j.succ.castSucc s) = W.pos (tag j.succ.succ s)) :
      (W.disk j.castSucc).power (W.pos (tag j.succ.succ s)) = 0 := by
    rw [← h, Fin.castSucc_succ, tag_gate]
    exact ((W.disk _).power_eq_zero_iff _).mpr (W.gate_on j s).1
  exact ⟨le_of_not_gt fun h => h.ne (hz (hle h.le)), fun h => hle h.le, hz⟩

theorem pos_eq_of_mem_openGates (j : Fin n) {p : Pt}
    (hin : p ∈ W.openGate j.succ.castSucc) (hout : p ∈ W.openGate j.succ.succ) (s : Side) :
    W.pos (tag j.succ.castSucc s) = W.pos (tag j.succ.succ s) := by
  let f := (W.disk j.castSucc).powerDiff (W.disk j.succ)
  let d := fun t => f (W.pos (tag j.succ.succ t))
  rw [Fin.castSucc_succ] at hin
  have hp : f p = 0 := W.powerDiff_eq_zero_of_mem_openGate j hin
  have hm : 0 ∈ openSegment ℝ (d upper) (d lower) := by
    have h := mem_image_of_mem f hout
    rwa [openGate, image_openSegment, hp] at h
  have he : d upper = d lower := by
    by_contra hne
    rw [openSegment_eq_Ioo' hne] at hm
    exact (le_min (W.exit_powerDiff hd j upper).1 (W.exit_powerDiff hd j lower).1).not_gt hm.1
  rw [he, openSegment_same, mem_singleton_iff] at hm
  apply (W.exit_powerDiff hd j s).2.mp
  cases s
  · exact he.trans hm.symm
  · exact hm.symm

theorem pos_eq_of_contact_eq {i : Fin (n + 1)} (he : W.contact i.castSucc = W.contact i.succ)
    (s : Side) : W.pos (tag i.castSucc s) = W.pos (tag i.succ s) := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (W.internal_of_contact_eq he).1
  exact W.pos_eq_of_mem_openGates hd j (W.contact_mem_openGate _)
    (he.symm ▸ W.contact_mem_openGate j.succ.succ) s

theorem pos_eq_of_contact_eq_of_le {k l : Fin (n + 2)} (hkl : k ≤ l)
    (he : W.contact k = W.contact l) (s : Side) : W.pos (tag k s) = W.pos (tag l s) := by
  induction l using Fin.induction with
  | zero => rw [le_antisymm hkl (Fin.zero_le k)]
  | succ i ih =>
    rcases hkl.eq_or_lt with rfl | hlt
    · rfl
    have hki := (Fin.succ_le_or_le_castSucc k i).resolve_left hlt.not_ge
    have hx := W.contacts.eq_of_ge_of_le (congrArg x he) hki i.castSucc_le_succ
    have hm := (W.x_contact_eq_iff i.castSucc k).mp hx
    exact (ih hki hm.symm).trans (W.pos_eq_of_contact_eq hd (hm.trans he) s)

theorem contact_eq_iff_pos_eq (k l : Fin (n + 2)) :
    W.contact k = W.contact l ↔ ∀ s, W.pos (tag k s) = W.pos (tag l s) := by
  constructor
  · intro he s
    rcases le_total k l with h | h
    · exact W.pos_eq_of_contact_eq_of_le hd h he s
    · exact (W.pos_eq_of_contact_eq_of_le hd h he.symm s).symm
  · intro h
    simp only [contact, formalContact, h]

theorem contact_eq_iff_rails_zero (i : Fin (n + 1)) :
    W.contact i.castSucc = W.contact i.succ ↔ ∀ s, W.rail i s = 0 := by
  simp only [W.contact_eq_iff_pos_eq hd, W.rail_eq_zero_iff]

theorem contact_lt_iff_pos_rail (i : Fin (n + 1)) :
    x (W.contact i.castSucc) < x (W.contact i.succ) ↔ ∃ s, 0 < W.rail i s := by
  have hnonneg (s) : 0 ≤ W.rail i s := W.weight_nonneg (.rail i s)
  rw [lt_iff_le_and_ne, and_iff_right (W.contacts i.castSucc_le_succ)]
  simp only [Ne, W.x_contact_eq_iff, W.contact_eq_iff_rails_zero hd, not_forall,
    lt_iff_le_and_ne', hnonneg, true_and]

theorem strictMono_contacts_iff_pos_rail :
    StrictMono (fun k => x (W.contact k)) ↔ ∀ i, ∃ s, 0 < W.rail i s := by
  rw [Fin.strictMono_iff_lt_succ]
  exact forall_congr' (W.contact_lt_iff_pos_rail hd)

theorem exists_zero_rails_of_not_strictMono_contacts
    (hc : ¬ StrictMono fun k => x (W.contact k)) :
    ∃ j : Fin n, j.succ ≠ Fin.last n ∧ ∀ s, W.rail j.succ s = 0 := by
  simp only [W.strictMono_contacts_iff, not_forall, Ne, not_not] at hc
  obtain ⟨i, he⟩ := hc
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (W.internal_of_contact_eq he).1
  exact ⟨j, (W.internal_of_contact_eq he).2, (W.contact_eq_iff_rails_zero hd _).mp he⟩

end DiskChain.WeakChain
end DelaunayStretch
