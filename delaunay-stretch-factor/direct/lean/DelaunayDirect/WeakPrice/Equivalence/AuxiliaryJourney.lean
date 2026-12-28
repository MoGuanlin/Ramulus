module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDevelopment
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement

variable {n : ℕ} {i j k : Fin (n + 1)} {p q : Fin (n + 2) → ℂ}

def journeyLength (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, dist (p k.castSucc) (p k.succ)

@[simp] theorem journeyLength_singleton (i : Fin (n + 1)) (p : Fin (n + 2) → ℂ) :
    journeyLength i i p = dist (p i.castSucc) (p i.succ) := by
  simp [journeyLength]

theorem continuous_journeyLength (i j : Fin (n + 1)) : Continuous (journeyLength i j) :=
  continuous_finsetSum _ fun k _ => (continuous_apply k.castSucc).dist (continuous_apply k.succ)

theorem journeyLength_congr (h : EqOn p q (Icc i.castSucc j.succ)) :
    journeyLength i j p = journeyLength i j q := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_Icc.mp hk
  have hl := Fin.castSucc_le_castSucc_iff.mpr hi
  have hr := Fin.succ_le_succ_iff.mpr hj
  rw [h ⟨hl, k.castSucc_le_succ.trans hr⟩, h ⟨hl.trans k.castSucc_le_succ, hr⟩]

theorem journeyLength_eq_zero_iff :
    journeyLength i j p = 0 ↔ ∀ k ∈ Icc i j, p k.castSucc = p k.succ := by
  rw [journeyLength, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dist_nonneg)]
  simp only [Finset.mem_Icc, mem_Icc, dist_eq_zero]

theorem journeyLength_split {r : Fin n} (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) :
    journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p := by
  have hd : Disjoint (Finset.Icc i r.castSucc) (Finset.Icc r.succ j) := by
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    exact Fin.castSucc_lt_succ.not_ge
      ((Finset.mem_Icc.mp hk').1.trans (Finset.mem_Icc.mp hk).2)
  have hu : Finset.Icc i r.castSucc ∪ Finset.Icc r.succ j = Finset.Icc i j := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      at hi hj ⊢
    omega
  rw [journeyLength, journeyLength, journeyLength, ← Finset.sum_union hd, hu]

variable (D : AuxiliaryDevelopment n)

def closedCut (a : Fin (n + 2)) : Set ℂ :=
  segment ℝ (D.atCut Separator.L a) (D.atCut Separator.U a)

theorem closedCut_internal (r : Fin n) : D.closedCut r.castSucc.succ =
    segment ℝ (D.separator r).L (D.separator r).U := by
  rw [closedCut, D.atCut_internal, D.atCut_internal]

theorem isCompact_closedCut (a : Fin (n + 2)) : IsCompact (D.closedCut a) := by
  rw [closedCut, segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem closedCut_castSucc_subset (k : Fin (n + 1)) :
    D.closedCut k.castSucc ⊆ (D.cell k).hull := by
  rw [closedCut, D.atCut_castSucc, D.atCut_castSucc,
    ← (D.cell k).lowerPoint_zero, ← (D.cell k).upperPoint_zero]
  exact (convex_polygonHull _ _ _).segment_subset
    ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)

theorem closedCut_succ_subset (k : Fin (n + 1)) :
    D.closedCut k.succ ⊆ (D.cell k).hull := by
  rw [closedCut, D.atCut_succ, D.atCut_succ,
    ← (D.cell k).lowerPoint_last, ← (D.cell k).upperPoint_last]
  exact (convex_polygonHull _ _ _).segment_subset
    ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)

structure Journey (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop where
  le : i ≤ j
  start_mem : p i.castSucc ∈ (D.cell i).hull
  end_mem : p j.succ ∈ (D.cell j).hull
  mark_mem : ∀ a ∈ Ioo i.castSucc j.succ, p a ∈ D.closedCut a

namespace Journey

variable {D} (h : D.Journey i j p)
include h

theorem endpoints_mem (hk : k ∈ Icc i j) :
    p k.castSucc ∈ (D.cell k).hull ∧ p k.succ ∈ (D.cell k).hull := by
  constructor
  · rcases hk.1.eq_or_lt with rfl | hlt
    · exact h.start_mem
    · exact D.closedCut_castSucc_subset k (h.mark_mem _
        ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, Fin.castSucc_lt_succ_iff.mpr hk.2⟩)
  · rcases hk.2.eq_or_lt with rfl | hlt
    · exact h.end_mem
    · exact D.closedCut_succ_subset k (h.mark_mem _
        ⟨Fin.castSucc_lt_succ_iff.mpr hk.1, Fin.succ_lt_succ_iff.mpr hlt⟩)

theorem restrict {l r : Fin (n + 1)} (hil : i ≤ l) (hlr : l ≤ r) (hrj : r ≤ j) :
    D.Journey l r p :=
  ⟨hlr, (h.endpoints_mem ⟨hil, hlr.trans hrj⟩).1, (h.endpoints_mem ⟨hil.trans hlr, hrj⟩).2,
    fun a ha => h.mark_mem a (Ioo_subset_Ioo (Fin.castSucc_le_castSucc_iff.mpr hil)
      (Fin.succ_le_succ_iff.mpr hrj) ha)⟩

theorem split {r : Fin n} (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    D.Journey i r.castSucc p ∧ D.Journey r.succ j p ∧
      journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p :=
  ⟨h.restrict le_rfl hi (r.castSucc_le_succ.trans hj),
    h.restrict (hi.trans r.castSucc_le_succ) hj le_rfl, journeyLength_split hi hj p⟩

end Journey

def journeyMarks (i j : Fin (n + 1)) (X Y : ℂ) : Set (Fin (n + 2) → ℂ) :=
  Set.pi univ fun a => if a ≤ i.castSucc then {X} else
    if j.succ ≤ a then {Y} else D.closedCut a

theorem isCompact_journeyMarks (i j : Fin (n + 1)) (X Y : ℂ) :
    IsCompact (D.journeyMarks i j X Y) := by
  apply isCompact_univ_pi
  intro a
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_singleton
  · exact D.isCompact_closedCut a

theorem journeyMarks_nonempty (i j : Fin (n + 1)) (X Y : ℂ) :
    (D.journeyMarks i j X Y).Nonempty := by
  apply univ_pi_nonempty_iff.mpr
  intro a
  split_ifs
  · exact singleton_nonempty _
  · exact singleton_nonempty _
  · exact ⟨_, left_mem_segment ℝ _ _⟩

theorem exists_isMinOn_journeyLength (i j : Fin (n + 1)) (X Y : ℂ) :
    ∃ p ∈ D.journeyMarks i j X Y, IsMinOn (journeyLength i j) (D.journeyMarks i j X Y) p :=
  (D.isCompact_journeyMarks i j X Y).exists_isMinOn (D.journeyMarks_nonempty i j X Y)
    (continuous_journeyLength i j).continuousOn

theorem journeyMarks_spec {D : AuxiliaryDevelopment n} {X Y : ℂ} (hij : i ≤ j)
    (hp : p ∈ D.journeyMarks i j X Y) :
    p i.castSucc = X ∧ p j.succ = Y ∧ ∀ a ∈ Ioo i.castSucc j.succ, p a ∈ D.closedCut a := by
  have h := Fin.castSucc_lt_succ_iff.mpr hij
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · simpa only [ite_true, le_refl, mem_singleton_iff] using hp i.castSucc (mem_univ _)
  · simpa only [ite_eq_right h.not_ge, ite_true, le_refl, mem_singleton_iff] using
      hp j.succ (mem_univ _)
  · simpa only [ite_eq_right ha.1.not_ge, ite_eq_right ha.2.not_ge] using hp a (mem_univ _)

theorem journey_of_mem_journeyMarks (hij : i ≤ j) {X Y : ℂ} (hx : X ∈ (D.cell i).hull)
    (hy : Y ∈ (D.cell j).hull) (hp : p ∈ D.journeyMarks i j X Y) :
    D.Journey i j p := by
  obtain ⟨hs, ht, ha⟩ := journeyMarks_spec hij hp
  exact ⟨hij, hs.symm ▸ hx, ht.symm ▸ hy, ha⟩

theorem Journey.exists_mem_journeyMarks {D : AuxiliaryDevelopment n} (h : D.Journey i j p) :
    ∃ q ∈ D.journeyMarks i j (p i.castSucc) (p j.succ), EqOn q p (Icc i.castSucc j.succ) := by
  refine ⟨fun a => if a ≤ i.castSucc then p i.castSucc else
      if j.succ ≤ a then p j.succ else p a, ?_, ?_⟩
  · intro a _
    dsimp only
    split_ifs with hl hr
    · exact mem_singleton _
    · exact mem_singleton _
    · exact h.mark_mem a ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩
  · intro a ha
    dsimp only
    split_ifs with hl hr
    · exact congrArg p (ha.1.antisymm hl)
    · exact congrArg p (hr.antisymm ha.2)
    · rfl

structure ShortestJourney (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop
    extends D.Journey i j p where
  minimal : ∀ {q}, D.Journey i j q → q i.castSucc = p i.castSucc → q j.succ = p j.succ →
    journeyLength i j p ≤ journeyLength i j q

theorem exists_shortestJourney (hij : i ≤ j) {X Y : ℂ} (hx : X ∈ (D.cell i).hull)
    (hy : Y ∈ (D.cell j).hull) :
    ∃ p, D.ShortestJourney i j p ∧ p i.castSucc = X ∧ p j.succ = Y := by
  obtain ⟨p, hp, hm⟩ := D.exists_isMinOn_journeyLength i j X Y
  obtain ⟨hs, ht, _⟩ := journeyMarks_spec hij hp
  refine ⟨p, ⟨D.journey_of_mem_journeyMarks hij hx hy hp, ?_⟩, hs, ht⟩
  intro q hq h₁ h₂
  obtain ⟨r, hr, he⟩ := hq.exists_mem_journeyMarks
  rw [h₁, h₂, hs, ht] at hr
  exact (isMinOn_iff.mp hm r hr).trans_eq (journeyLength_congr he)

theorem Journey.exists_shortest_le {D : AuxiliaryDevelopment n} (h : D.Journey i j p) :
    ∃ q, D.ShortestJourney i j q ∧ q i.castSucc = p i.castSucc ∧ q j.succ = p j.succ ∧
      journeyLength i j q ≤ journeyLength i j p := by
  obtain ⟨q, hq, hs, ht⟩ := D.exists_shortestJourney h.le h.start_mem h.end_mem
  exact ⟨q, hq, hs, ht, hq.minimal h hs.symm ht.symm⟩

theorem ShortestJourney.restrict {D : AuxiliaryDevelopment n} (h : D.ShortestJourney i j p)
    {l r : Fin (n + 1)} (hil : i ≤ l) (hlr : l ≤ r) (hrj : r ≤ j) :
    D.ShortestJourney l r p := by
  refine ⟨h.toJourney.restrict hil hlr hrj, ?_⟩
  intro q hq hl hr
  let u (a : Fin (n + 2)) := if a ∈ Ioo l.castSucc r.succ then q a else p a
  have hout (a) (ha : a ≤ l.castSucc ∨ r.succ ≤ a) : u a = p a :=
    ite_eq_right fun hb => ha.elim (not_le.mpr hb.1) (not_le.mpr hb.2)
  have hin : EqOn u q (Icc l.castSucc r.succ) := by
    intro a ha
    rcases ha.1.eq_or_lt with rfl | h₁
    · exact (hout _ (.inl le_rfl)).trans hl.symm
    rcases ha.2.eq_or_lt with rfl | h₂
    · exact (hout _ (.inr le_rfl)).trans hr.symm
    exact ite_eq_left (show a ∈ Ioo l.castSucc r.succ from ⟨h₁, h₂⟩)
  have hs := hout _ (.inl (Fin.castSucc_le_castSucc_iff.mpr hil))
  have ht := hout _ (.inr (Fin.succ_le_succ_iff.mpr hrj))
  have hu : D.Journey i j u := by
    refine ⟨h.le, hs.symm ▸ h.start_mem, ht.symm ▸ h.end_mem, fun a ha => ?_⟩
    exact iteInduction (fun hb => hq.mark_mem a hb) (fun _ => h.mark_mem a ha)
  have he : journeyLength l r u - journeyLength l r p =
      journeyLength i j u - journeyLength i j p := by
    unfold journeyLength
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_subset (Finset.Icc_subset_Icc hil hrj) fun k _ hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hkl | hrk
    · have he := Fin.succ_le_castSucc_iff.mpr hkl
      rw [hout _ (.inl (k.castSucc_le_succ.trans he)), hout _ (.inl he), sub_self]
    · have he := Fin.succ_le_castSucc_iff.mpr hrk
      rw [hout _ (.inr he), hout _ (.inr (he.trans k.castSucc_le_succ)), sub_self]
  rw [journeyLength_congr hin] at he
  exact sub_nonneg.mp (he.trans_ge (sub_nonneg.mpr (h.minimal hu hs ht)))

abbrev fullJourneys := D.journeyMarks 0 (Fin.last n) 0 1

theorem mem_fullJourneys_iff : p ∈ D.fullJourneys ↔
    p 0 = 0 ∧ p (Fin.last _) = 1 ∧ ∀ r : Fin n, p r.castSucc.succ ∈
      segment ℝ (D.separator r).L (D.separator r).U := by
  constructor
  · intro hp
    obtain ⟨hs, ht, ha⟩ := journeyMarks_spec (Fin.zero_le (Fin.last n)) hp
    refine ⟨hs, ht, fun r => ?_⟩
    rw [← D.closedCut_internal]
    exact ha _ ⟨r.castSucc.succ_pos, r.succ.castSucc_lt_last⟩
  · rintro ⟨hs, ht, ha⟩ a _
    change p a ∈ if a ≤ 0 then ({0} : Set ℂ) else
      if Fin.last (n + 1) ≤ a then {1} else D.closedCut a
    split_ifs with hl hr
    · rw [hl.antisymm (Fin.zero_le a), mem_singleton_iff, hs]
    · rw [a.le_last.antisymm hr, mem_singleton_iff, ht]
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k, rfl⟩
      · exact (hl le_rfl).elim
      rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
      · rw [D.closedCut_internal]
        exact ha r
      · exact (hr le_rfl).elim

theorem journey_of_mem_fullJourneys (hp : p ∈ D.fullJourneys) :
    D.Journey 0 (Fin.last n) p := by
  refine D.journey_of_mem_journeyMarks (Fin.zero_le _) ?_ ?_ hp
  · simpa only [Fin.castSucc_zero, D.mark_zero, Complex.ofReal_zero] using
      D.segment_subset 0 (left_mem_segment ℝ _ _)
  · simpa only [Fin.succ_last, D.mark_last, Complex.ofReal_one] using
      D.segment_subset (Fin.last n) (right_mem_segment ℝ _ _)

def axisMarks (a : Fin (n + 2)) : ℂ := D.mark a

theorem axisMarks_mem_fullJourneys : D.axisMarks ∈ D.fullJourneys := by
  rw [D.mem_fullJourneys_iff]
  refine ⟨by simp [axisMarks], by simp [axisMarks], fun r => ?_⟩
  rw [axisMarks, D.mark_internal]
  exact openSegment_subset_segment ℝ _ _ (D.separator r).onSide

theorem journeyLength_axisMarks :
    journeyLength 0 (Fin.last n) D.axisMarks = 1 := by
  have hall : Finset.Icc 0 (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun k => Finset.mem_Icc.mpr ⟨Fin.zero_le _, k.le_last⟩
  rw [journeyLength, hall]
  exact D.sum_lengths

theorem exists_shortest_split_of_endpoint (hp : p ∈ D.fullJourneys) {r : Fin n}
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v ∧
      ∃ q s, D.ShortestJourney 0 r.castSucc q ∧ D.ShortestJourney r.succ (Fin.last n) s ∧
        q 0 = 0 ∧ q r.castSucc.succ = D.develop v ∧ s r.succ.castSucc = D.develop v ∧
        s (Fin.last _) = 1 ∧ journeyLength 0 r.castSucc q + journeyLength r.succ (Fin.last n) s ≤
          journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, he, hv⟩ : ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v := by
    rcases hv with hl | hu
    · exact ⟨_, Sym2.mem_mk_left _ _, hl.trans (D.develop_joinLower r).symm⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, hu.trans (D.develop_joinUpper r).symm⟩
  obtain ⟨hx, hy, _⟩ := D.mem_fullJourneys_iff.mp hp
  obtain ⟨hl, hr, hsum⟩ := (D.journey_of_mem_fullJourneys hp).split
    (Fin.zero_le r.castSucc) r.succ.le_last
  obtain ⟨q, hq, hq₀, hq₁, h₁⟩ := hl.exists_shortest_le
  obtain ⟨s, hs, hs₀, hs₁, h₂⟩ := hr.exists_shortest_le
  exact ⟨v, he, hv, q, s, hq, hs, hq₀.trans hx, hq₁.trans hv, hs₀.trans hv, hs₁.trans hy,
    (add_le_add h₁ h₂).trans_eq hsum.symm⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
