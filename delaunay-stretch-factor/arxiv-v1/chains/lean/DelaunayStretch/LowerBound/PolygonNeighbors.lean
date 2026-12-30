module

public import DelaunayStretch.LowerBound.SideDistances
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.Disk
open Side Set Real
attribute [local instance] LinearOrder.toCircularOrder

variable {O : Disk} {T : Finset Pt} {a b v p q : Pt}

def clockwiseGap (O : Disk) (a b : Pt) : ℝ :=
  if O.arcPos upper a ≤ O.arcPos upper b then O.arcPos upper b - O.arcPos upper a
  else O.arcPos upper b - O.arcPos upper a + 2 * π

theorem clockwiseGap_pos (ha : a ∈ O.circle) (hb : b ∈ O.circle) (hne : a ≠ b) :
    0 < O.clockwiseGap a b := by
  have h := (O.arcPos_injOn upper).ne ha hb hne
  unfold clockwiseGap
  split
  · exact sub_pos.mpr (lt_of_le_of_ne ‹_› h)
  · linarith only [(O.half_arcPos_sub_mem upper b a).1]

theorem clockwiseGap_add_reverse (ha : a ∈ O.circle) (hb : b ∈ O.circle) (hne : a ≠ b) :
    O.clockwiseGap a b + O.clockwiseGap b a = 2 * π := by
  have h := (O.arcPos_injOn upper).ne ha hb hne
  unfold clockwiseGap
  grind

theorem clockwiseGap_add_of_sbtw
    (h : sbtw (O.arcPos upper a) (O.arcPos upper v) (O.arcPos upper b)) :
    O.clockwiseGap a v + O.clockwiseGap v b = O.clockwiseGap a b := by
  rw [sbtw_iff] at h
  unfold clockwiseGap
  grind

theorem clockwiseGap_lt_of_sbtw (hv : v ∈ O.circle) (hb : b ∈ O.circle)
    (h : sbtw (O.arcPos upper a) (O.arcPos upper v) (O.arcPos upper b)) :
    O.clockwiseGap a v < O.clockwiseGap a b := by
  have hne : v ≠ b := by rintro rfl; exact sbtw_irrefl_right h
  rw [← clockwiseGap_add_of_sbtw h]
  exact lt_add_of_pos_right _ (clockwiseGap_pos hv hb hne)

theorem ClockwiseNext.left_mem (h : O.ClockwiseNext T a b) : a ∈ O.boundarySites T := h.1

theorem ClockwiseNext.right_mem (h : O.ClockwiseNext T a b) : b ∈ O.boundarySites T := h.2.1

theorem ClockwiseNext.ne (h : O.ClockwiseNext T a b) : a ≠ b := h.2.2.1

theorem ClockwiseNext.not_sbtw (h : O.ClockwiseNext T a b) (hp : p ∈ O.boundarySites T) :
    ¬sbtw (O.arcPos upper a) (O.arcPos upper p) (O.arcPos upper b) := h.2.2.2 p hp

theorem ClockwiseNext.sbtw_of_mem (h : O.ClockwiseNext T a b)
    (hp : p ∈ O.boundarySites T) (hpa : p ≠ a) (hpb : p ≠ b) :
    sbtw (O.arcPos upper a) (O.arcPos upper b) (O.arcPos upper p) := by
  have hba := btw_iff_not_sbtw.mpr (h.not_sbtw hp)
  apply sbtw_iff_not_btw.mpr
  intro hrev
  rcases hba.cyclic_right.antisymm hrev with he | he | he
  · exact h.ne (O.arcPos_injOn upper h.left_mem.2 h.right_mem.2 he)
  · exact hpb (O.arcPos_injOn upper hp.2 h.right_mem.2 he.symm)
  · exact hpa (O.arcPos_injOn upper hp.2 h.left_mem.2 he)

theorem ClockwiseNext.unique_left (h : O.ClockwiseNext T a b) (h' : O.ClockwiseNext T p b) :
    a = p := by
  by_contra hne
  exact h'.not_sbtw h.left_mem (h.sbtw_of_mem h'.left_mem (Ne.symm hne) h'.ne).cyclic_right

theorem existsUnique_clockwiseNext (hT : (T : Set Pt) ⊆ O.circle) (hc : 2 ≤ T.card)
    (hv : v ∈ T) : ∃! b, O.ClockwiseNext T v b := by
  obtain ⟨b, hb, hmin⟩ := (T.erase v).exists_min_image (O.clockwiseGap v)
    (Finset.one_lt_card_iff_nontrivial.mp hc).erase_nonempty
  obtain ⟨hbv, hb⟩ := Finset.mem_erase.mp hb
  refine existsUnique_of_exists_of_unique ⟨b, ⟨hv, hT hv⟩, ⟨hb, hT hb⟩, hbv.symm, ?_⟩
    (fun _ _ => ClockwiseNext.unique)
  intro p hp h
  have hpv : p ≠ v := by rintro rfl; exact sbtw_irrefl_left h
  have hlt := clockwiseGap_lt_of_sbtw hp.2 (hT hb) h
  exact hlt.not_ge (hmin p (Finset.mem_erase.mpr ⟨hpv, hp.1⟩))

theorem existsUnique_clockwisePrev (hT : (T : Set Pt) ⊆ O.circle) (hc : 2 ≤ T.card)
    (hv : v ∈ T) : ∃! a, O.ClockwiseNext T a v := by
  obtain ⟨a, ha, hmax⟩ := (T.erase v).exists_max_image (O.clockwiseGap v)
    (Finset.one_lt_card_iff_nontrivial.mp hc).erase_nonempty
  obtain ⟨hav, ha⟩ := Finset.mem_erase.mp ha
  refine existsUnique_of_exists_of_unique ⟨a, ⟨ha, hT ha⟩, ⟨hv, hT hv⟩, hav, ?_⟩
    (fun _ _ => ClockwiseNext.unique_left)
  intro p hp h
  have hpv : p ≠ v := by rintro rfl; exact sbtw_irrefl_right h
  have hlt := clockwiseGap_lt_of_sbtw (hT ha) hp.2 h.cyclic_right
  exact hlt.not_ge (hmax p (Finset.mem_erase.mpr ⟨hpv, hp.1⟩))

theorem ClockwiseNext.asymm (h : O.ClockwiseNext T a b) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 3 ≤ T.card) : ¬O.ClockwiseNext T b a := by
  obtain ⟨p, hp, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset Pt).card < T.card by rw [Finset.card_pair h.ne]; exact hc)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have hp' : p ∈ O.boundarySites T := ⟨hp, hT hp⟩
  exact fun h' => h'.not_sbtw hp' (h.sbtw_of_mem hp' hne.1 hne.2).cyclic_left

theorem ClockwiseNext.ne_of_next (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card) : a ≠ b :=
  fun he => hav.asymm hT hc (he.symm ▸ hvb)

theorem ClockwiseNext.gap_add (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b)
    (hab : a ≠ b) : O.clockwiseGap a v + O.clockwiseGap v b = O.clockwiseGap a b :=
  clockwiseGap_add_of_sbtw (hav.sbtw_of_mem hvb.right_mem hab.symm hvb.ne.symm)

theorem exists_clockwiseNeighbors (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card)
    (hv : v ∈ T) : ∃ a b, O.ClockwiseNext T a v ∧ O.ClockwiseNext T v b ∧ a ≠ b := by
  obtain ⟨a, ha, _⟩ := existsUnique_clockwisePrev hT (by omega) hv
  obtain ⟨b, hb, _⟩ := existsUnique_clockwiseNext hT (by omega) hv
  exact ⟨a, b, ha, hb, ha.ne_of_next hb hT hc⟩

theorem ClockwiseNext.erase (h : O.ClockwiseNext T p q) (hp : p ≠ v) (hq : q ≠ v) :
    O.ClockwiseNext (T.erase v) p q := by
  refine ⟨⟨Finset.mem_erase.mpr ⟨hp, h.left_mem.1⟩, h.left_mem.2⟩,
    ⟨Finset.mem_erase.mpr ⟨hq, h.right_mem.1⟩, h.right_mem.2⟩, h.ne, fun _ hx => ?_⟩
  exact h.not_sbtw ⟨Finset.mem_of_mem_erase hx.1, hx.2⟩

theorem ClockwiseNext.erase_middle (hav : O.ClockwiseNext T a v)
    (hvb : O.ClockwiseNext T v b) (hab : a ≠ b) : O.ClockwiseNext (T.erase v) a b := by
  refine ⟨⟨Finset.mem_erase.mpr ⟨hav.ne, hav.left_mem.1⟩, hav.left_mem.2⟩,
    ⟨Finset.mem_erase.mpr ⟨hvb.ne.symm, hvb.right_mem.1⟩, hvb.right_mem.2⟩, hab, ?_⟩
  intro p hp h
  obtain ⟨hpv, hpT⟩ := Finset.mem_erase.mp hp.1
  have hp' : p ∈ O.boundarySites T := ⟨hpT, hp.2⟩
  have hpa : p ≠ a := by rintro rfl; exact sbtw_irrefl_left h
  have hpb : p ≠ b := by rintro rfl; exact sbtw_irrefl_right h
  have h₁ := hav.sbtw_of_mem hp' hpa hpv
  have h₂ := hvb.sbtw_of_mem hp' hpv hpb
  exact (h₁.trans_left h₂).not_sbtw h.cyclic_left

theorem clockwiseNext_erase_iff (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card)
    (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    O.ClockwiseNext (T.erase v) p q ↔
      (O.ClockwiseNext T p q ∧ p ≠ v ∧ q ≠ v) ∨ (p = a ∧ q = b) := by
  have hnew := hav.erase_middle hvb (hav.ne_of_next hvb hT hc)
  constructor
  · intro h
    obtain ⟨hpv, hp⟩ := Finset.mem_erase.mp h.left_mem.1
    by_cases hpa : p = a
    · subst p
      exact Or.inr ⟨rfl, h.unique hnew⟩
    obtain ⟨r, hr, _⟩ := existsUnique_clockwiseNext hT (by omega) hp
    have hrv : r ≠ v := by
      rintro rfl
      exact hpa (hr.unique_left hav)
    obtain rfl := h.unique (hr.erase hpv hrv)
    exact Or.inl ⟨hr, hpv, hrv⟩
  · rintro (⟨h, hp, hq⟩ | ⟨rfl, rfl⟩)
    · exact h.erase hp hq
    · exact hnew

theorem isFaceEdge_erase_iff (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card)
    (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    O.IsFaceEdge (T.erase v) p q ↔
      (O.IsFaceEdge T p q ∧ p ≠ v ∧ q ≠ v) ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  rw [isFaceEdge_iff_clockwiseNext, clockwiseNext_erase_iff hT hc hav hvb,
    clockwiseNext_erase_iff hT hc hav hvb, isFaceEdge_iff_clockwiseNext]
  tauto

theorem not_isFaceEdge_neighbors (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card)
    (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    ¬O.IsFaceEdge T a b := by
  have hnew := hav.erase_middle hvb (hav.ne_of_next hvb hT (by omega))
  have hcard : 3 ≤ (T.erase v).card := by
    rw [Finset.card_erase_of_mem hav.right_mem.1]
    omega
  intro he
  rcases isFaceEdge_iff_clockwiseNext.mp he with h | h
  · exact hvb.ne (hav.unique h)
  · exact hnew.asymm (fun _ hp => hT (Finset.mem_of_mem_erase hp)) hcard
      (h.erase hvb.ne.symm hav.ne)

def SideBounds (O : Disk) (T : Finset Pt) (f : Pt → ℝ) : Prop :=
  ∀ ⦃p q⦄, O.IsFaceEdge T p q → |f p - f q| ≤ dist p q

def EligibleEar (O : Disk) (T : Finset Pt) (f : Pt → ℝ) (v : Pt) : Prop :=
  4 ≤ T.card ∧ ∃ a b, O.ClockwiseNext T a v ∧ O.ClockwiseNext T v b ∧
    |f a - f b| ≤ dist a b

variable {f : Pt → ℝ}

theorem EligibleEar.mem (h : O.EligibleEar T f v) : v ∈ T := by
  obtain ⟨_, _, _, hav, _⟩ := h
  exact hav.right_mem.1

theorem eligibleEar_iff (hc : 4 ≤ T.card) (hav : O.ClockwiseNext T a v)
    (hvb : O.ClockwiseNext T v b) :
    O.EligibleEar T f v ↔ |f a - f b| ≤ dist a b := by
  refine ⟨?_, fun h => ⟨hc, a, b, hav, hvb, h⟩⟩
  rintro ⟨_, p, q, hp, hq, h⟩
  rwa [hav.unique_left hp, hvb.unique hq]

theorem SideBounds.erase_iff (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 4 ≤ T.card) (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    O.SideBounds (T.erase v) f ↔ |f a - f b| ≤ dist a b := by
  have h3 : 3 ≤ T.card := by omega
  refine ⟨fun h => h (hav.erase_middle hvb (hav.ne_of_next hvb hT h3)).isFaceEdge, ?_⟩
  intro hd p q he
  rcases (isFaceEdge_erase_iff hT h3 hav hvb).mp he with
    ⟨h, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf h
  · exact hd
  · rwa [abs_sub_comm, dist_comm]

theorem SideBounds.eligibleEar_iff_erase (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) (hv : v ∈ T) :
    O.EligibleEar T f v ↔ O.SideBounds (T.erase v) f := by
  obtain ⟨a, b, hav, hvb, _⟩ := exists_clockwiseNeighbors hT (by omega) hv
  rw [eligibleEar_iff hc hav hvb, hf.erase_iff hT hc hav hvb]

theorem EligibleEar.sideBounds_erase (h : O.EligibleEar T f v)
    (hT : (T : Set Pt) ⊆ O.circle) (hf : O.SideBounds T f) : O.SideBounds (T.erase v) f :=
  (hf.eligibleEar_iff_erase hT h.1 h.mem).mp h

def boundaryFinset (O : Disk) (S : Finset Pt) : Finset Pt := (O.boundarySites_finite S).toFinset

theorem coe_boundaryFinset (O : Disk) (S : Finset Pt) :
    (O.boundaryFinset S : Set Pt) = O.boundarySites S :=
  (O.boundarySites_finite S).coe_toFinset

theorem boundaryFinset_subset_circle (O : Disk) (S : Finset Pt) :
    (O.boundaryFinset S : Set Pt) ⊆ O.circle := by
  rw [coe_boundaryFinset]
  exact inter_subset_right

theorem isFaceEdge_boundaryFinset_iff {S : Finset Pt} :
    O.IsFaceEdge (O.boundaryFinset S) a b ↔ O.IsFaceEdge S a b := by
  have he : O.boundarySites (O.boundaryFinset S) = O.boundarySites S := by
    rw [boundarySites, coe_boundaryFinset]
    exact inter_eq_self_of_subset_left inter_subset_right
  simp only [isFaceEdge_iff_clockwiseNext, ClockwiseNext, he]

end DelaunayStretch.Disk

namespace DelaunayStretch.ParabolicLift

variable {S : Finset Pt} {O : Disk}

theorem three_le_card_boundaryFinset (hO : O ∈ facetDisks S) :
    3 ≤ (O.boundaryFinset S).card := by
  rw [← Set.ncard_coe_finset, Disk.coe_boundaryFinset]
  exact (mem_facetDisks.mp hO).2

def sideDistLabel (u : S) (p : Pt) : ℝ :=
  if hp : p ∈ S then sideDist u ⟨p, hp⟩ else 0

theorem sideDistLabel_val (u p : S) : sideDistLabel u p.val = sideDist u p := by
  rw [sideDistLabel, dite_eq_left p.property]

theorem sideBounds_sideDistLabel (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (u : S) (hO : O ∈ facetDisks S) : O.SideBounds (O.boundaryFinset S) (sideDistLabel u) := by
  intro p q he
  have h := Disk.isFaceEdge_boundaryFinset_iff.mp he
  rw [sideDistLabel, sideDistLabel, dite_eq_left (show p ∈ S from h.left_mem.1),
    dite_eq_left (show q ∈ S from h.right_mem.1)]
  exact abs_sideDist_sub_le_of_adj hspan u (sideGraph_adj_of_faceEdge hO h)

end DelaunayStretch.ParabolicLift
