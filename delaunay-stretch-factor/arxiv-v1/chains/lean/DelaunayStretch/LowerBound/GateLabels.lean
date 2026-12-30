module

public import DelaunayStretch.LowerBound.RailLabels
public import DelaunayStretch.LowerBound.CellSeparation
public import Mathlib.Basic.Sign.Defs
import Mathlib.Basic.Sign.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyFinite

@[expose] public noncomputable section

namespace DelaunayStretch
open Set AffineMap Ladder Side

theorem DiskChain.isCompact_gate {m : ℕ} (Q : DiskChain m) (a : Fin (m + 2)) :
    IsCompact (Q.G a) := by
  rw [DiskChain.G, segment_eq_image_lineMap]
  exact isCompact_Icc.image (continuous_of_finiteDimensional _)

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {a b : Fin (wingCount R n + wingCount R n + 2)} {p q : Pt} {t : ℝ}

theorem railLabel_gate_dist (hn : 0 < n) (a : Fin (wingCount R n + wingCount R n + 2)) :
    let Q := twoWingChain C n
    dist (railLabel C n (Q.pos (tag a upper))) (railLabel C n (Q.pos (tag a lower))) =
      dist (Q.pos (tag a upper)) (Q.pos (tag a lower)) := by
  dsimp only
  cases a using Fin.cases with
  | zero => simp only [tag_zero, dist_self]
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp only [Fin.succ_last, tag_last, dist_self]
    | cast k =>
      rw [tag_gate, tag_gate, Real.dist_eq]
      exact railLabel_rung C hn k

def gateLabel (n : ℕ) (a : Fin (wingCount R n + wingCount R n + 2)) (p : Pt) : ℝ :=
  let Q := twoWingChain C n
  let u := Q.pos (tag a upper)
  let v := Q.pos (tag a lower)
  (SignType.sign (railLabel C n v - railLabel C n u) : ℝ) * dist u p + railLabel C n u

theorem gateLabel_lineMap (hn : 0 < n) (a : Fin (wingCount R n + wingCount R n + 2))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let Q := twoWingChain C n
    let u := Q.pos (tag a upper)
    let v := Q.pos (tag a lower)
    gateLabel C n a (lineMap u v t) = lineMap (railLabel C n u) (railLabel C n v) t := by
  dsimp only [gateLabel]
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1, ← railLabel_gate_dist C hn a,
    Real.dist_eq, abs_sub_comm, mul_left_comm, sign_mul_abs, lineMap_apply_ring']

theorem gateLabel_endpoint (hn : 0 < n) (a : Fin (wingCount R n + wingCount R n + 2)) (s : Side) :
    gateLabel C n a ((twoWingChain C n).pos (tag a s)) =
      railLabel C n ((twoWingChain C n).pos (tag a s)) := by
  cases s
  · simpa only [lineMap_apply_zero] using gateLabel_lineMap C hn a (left_mem_Icc.mpr zero_le_one)
  · simpa only [lineMap_apply_one] using gateLabel_lineMap C hn a (right_mem_Icc.mpr zero_le_one)

theorem gateLabel_eq_railLabel (hn : 0 < n) (ha : p ∈ (twoWingChain C n).G a)
    (hp : p ∈ railCurve C n) : gateLabel C n a p = railLabel C n p := by
  obtain ⟨s, rfl⟩ := (mem_gate_inter_railCurve_iff C hn).mp ⟨ha, hp⟩
  exact gateLabel_endpoint C hn a s

theorem gateLabel_agree (hn : 0 < n) (ha : p ∈ (twoWingChain C n).G a)
    (hb : p ∈ (twoWingChain C n).G b) : gateLabel C n a p = gateLabel C n b p := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  have hp := gate_inter_gate_subset_railCurve C hn hne ⟨ha, hb⟩
  rw [gateLabel_eq_railLabel C hn ha hp, gateLabel_eq_railLabel C hn hb hp]

def railsAndGates (n : ℕ) : Set Pt :=
  railCurve C n ∪ ⋃ a, (twoWingChain C n).G a

theorem isCompact_railsAndGates (n : ℕ) : IsCompact (railsAndGates C n) :=
  (isCompact_railCurve C n).union (isCompact_iUnion (twoWingChain C n).isCompact_gate)

theorem railsAndGates_eq_iUnion_frontier (n : ℕ) :
    railsAndGates C n = ⋃ i, frontier ((twoWingChain C n).powerCell i) := by
  rw [iUnion_frontier_powerCell, railsAndGates]
  refine Subset.antisymm (union_subset subset_union_left (iUnion_subset fun a p hp => ?_))
    (union_subset_union_right _ (iUnion_subset fun k => ?_))
  · rcases (twoWingChain C n).mem_G_iff_endpoint_or_openGate.mp hp with ⟨s, rfl⟩ | ⟨k, _, hk⟩
    · exact Or.inl (pos_tag_mem_railCurve C a s)
    · exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
  · exact ((twoWingChain C n).openGate_subset_gate k).trans (subset_iUnion _ _)

theorem railsAndGates_eq_sdiff (hn : 0 < n) :
    let Q := twoWingChain C n
    railsAndGates C n = Q.diskUnion \ (⋃ i, interior (Q.powerCell i)) := by
  dsimp only
  rw [railsAndGates_eq_iUnion_frontier, iUnion_frontier_powerCell,
    diskUnion_sdiff_iUnion_interior_powerCell C hn]

def ladderLabel (n : ℕ) (p : Pt) : ℝ := by
  classical
  exact if h : ∃ a, p ∈ (twoWingChain C n).G a then gateLabel C n h.choose p else railLabel C n p

theorem ladderLabel_eq_gateLabel (hn : 0 < n) (ha : p ∈ (twoWingChain C n).G a) :
    ladderLabel C n p = gateLabel C n a p := by
  have h : ∃ b, p ∈ (twoWingChain C n).G b := ⟨a, ha⟩
  rw [ladderLabel, dite_eq_left h]
  exact gateLabel_agree C hn h.choose_spec ha

theorem ladderLabel_eq_railLabel (hn : 0 < n) (hp : p ∈ railCurve C n) :
    ladderLabel C n p = railLabel C n p := by
  rw [ladderLabel]
  split
  · next h => exact gateLabel_eq_railLabel C hn h.choose_spec hp
  · rfl

theorem ladderLabel_gate_lineMap (hn : 0 < n) (a : Fin (wingCount R n + wingCount R n + 2))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let Q := twoWingChain C n
    ladderLabel C n (lineMap (Q.pos (tag a upper)) (Q.pos (tag a lower)) t) =
      lineMap (label C n (tag a upper)) (label C n (tag a lower)) t := by
  intro Q
  have hp : lineMap (Q.pos (tag a upper)) (Q.pos (tag a lower)) t ∈ Q.G a :=
    lineMap_mem_segment ℝ _ _ ht
  rw [ladderLabel_eq_gateLabel C hn hp, gateLabel_lineMap C hn a ht,
    railLabel_tag C hn, railLabel_tag C hn]

theorem abs_ladderLabel_sub_eq_dist (hn : 0 < n) (hp : p ∈ (twoWingChain C n).G a)
    (hq : q ∈ (twoWingChain C n).G a) : |ladderLabel C n p - ladderLabel C n q| = dist p q := by
  rw [DiskChain.G, segment_eq_image_lineMap] at hp hq
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  rw [ladderLabel_gate_lineMap C hn a hr, ladderLabel_gate_lineMap C hn a hs,
    ← Real.dist_eq, dist_lineMap_lineMap, dist_lineMap_lineMap,
    ← railLabel_tag C hn, ← railLabel_tag C hn, railLabel_gate_dist C hn]

end LowerBound.TwoWingChain
end DelaunayStretch
