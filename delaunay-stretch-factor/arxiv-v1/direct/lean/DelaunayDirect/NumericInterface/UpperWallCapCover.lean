module

public import DelaunayDirect.NumericInterface.UpperWallCapMeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace WallCap

inductive Estimate where
  | excluded
  | contact
  | direct (B : ℝ)
  | meanValue (x₀ y₀ B Mx My δx δy : ℝ)
  | center (B Mx My : ℝ)

inductive Tree where
  | leaf (estimate : Estimate)
  | splitX (left right : Tree)
  | splitY (lower upper : Tree)

abbrev Leaf := ℝ × ℝ × ℝ × ℝ × Estimate

def rect : Leaf → Set (ℝ × ℝ)
  | (a, b, c, d, _) => Icc a b ×ˢ Icc c d

def Tree.leaves : Tree → ℝ → ℝ → ℝ → ℝ → List Leaf
  | .leaf e, a, b, c, d => [(a, b, c, d, e)]
  | .splitX l r, a, b, c, d =>
    l.leaves a ((a + b) / 2) c d ++ r.leaves ((a + b) / 2) b c d
  | .splitY l r, a, b, c, d =>
    l.leaves a b c ((c + d) / 2) ++ r.leaves a b ((c + d) / 2) d

variable {a b c d : ℝ}

private theorem mid_mem (hab : a ≤ b) : (a + b) / 2 ∈ Icc a b := by
  constructor <;> linarith only [hab]

theorem rect_splitX (hab : a ≤ b) :
    Icc a ((a + b) / 2) ×ˢ Icc c d ∪ Icc ((a + b) / 2) b ×ˢ Icc c d =
      Icc a b ×ˢ Icc c d := by
  rw [← union_prod, Icc_union_Icc_eq_Icc (mid_mem hab).1 (mid_mem hab).2]

theorem rect_splitY (hcd : c ≤ d) :
    Icc a b ×ˢ Icc c ((c + d) / 2) ∪ Icc a b ×ˢ Icc ((c + d) / 2) d =
      Icc a b ×ˢ Icc c d := by
  rw [← prod_union, Icc_union_Icc_eq_Icc (mid_mem hcd).1 (mid_mem hcd).2]

theorem Tree.iUnion_leaves (t : Tree) (hab : a ≤ b) (hcd : c ≤ d) :
    (⋃ u ∈ t.leaves a b c d, rect u) = Icc a b ×ˢ Icc c d := by
  induction t generalizing a b c d with
  | leaf e => simp [leaves, rect]
  | splitX l r ihl ihr =>
    simp only [leaves, List.mem_append, iUnion_or, iUnion_union_distrib]
    rw [ihl (mid_mem hab).1 hcd, ihr (mid_mem hab).2 hcd, rect_splitX hab]
  | splitY l r ihl ihr =>
    simp only [leaves, List.mem_append, iUnion_or, iUnion_union_distrib]
    rw [ihl hab (mid_mem hcd).1, ihr hab (mid_mem hcd).2, rect_splitY hcd]

end WallCap

open WallCap WallSpan Real

namespace ODERootData

variable (R : ODERootData) {a b c d x y θ ξ L : ℝ}

theorem wallCapBox_leaves (t : Tree) (hab : a ≤ b) (hcd : c ≤ d) :
    (⋃ u ∈ t.leaves a b c d, rect u ∩ R.wallCapDomain) = R.wallCapBox a b c d := by
  rw [wallCapBox, ← t.iUnion_leaves hab hcd, iUnion_inter]
  simp_rw [iUnion_inter]

theorem wallCapDomain_leaves (t : Tree) :
    (⋃ u ∈ t.leaves 0 1 0 1, rect u ∩ R.wallCapDomain) = R.wallCapDomain :=
  (R.wallCapBox_leaves t zero_le_one zero_le_one).trans R.wallCapBox_unit

theorem wallCapBox_eq_empty_of_excluded
    (he : 0.642 < -(R.wallCapPhase b + R.wallCapPhase d) / 2) :
    R.wallCapBox a b c d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ h
  have hm := R.strictMono_wallCapPhase.monotone
  linarith only [he, hm h.1.1.2, hm h.1.2.2, h.2.2.2.2]

def wallCapGradientBound (a b c d Mx My : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ R.wallCapBox a b c d → |R.wallCapX x y| ≤ Mx ∧ |R.wallCapY x y| ≤ My

def wallCapLeafTest : Leaf → Prop
  | (_, b, _, d, .excluded) => 0.642 < -(R.wallCapPhase b + R.wallCapPhase d) / 2
  | (a, b, c, d, .contact) => xLo ≤ a ∧ b ≤ 1 ∧ yLo ≤ c ∧ d ≤ yHi
  | (a, b, c, d, .direct B) =>
    (∀ x y, (x, y) ∈ R.wallCapBox a b c d → R.wallCapNormalized x y ≤ B) ∧ B < 0
  | (a, b, c, d, .meanValue x₀ y₀ B Mx My δx δy) =>
    R.wallCapGradientBound a b c d Mx My ∧ (x₀, y₀) ∈ R.wallCapBox a b c d ∧
    R.wallCapNormalized x₀ y₀ ≤ B ∧ (x₀ - a ≤ δx ∧ b - x₀ ≤ δx) ∧
    (y₀ - c ≤ δy ∧ d - y₀ ≤ δy) ∧ B + Mx * δx + My * δy < 0
  | (a, b, c, d, .center B Mx My) =>
    R.wallCapGradientBound a b c d Mx My ∧ ((a + b) / 2, (c + d) / 2) ∈ R.wallCapDomain ∧
    R.wallCapNormalized ((a + b) / 2) ((c + d) / 2) ≤ B ∧
    B + Mx * ((b - a) / 2) + My * ((d - c) / 2) < 0

theorem wallCapLeafTest_sound {u : Leaf} (ht : R.wallCapLeafTest u)
    (hz : (x, y) ∈ rect u ∩ R.wallCapDomain) :
    (x, y) ∈ contactRect ∨ R.wallCapNormalized x y < 0 := by
  obtain ⟨a, b, c, d, e⟩ := u
  change (x, y) ∈ R.wallCapBox a b c d at hz
  cases e <;> rw [wallCapLeafTest] at ht
  · rw [R.wallCapBox_eq_empty_of_excluded ht] at hz
    exact (notMem_empty _ hz).elim
  · obtain ⟨ha, hb, hc, hd⟩ := ht
    exact .inl (prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc hc hd) hz.1)
  · exact .inr ((ht.1 x y hz).trans_lt ht.2)
  · obtain ⟨hg, h₀, hv, hx, hy, hn⟩ := ht
    exact .inr (R.wallCapNormalized_neg_of_box hg h₀ hv hx hy hn hz)
  · obtain ⟨hg, hc, hv, hn⟩ := ht
    exact .inr (R.wallCapNormalized_neg_of_center hg hc hv hn hz)

def wallCapCoverOn (t : Tree) (a b c d : ℝ) : Prop :=
  ∀ u ∈ t.leaves a b c d, R.wallCapLeafTest u

theorem wallCapCoverOn_leaf (e : Estimate) :
    R.wallCapCoverOn (.leaf e) a b c d ↔ R.wallCapLeafTest (a, b, c, d, e) := by
  rw [wallCapCoverOn, Tree.leaves, List.forall_mem_singleton]

theorem wallCapCoverOn_splitX (l r : Tree) :
    R.wallCapCoverOn (.splitX l r) a b c d ↔
      R.wallCapCoverOn l a ((a + b) / 2) c d ∧ R.wallCapCoverOn r ((a + b) / 2) b c d := by
  unfold wallCapCoverOn
  rw [Tree.leaves, List.forall_mem_append]

theorem wallCapCoverOn_splitY (l r : Tree) :
    R.wallCapCoverOn (.splitY l r) a b c d ↔
      R.wallCapCoverOn l a b c ((c + d) / 2) ∧ R.wallCapCoverOn r a b ((c + d) / 2) d := by
  unfold wallCapCoverOn
  rw [Tree.leaves, List.forall_mem_append]

def wallCapCover (t : Tree) : Prop := R.wallCapCoverOn t 0 1 0 1

variable {t : Tree} (hc : R.wallCapCover t)
include hc

theorem wallCapNormalized_neg_off_contact (hz : (x, y) ∈ R.wallCapDomain)
    (hne : (x, y) ∉ contactRect) : R.wallCapNormalized x y < 0 := by
  rw [← R.wallCapDomain_leaves t] at hz
  obtain ⟨u, hu, h⟩ := mem_iUnion₂.mp hz
  exact (R.wallCapLeafTest_sound (hc u hu) h).resolve_left hne

variable (h₁₁ : ∀ k x y, (x, y) ∈ contactCell k → R.wallCapXX x y < 0)
  (hdet : ∀ k x y, (x, y) ∈ contactCell k → 0 < R.wallCapNormalizedDet x y)
include h₁₁ hdet

theorem wallCapNormalized_nonpos_of_cover (hz : (x, y) ∈ R.wallCapDomain) :
    R.wallCapNormalized x y ≤ 0 := by
  by_cases h : (x, y) ∈ contactRect
  · exact R.wallCapNormalized_nonpos_on_contact h₁₁ hdet h
  · exact (R.wallCapNormalized_neg_off_contact hc hz h).le

theorem wallCap_nonpos_of_cover (hθ : θ ∈ Icc (-R.D) R.p) (hξ : ξ ∈ Icc (-R.D) R.p)
    (hL : -θ - ξ ∈ Ioc 0 1.1) : R.wallCap θ ξ ≤ 0 := by
  simpa only [wallCapNormalized, R.wallCapPhase_normalize] using
    R.wallCapNormalized_nonpos_of_cover hc h₁₁ hdet (R.normalize_mem_wallCapDomain hθ hξ hL)

end ODERootData

namespace UpperWallEndpointCert

variable {R : ODERootData} (E : UpperWallEndpointCert R) (W : UpperWallSpanCert)
  (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
  {t : Tree} (hc : R.wallCapCover t)
  (h₁₁ : ∀ k x y, (x, y) ∈ contactCell k → R.wallCapXX x y < 0)
  (hdet : ∀ k x y, (x, y) ∈ contactCell k → 0 < R.wallCapNormalizedDet x y)
  {L b e z : ℝ}
include E W C S H T hc h₁₁ hdet

theorem wall_comparison_of_cover (he : 0 < e) (heb : e < b) (hb : b ≤ 1.1)
    (hcoord : b - sin b = e + sin e) (hz : z ∈ Icc (-R.D) (R.D - (b - e))) :
    sin e / sin b * R.combinedG (-z - (b - e)) ≤ R.combinedJ z := by
  refine E.wall_comparison_of_cap W C S H T he heb hb hcoord ?_ hz
  intro θ hθ ξ hξ hL
  exact R.wallCap_nonpos_of_cover hc h₁₁ hdet hθ hξ ⟨R.L_star_mem.1.trans hL.1, hL.2⟩

end UpperWallEndpointCert

end DelaunayDirect
