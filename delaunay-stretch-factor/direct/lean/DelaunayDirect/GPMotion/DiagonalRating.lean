module

public import DelaunayDirect.GPMotion.CyclicAngles
public import DelaunayDirect.GPMotion.CutBound
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Tactic.WLOG

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

section Ratings

variable {ι : Type*} [MetricSpace ι] {a b c d : ι} {f : ι → ℝ} {q : ℝ}

def pairRating (f : ι → ℝ) (i j : ι) : ℝ := |f i - f j| / dist i j

theorem pairRating_comm (f : ι → ℝ) (i j : ι) : pairRating f i j = pairRating f j i := by
  rw [pairRating, pairRating, abs_sub_comm, dist_comm]

def edgeRating (f : ι → ℝ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨pairRating f, pairRating_comm f⟩

@[simp] theorem edgeRating_mk (f : ι → ℝ) (i j : ι) :
    edgeRating f s(i, j) = pairRating f i j := rfl

theorem pairRating_mul_dist (f : ι → ℝ) (i j : ι) :
    pairRating f i j * dist i j = |f i - f j| := by
  rcases eq_or_ne i j with rfl | h
  · simp
  · exact div_mul_cancel₀ _ (dist_pos.mpr h).ne'

theorem pairRating_le_one_iff (hac : a ≠ c) :
    pairRating f a c ≤ 1 ↔ |f a - f c| ≤ dist a c :=
  div_le_one₀ (dist_pos.mpr hac)

theorem pairRating_lt_one_iff (hac : a ≠ c) :
    pairRating f a c < 1 ↔ |f a - f c| < dist a c :=
  div_lt_one₀ (dist_pos.mpr hac)

theorem label_sum_le_of_exchange (hac : f a ≤ f c) (hbd : f b ≤ f d)
    (had : pairRating f a d ≤ q) (hbc : pairRating f b c ≤ q) :
    |f a - f c| + |f b - f d| ≤ q * (dist a d + dist b c) := by
  have bound (i j : ι) (h : pairRating f i j ≤ q) : f j - f i ≤ q * dist i j := by
    have hh := mul_le_mul_of_nonneg_right h (dist_nonneg (x := i) (y := j))
    rw [pairRating_mul_dist] at hh
    exact (abs_sub_le_iff.mp hh).2
  calc
    _ = (f c - f a) + (f d - f b) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr hbd),
        neg_sub, neg_sub]
    _ = (f d - f a) + (f c - f b) := by
      rw [sub_add_sub_comm, sub_add_sub_comm, add_comm (f c)]
    _ ≤ _ := by rw [mul_add]; exact add_le_add (bound a d had) (bound b c hbc)

theorem pairRating_lt_of_exchange (hq : 0 < q) (hr : q ≤ pairRating f a c)
    (hac : f a ≤ f c) (hbd : f b ≤ f d) (had : pairRating f a d ≤ q)
    (hbc : pairRating f b c ≤ q) (hlen : dist a d + dist b c < dist a c + dist b d) :
    pairRating f b d < q := by
  refine lt_of_not_ge fun hge => (mul_lt_mul_of_pos_left hlen hq).not_ge ?_
  calc
    _ ≤ pairRating f a c * dist a c + pairRating f b d * dist b d := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hr dist_nonneg)
        (mul_le_mul_of_nonneg_right hge dist_nonneg)
    _ = |f a - f c| + |f b - f d| := by rw [pairRating_mul_dist, pairRating_mul_dist]
    _ ≤ _ := label_sum_le_of_exchange hac hbd had hbc

end Ratings

theorem opposite_sides_lt_diagonals {a b c d : Pt} (hac : a ≠ c)
    (hop : (line[ℝ, a, c]).SOppSide b d)
    (hx : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    dist a d + dist b c < dist a c + dist b d := by
  obtain ⟨x, h₁, h₂⟩ := hx
  have hax : a ≠ x := fun e => hac (left_mem_openSegment_iff.mp (e.symm ▸ h₁))
  have hcx : c ≠ x := fun e => hac (right_mem_openSegment_iff.mp (e.symm ▸ h₁))
  have h₁' := mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ h₁)
  have h₂' := mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ h₂)
  have had : dist a d < dist a x + dist x d := by
    refine dist_lt_dist_add_dist_iff.mpr fun h => hop.right_notMem ?_
    exact affineSpan_pair_le_of_right_mem h₁'.mem_affineSpan
      (h.right_mem_affineSpan_of_left_ne hax)
  have hbc : dist b c < dist b x + dist x c := by
    refine dist_lt_dist_add_dist_iff.mpr fun h => hop.left_notMem ?_
    exact affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ a c) h₁'.mem_affineSpan
      (h.left_mem_affineSpan_of_right_ne hcx)
  rw [← dist_add_dist_eq_iff.mpr h₁', ← dist_add_dist_eq_iff.mpr h₂']
  exact (add_lt_add had hbc).trans_eq (by ac_rfl)

def ForcedFeasible {ι : Type*} (p : ι → Pt) (f : ι → ℝ) : Prop :=
  ∀ i j, (forcedGraph p).Adj i j → |f i - f j| ≤ dist (p i) (p j)

theorem forcedFeasible_forcedDist {ι : Type*} [Finite ι] {p : ι → Pt}
    (hp : Function.Injective p) (s : ι) : ForcedFeasible p (forcedDist p s) :=
  fun _ _ => abs_forcedDist_sub_le_of_adj hp s

variable {S : Finset Pt} {D : DelaunayTriangulation S} {f : S → ℝ} {a c : S}
    {T U : Triangle} {b d : Pt}

def StrictOptional (D : DelaunayTriangulation S) (f : S → ℝ) : Prop :=
  ∀ i j, (optionalGraph D).Adj i j → |f i - f j| < dist i j

theorem strictOptional_iff :
    StrictOptional D f ↔ ∀ i j, (optionalGraph D).Adj i j → pairRating f i j < 1 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    (pairRating_lt_one_iff h.ne).symm

structure MaxRatedDiagonal (D : DelaunayTriangulation S) (f : S → ℝ) (a c : S) : Prop where
  adj : (optionalGraph D).Adj a c
  one_le : 1 ≤ pairRating f a c
  maximal : ∀ i j, (optionalGraph D).Adj i j → pairRating f i j ≤ pairRating f a c

theorem exists_maxRatedDiagonal (h : ¬StrictOptional D f) :
    ∃ a c, MaxRatedDiagonal D f a c := by
  rw [strictOptional_iff] at h
  simp only [not_forall, not_lt] at h
  obtain ⟨i, j, hij, hq⟩ := h
  let B := (optionalGraph D).edgeSet
  obtain ⟨e, he, hmax⟩ := B.exists_max_image (edgeRating f) B.toFinite ⟨s(i, j), hij⟩
  induction e using Sym2.inductionOn with
  | mk a c =>
    exact ⟨a, c, he, hq.trans (hmax s(i, j) hij), fun u v huv => hmax s(u, v) huv⟩

theorem IncidentTriangle.adj_left_thirdSite (h : IncidentTriangle D a c T b) :
    D.graph.Adj a h.thirdSite :=
  ⟨fun he => ne₁₂_of_not_collinear h.noncollinear (congrArg Subtype.val he.symm),
    T, h.mem, h.left, h.third⟩

theorem IncidentTriangle.adj_thirdSite_right (h : IncidentTriangle D a c T b) :
    D.graph.Adj h.thirdSite c :=
  h.symm.adj_left_thirdSite.symm

theorem IncidentTriangle.thirdSite_ne_of_ne (h : IncidentTriangle D a c T b)
    (k : IncidentTriangle D a c U d) (hne : T ≠ U) : h.thirdSite ≠ k.thirdSite := by
  obtain ⟨_, _, hw⟩ := (h.sOppSide_of_ne k hne).exists_sbtw
  exact fun he => hw.left_ne_right (congrArg Subtype.val he)

namespace MaxRatedDiagonal

variable (hm : MaxRatedDiagonal D f a c)
include hm

theorem symm : MaxRatedDiagonal D f c a := by
  refine ⟨hm.adj.symm, ?_, ?_⟩ <;> rw [pairRating_comm f c a]
  · exact hm.one_le
  · exact hm.maximal

theorem rating_le_of_adj (hf : ForcedFeasible Subtype.val f) {i j : S}
    (hij : D.graph.Adj i j) : pairRating f i j ≤ pairRating f a c := by
  by_cases hg : (forcedGraph (Subtype.val : S → Pt)).Adj i j
  · exact ((pairRating_le_one_iff hij.ne).mpr (hf i j hg)).trans hm.one_le
  · exact hm.maximal i j (optionalGraph_adj_iff.mpr ⟨hij, hg⟩)

theorem side_ratings (hf : ForcedFeasible Subtype.val f)
    (h : IncidentTriangle D a c T b) (k : IncidentTriangle D a c U d) :
    pairRating f a h.thirdSite ≤ pairRating f a c ∧
    pairRating f h.thirdSite c ≤ pairRating f a c ∧
    pairRating f a k.thirdSite ≤ pairRating f a c ∧
    pairRating f k.thirdSite c ≤ pairRating f a c :=
  ⟨hm.rating_le_of_adj hf h.adj_left_thirdSite, hm.rating_le_of_adj hf h.adj_thirdSite_right,
    hm.rating_le_of_adj hf k.adj_left_thirdSite, hm.rating_le_of_adj hf k.adj_thirdSite_right⟩

theorem opposite_rating_lt (hf : ForcedFeasible Subtype.val f)
    (h : IncidentTriangle D a c T b) (k : IncidentTriangle D a c U d) (hne : T ≠ U)
    (hx : (openSegment ℝ a.val c.val ∩ openSegment ℝ b d).Nonempty) :
    pairRating f h.thirdSite k.thirdSite < pairRating f a c := by
  wlog hac : f a ≤ f c generalizing a c
  · rw [pairRating_comm f a c]
    rw [openSegment_symm ℝ a.val c.val] at hx
    exact this hm.symm h.symm k.symm hx (le_of_not_ge hac)
  have hq := zero_lt_one.trans_le hm.one_le
  have hn := Subtype.val_injective.ne hm.adj.ne
  have hop := h.sOppSide_of_ne k hne
  obtain ⟨hab, hbc, had, hdc⟩ := hm.side_ratings hf h k
  rcases le_total (f h.thirdSite) (f k.thirdSite) with hbd | hdb
  · exact pairRating_lt_of_exchange hq le_rfl hac hbd had hbc
      (opposite_sides_lt_diagonals hn hop hx)
  · rw [pairRating_comm f h.thirdSite k.thirdSite]
    rw [openSegment_symm ℝ b d] at hx
    exact pairRating_lt_of_exchange hq le_rfl hac hdb hab hdc
      (opposite_sides_lt_diagonals hn hop.symm hx)

theorem opposite_strict_of_rating_eq_one (hf : ForcedFeasible Subtype.val f)
    (h : IncidentTriangle D a c T b) (k : IncidentTriangle D a c U d) (hne : T ≠ U)
    (hx : (openSegment ℝ a.val c.val ∩ openSegment ℝ b d).Nonempty)
    (hq : pairRating f a c = 1) :
    |f h.thirdSite - f k.thirdSite| < dist h.thirdSite k.thirdSite :=
  (pairRating_lt_one_iff (h.thirdSite_ne_of_ne k hne)).mp
    ((hm.opposite_rating_lt hf h k hne hx).trans_eq hq)

end MaxRatedDiagonal

theorem exists_lower_rated_crossing (hf : ForcedFeasible Subtype.val f)
    (h : ¬StrictOptional D f) :
    ∃ a c, MaxRatedDiagonal D f a c ∧ ∃ (T U : Triangle) (b d : S),
      IncidentTriangle D a c T b.val ∧ IncidentTriangle D a c U d.val ∧ T ≠ U ∧
      T.circumdisk = U.circumdisk ∧ b ≠ d ∧
      (openSegment ℝ a.val c.val ∩ openSegment ℝ b.val d.val).Nonempty ∧
      pairRating f b d < pairRating f a c := by
  obtain ⟨a, c, hm⟩ := exists_maxRatedDiagonal h
  obtain ⟨T, U, b, d, ht, hu, hne, hx, he, _⟩ := exists_cyclic_pair_of_optionalGraph_adj D hm.adj
  exact ⟨a, c, hm, T, U, ht.thirdSite, hu.thirdSite, ht, hu, hne, he,
    ht.thirdSite_ne_of_ne hu hne, hx, hm.opposite_rating_lt hf ht hu hne hx⟩

end DelaunayDirect.GPMotion
