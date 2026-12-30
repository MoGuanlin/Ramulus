module

public import DelaunayDirect.Basic
public import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

namespace DelaunayDirect.WordTransfer

variable {S : Finset Pt} {D : DelaunayTriangulation S} {C : ℝ}

def EdgeLabels (D : DelaunayTriangulation S) (f : S → ℝ) : Prop :=
  ∀ A B : S, D.graph.Adj A B → |f A - f B| ≤ dist A B

theorem edgeLabels_d_D (D : DelaunayTriangulation S) (u : S) :
    EdgeLabels D (d_D D u) := by
  intro A B h
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · simpa only [d_D_of_adj D B A h.symm, dist_comm B A] using d_D_triangle D u B A
  · simpa only [d_D_of_adj D A B h] using d_D_triangle D u A B

theorem EdgeLabels.on_triangle {f : S → ℝ} (hf : EdgeLabels D f)
    {T : Triangle} (hT : T ∈ D.triangles) {A B : S}
    (hA : A.val ∈ T.vertices) (hB : B.val ∈ T.vertices) :
    |f A - f B| ≤ dist A B := by
  by_cases h : A = B
  · simp [h]
  · exact hf A B ⟨h, T, hT, hA, hB⟩

structure Consecutive (u v : S) : Prop where
  ne : u ≠ v
  no_site : ∀ z ∈ S, ¬ Sbtw ℝ u.val z v.val

theorem consecutive_iff (u v : S) :
    Consecutive u v ↔ u ≠ v ∧ Disjoint (S : Set Pt) (openSegment ℝ u.val v.val) := by
  rw [openSegment_eq_image_lineMap, Set.disjoint_left]
  constructor
  · intro h
    refine ⟨h.ne, fun {z} hz hz' => h.no_site z hz ?_⟩
    exact sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hz', Subtype.val_injective.ne h.ne⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun z hz hb => h hz hb.mem_image_Ioo⟩

theorem Consecutive.notMem {u v : S} (h : Consecutive u v) {z : Pt}
    (hz : Sbtw ℝ u.val z v.val) : z ∉ S :=
  fun hS => h.no_site z hS hz

theorem Consecutive.eq_endpoint {u v : S} (h : Consecutive u v) {z : Pt}
    (hz : z ∈ S) (hb : Wbtw ℝ u.val z v.val) : z = u.val ∨ z = v.val := by
  by_contra he
  exact h.no_site z hz ⟨hb, not_or.mp he⟩

theorem exists_triangle_of_wbtw (D : DelaunayTriangulation S) {u v : S} {z : Pt}
    (hz : Wbtw ℝ u.val z v.val) : ∃ T ∈ D.triangles, z ∈ T.region :=
  D.cover z ((convex_convexHull ℝ (S : Set Pt)).mem_of_wbtw hz
    (subset_convexHull ℝ _ u.property) (subset_convexHull ℝ _ v.property))

theorem d_D_le_of_consecutive (D : DelaunayTriangulation S)
    (hpair : ∀ u v : S, Consecutive u v → d_D D u v ≤ C * dist u v)
    (p q : S) : d_D D p q ≤ C * dist p q := by
  classical
  let inside (a b : S) := S.filter fun z => Sbtw ℝ a.val z b.val
  generalize hn : (inside p q).card = n
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    subst n
    by_cases he : p = q
    · simp [he]
    by_cases hs : ∃ r : S, Sbtw ℝ p.val r.val q.val
    · obtain ⟨r, hr⟩ := hs
      have shorter (a b : S)
          (sub : ∀ {z : Pt}, Sbtw ℝ a.val z b.val → Sbtw ℝ p.val z q.val)
          (miss : ¬ Sbtw ℝ a.val r.val b.val) : d_D D a b ≤ C * dist a b := by
        apply ih (inside a b).card _ a b rfl
        apply Finset.card_lt_card
        constructor
        · intro z hz
          obtain ⟨hzS, hz'⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzS, sub hz'⟩
        · intro h
          exact miss (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨r.property, hr⟩))).2
      have left := shorter p r hr.trans_left (not_sbtw_self_right _ _ _)
      have right := shorter r q hr.trans_right (not_sbtw_self_left _ _ _)
      calc
        d_D D p q ≤ d_D D p r + d_D D r q := d_D_triangle D p r q
        _ ≤ C * dist p r + C * dist r q := add_le_add left right
        _ = C * dist p q := by
          rw [← mul_add]
          exact congrArg (C * ·) hr.wbtw.dist_add_dist
    · exact hpair p q ⟨he, fun z hz hb => hs ⟨⟨z, hz⟩, hb⟩⟩

theorem upperBound_of_consecutive_nonedges (hC : 1 < C)
    (h : ∀ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
      Consecutive u v → ¬ D.graph.Adj u v → d_D D u v ≤ C * dist u v) :
    DelaunayUpperBound C := by
  intro S D p q
  refine d_D_le_of_consecutive D ?_ p q
  intro u v huv
  by_cases hadj : D.graph.Adj u v
  · rw [d_D_of_adj D u v hadj]
    exact le_mul_of_one_le_left dist_nonneg hC.le
  · exact h S D u v huv hadj

theorem upperBound_of_consecutive_labels (hC : 1 < C)
    (h : ∀ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
      Consecutive u v → ¬ D.graph.Adj u v →
      ∀ f : S → ℝ, EdgeLabels D f → f v - f u ≤ C * dist u v) :
    DelaunayUpperBound C := by
  apply upperBound_of_consecutive_nonedges hC
  intro S D u v huv hadj
  simpa only [d_D_self, sub_zero] using h S D u v huv hadj _ (edgeLabels_d_D D u)

end DelaunayDirect.WordTransfer
