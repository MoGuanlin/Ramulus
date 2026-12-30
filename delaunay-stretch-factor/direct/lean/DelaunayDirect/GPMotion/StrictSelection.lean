module

public import DelaunayDirect.GPMotion.FlipEdges
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort
import Mathlib.Order.WellFoundedSet

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

theorem sort_cons_lt_of_max {s : Multiset ℝ} {p q : ℝ} (hp : p < q)
    (hmax : ∀ x ∈ s, x ≤ q) :
    (p ::ₘ s).sort (· ≥ ·) < (q ::ₘ s).sort (· ≥ ·) := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    rw [Multiset.sort_cons q s (· ≥ ·) hmax]
    by_cases hq : q ∈ s
    · have ht : ∀ x ∈ s.erase q, x ≤ q :=
        fun x hx => hmax x (Multiset.mem_of_mem_erase hx)
      have hb : ∀ x ∈ p ::ₘ s.erase q, x ≤ q := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hp.le
        · exact ht x hx
      rw [← Multiset.cons_erase hq, Multiset.cons_swap p q,
        Multiset.sort_cons q _ (· ≥ ·) hb]
      exact List.Lex.cons (ih _ (Multiset.erase_lt.mpr hq) ht)
    · cases he : (p ::ₘ s).sort (· ≥ ·) with
      | nil => exact List.Lex.nil
      | cons x xs =>
        have hx : x ∈ p ::ₘ s := (Multiset.mem_sort (· ≥ ·)).mp (by rw [he]; simp)
        apply List.Lex.rel
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact lt_of_le_of_ne (hmax x hx) (fun e => hq (e ▸ hx))

variable {S : Finset Pt} {D E : DelaunayTriangulation S} {f : S → ℝ}

def optionalRatings (f : S → ℝ) (D : DelaunayTriangulation S) : List ℝ :=
  ((optionalGraph D).edgeFinset.val.map (edgeRating f)).sort (· ≥ ·)

theorem optionalRatings_pairwise (f : S → ℝ) (D : DelaunayTriangulation S) :
    (optionalRatings f D).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem optionalRatings_length (f : S → ℝ) (D : DelaunayTriangulation S) :
    (optionalRatings f D).length = (optionalGraph D).edgeFinset.card := by
  rw [optionalRatings, Multiset.length_sort, Multiset.card_map, Finset.card_def]

theorem strictOptional_iff_optionalRatings :
    StrictOptional D f ↔ ∀ x ∈ optionalRatings f D, x < 1 := by
  rw [strictOptional_iff]
  simp only [optionalRatings, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val,
    SimpleGraph.mem_edgeFinset]
  constructor
  · rintro h _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | mk i j => exact h i j he
  · exact fun h i j hij => h _ ⟨s(i, j), hij, rfl⟩

theorem RatingExchange.optionalRatings_lt (h : RatingExchange f D E) :
    optionalRatings f E < optionalRatings f D := by
  obtain ⟨e, e', he, he', hex, _, hm, hlt⟩ := h
  have hn : e' ∉ (optionalGraph D).edgeFinset.erase e :=
    fun h => he' (Finset.mem_of_mem_erase h)
  have hold : (optionalGraph D).edgeFinset.val =
      e ::ₘ ((optionalGraph D).edgeFinset.erase e).val := by
    rw [Finset.erase_val, Multiset.cons_erase he]
  unfold optionalRatings
  rw [hex, Finset.insert_val_of_notMem hn, hold, Multiset.map_cons, Multiset.map_cons]
  apply sort_cons_lt_of_max hlt
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  exact hm i (Finset.mem_of_mem_erase hi)

theorem finite_range_optionalRatings (f : S → ℝ) :
    (Set.range (optionalRatings f)).Finite := by
  let rate (B : Finset (Sym2 S)) := (B.val.map (edgeRating f)).sort (· ≥ ·)
  apply (Set.finite_range rate).subset
  rintro _ ⟨D, rfl⟩
  exact ⟨(optionalGraph D).edgeFinset, rfl⟩

theorem wellFounded_optionalRatings (f : S → ℝ) :
    WellFounded (fun E D => optionalRatings f E < optionalRatings f D) :=
  Set.wellFoundedOn_range.mp (finite_range_optionalRatings f).wellFoundedOn

theorem not_strictOptional_iff_exists_exchange (hf : ForcedFeasible Subtype.val f) :
    ¬StrictOptional D f ↔
      ∃ E, RatingExchange f D E ∧ optionalRatings f E < optionalRatings f D := by
  constructor
  · intro h
    obtain ⟨E, hex⟩ := exists_lower_rated_flip hf h
    exact ⟨E, hex, hex.optionalRatings_lt⟩
  · rintro ⟨E, ⟨e, _, he, _, _, hone, _⟩, _⟩ hs
    apply hone.not_gt
    apply strictOptional_iff_optionalRatings.mp hs
    exact (Multiset.mem_sort _).mpr (Multiset.mem_map.mpr ⟨e, he, rfl⟩)

def SelectionFlip (f : S → ℝ) (D E : DelaunayTriangulation S) : Prop :=
  ∃ (a b c d : S) (T U : Triangle) (q : FlipQuadrilateral D a b c d T U),
    MaxRatedDiagonal D f a c ∧ E = q.flip

theorem SelectionFlip.ratingExchange (h : SelectionFlip f D E)
    (hf : ForcedFeasible Subtype.val f) : RatingExchange f D E := by
  obtain ⟨a, b, c, d, T, U, q, hm, rfl⟩ := h
  exact q.ratingExchange hm (hm.opposite_rating_lt hf q.first q.second q.ne q.crossing)

theorem wellFounded_selectionFlip (hf : ForcedFeasible Subtype.val f) :
    WellFounded (fun E D => SelectionFlip f D E) :=
  (wellFounded_optionalRatings f).mono fun _ _ h => (h.ratingExchange hf).optionalRatings_lt

theorem exists_strictOptional_from (D : DelaunayTriangulation S)
    (hf : ForcedFeasible Subtype.val f) :
    ∃ E, Relation.ReflTransGen (SelectionFlip f) D E ∧ StrictOptional E f := by
  induction D using (wellFounded_selectionFlip hf).induction with
  | h D ih =>
    by_cases hs : StrictOptional D f
    · exact ⟨D, .refl, hs⟩
    obtain ⟨a, c, hm⟩ := exists_maxRatedDiagonal hs
    obtain ⟨b, d, T, U, q⟩ := exists_flipQuadrilateral_of_optionalGraph_adj D hm.adj
    have step : SelectionFlip f D q.flip := ⟨a, b, c, d, T, U, q, hm, rfl⟩
    obtain ⟨E, hseq, hE⟩ := ih q.flip step
    exact ⟨E, hseq.head step, hE⟩

theorem exists_strictOptional (hnc : ¬Collinear ℝ (S : Set Pt))
    (hf : ForcedFeasible Subtype.val f) :
    ∃ D : DelaunayTriangulation S, StrictOptional D f := by
  obtain ⟨D⟩ := nonempty_delaunayTriangulation hnc
  obtain ⟨E, _, hs⟩ := exists_strictOptional_from D hf
  exact ⟨E, hs⟩

end DelaunayDirect.GPMotion
