module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelCrossingCuts

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {u v : P.faces}
  {p : P.dual.Walk u v} {d : P.dual.Dart}

section FirstHits

variable {γ : I → P.vertices → ℝ}

noncomputable def crossingDarts (p : P.dual.Walk u v) (γ : I → P.vertices → ℝ) :
    List P.dual.Dart :=
  p.darts.filter fun d => decide (firstHit γ d ∈ Set.Ioo 0 1)

theorem mem_crossingDarts :
    d ∈ crossingDarts p γ ↔ d ∈ p.darts ∧ firstHit γ d ∈ Set.Ioo 0 1 := by
  rw [crossingDarts, List.mem_filter, decide_eq_true_eq]

@[simp] theorem crossingDarts_nil (u : P.faces) (γ : I → P.vertices → ℝ) :
    crossingDarts (.nil : P.dual.Walk u u) γ = [] := rfl

private theorem split_hits {α : Type*} (τ : α → I) {l : List α}
    (h : l.Pairwise fun a b => τ a ≤ τ b) :
    l = (l.filter fun a => decide (τ a = 0)) ++
      (l.filter fun a => decide (τ a ∈ Set.Ioo 0 1)) ++
      (l.filter fun a => decide (τ a = 1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    specialize ih hl
    simp only [List.filter_cons, decide_eq_true_eq]
    rcases (unitInterval.nonneg' (t := τ a)).eq_or_lt with h₀ | h₀
    · simpa [h₀.symm] using congrArg (a :: ·) ih
    have hz : (l.filter fun b => decide (τ b = 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb he => (h₀.trans_le (ha b hb)).ne' (of_decide_eq_true he)
    rw [ite_eq_right h₀.ne', hz, List.nil_append]
    rw [hz, List.nil_append] at ih
    rcases (unitInterval.le_one' (t := τ a)).eq_or_lt with h₁ | h₁
    · have hi : (l.filter fun b => decide (τ b ∈ Set.Ioo 0 1)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun b hb he => ?_
        exact (of_decide_eq_true he).2.not_ge (h₁ ▸ ha b hb)
      rw [hi, List.nil_append] at ih
      rw [ite_eq_right (fun h : τ a ∈ Set.Ioo 0 1 => h.2.ne h₁), hi, List.nil_append,
        ite_eq_left h₁, ← ih]
    · rw [ite_eq_left (show τ a ∈ Set.Ioo 0 1 from ⟨h₀, h₁⟩), ite_eq_right h₁.ne,
        List.cons_append, ← ih]

theorem darts_eq_append_crossingDarts (hp : p.IsPath) (γ : I → P.vertices → ℝ) :
    p.darts = (p.darts.filter fun d => decide (firstHit γ d = 0)) ++ crossingDarts p γ ++
      (p.darts.filter fun d => decide (firstHit γ d = 1)) :=
  split_hits (firstHit γ) (pairwise_firstHit_le hp γ)

theorem exists_crossing_subpath (hp : p.IsPath) (γ : I → P.vertices → ℝ) :
    ∃ a b : P.faces, ∃ l : P.dual.Walk u a, ∃ q : P.dual.Walk a b, ∃ r : P.dual.Walk b v,
      p = l.append (q.append r) ∧ q.IsPath ∧ q.darts = crossingDarts p γ ∧
      (∀ d ∈ l.darts, firstHit γ d = 0) ∧ (∀ d ∈ r.darts, firstHit γ d = 1) := by
  let start := p.darts.filter fun d => decide (firstHit γ d = 0)
  let finish := p.darts.filter fun d => decide (firstHit γ d = 1)
  have hs : p.darts = start ++ (crossingDarts p γ ++ finish) :=
    (darts_eq_append_crossingDarts hp γ).trans (List.append_assoc ..)
  let n := start.length
  let m := (crossingDarts p γ).length
  refine ⟨_, _, p.take n, (p.drop n).take m, (p.drop n).drop m, ?_, (hp.drop n).take m,
    ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.append_take_drop_eq, SimpleGraph.Walk.append_take_drop_eq]
  · rw [SimpleGraph.Walk.darts_take, SimpleGraph.Walk.darts_drop, hs, List.drop_left,
      List.take_left]
  · rw [SimpleGraph.Walk.darts_take, hs, List.take_left]
    exact fun _ hd => of_decide_eq_true (List.mem_filter.mp hd).2
  · rw [SimpleGraph.Walk.darts_drop, SimpleGraph.Walk.darts_drop, hs, List.drop_left,
      List.drop_left]
    exact fun _ hd => of_decide_eq_true (List.mem_filter.mp hd).2

theorem nodup_edges_crossingDarts (hp : p.IsTrail) (γ : I → P.vertices → ℝ) :
    ((crossingDarts p γ).map SimpleGraph.Dart.edge).Nodup :=
  hp.edges_nodup.sublist (List.filter_sublist.map _)

theorem strictMono_withEndpoints {n : ℕ} {τ : Fin n → I} (hτ : StrictMono τ)
    (hi : ∀ i, τ i ∈ Set.Ioo 0 1) : StrictMono (withEndpoints 0 τ 1) := by
  rw [withEndpoints, Fin.strictMono_cons]
  constructor
  · simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨fun i => (hi i).1, zero_lt_one⟩
  · rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨hτ, fun i _ => (hi i).2, fun i h => (i.castSucc_lt_last.not_ge h).elim⟩

end FirstHits

namespace IsStraightLift

variable {X : P.vertices → Point} {x y : P.vertices → ℝ} {γ : Path x y} {t : I}
  (h : IsStraightLift X γ) (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
  (hv : ∀ a ∈ Set.Ioo (0 : I) 1, γ a ∉ Set.range P.vertex)
  (hne : ∀ e, ¬ FollowsEdge γ e) (hp : p.IsPath)
  (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val)

include h hX ho hv hne hp hx hy

theorem crossesHinge_iff_mem_crossingDarts :
    CrossesHinge γ t d ↔ d ∈ crossingDarts p γ ∧ t = firstHit γ d := by
  rw [h.crossesHinge_iff_firstHit hX ho hv hne hp hx hy, mem_crossingDarts]
  constructor
  · rintro ⟨hd, rfl, ht⟩
    exact ⟨⟨hd, ht⟩, rfl⟩
  · rintro ⟨⟨hd, ht⟩, rfl⟩
    exact ⟨hd, rfl, ht⟩

theorem crossesHinge_of_mem_crossingDarts (hd : d ∈ crossingDarts p γ) :
    CrossesHinge γ (firstHit γ d) d :=
  (h.crossesHinge_iff_mem_crossingDarts hX ho hv hne hp hx hy).mpr ⟨hd, rfl⟩

theorem pairwise_firstHit_lt_crossingDarts :
    (crossingDarts p γ).Pairwise fun d e => firstHit γ d < firstHit γ e := by
  have hle : (crossingDarts p γ).Pairwise fun d e => firstHit γ d ≤ firstHit γ e :=
    (pairwise_firstHit_le hp γ).filter _
  have hdiff := List.pairwise_map.mp (nodup_edges_crossingDarts hp.isTrail γ)
  refine (hle.and hdiff).imp_of_mem fun hd he hde => lt_of_le_of_ne hde.1 fun heq => ?_
  have hc := h.crossesHinge_of_mem_crossingDarts hX ho hv hne hp hx hy hd
  rw [heq] at hc
  exact hde.2 (congrArg SimpleGraph.Dart.edge
    (hc.unique (h.crossesHinge_of_mem_crossingDarts hX ho hv hne hp hx hy he)))

theorem strictMono_firstHit_crossingDarts :
    StrictMono fun i : Fin (crossingDarts p γ).length =>
      firstHit γ ((crossingDarts p γ).get i) :=
  fun _ _ hij => (h.pairwise_firstHit_lt_crossingDarts hX ho hv hne hp hx hy).rel_get_of_lt hij

theorem strictMono_firstHitTimes_of_darts_eq_crossingDarts {a b : P.faces}
    {q : P.dual.Walk a b} (hq : q.darts = crossingDarts p γ) :
    StrictMono (firstHitTimes q γ) := by
  rw [firstHitTimes, hq]
  exact strictMono_withEndpoints (h.strictMono_firstHit_crossingDarts hX ho hv hne hp hx hy)
    fun i => (mem_crossingDarts.mp (List.get_mem _ i)).2

end IsStraightLift

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
