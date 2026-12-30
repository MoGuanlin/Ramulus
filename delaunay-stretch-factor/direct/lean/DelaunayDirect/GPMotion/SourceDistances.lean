module

public import DelaunayDirect.GPMotion.StrictSelection

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open SimpleGraph

theorem label_eq_walkCost_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : V → V → ℝ) (f : V → ℝ) (h : ∀ i j, G.Adj i j → f j - f i ≤ w i j)
    (p : G.Walk u v) :
    f v - f u = walkCost w p ↔ ∀ d ∈ p.darts, f d.snd - f d.fst = w d.fst d.snd := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [walkCost_cons, ← sub_add_sub_cancel (f c) (f b) (f a), add_comm (f c - f b),
      Walk.darts_cons, List.forall_mem_cons, ← ih]
    have hb := h a b hab
    have ht := label_le_walkCost w f h p
    constructor
    · intro he
      exact ⟨hb.eq_of_not_lt fun hlt => (add_lt_add_of_lt_of_le hlt ht).ne he,
        ht.eq_of_not_lt fun hlt => (add_lt_add_of_le_of_lt hb hlt).ne he⟩
    · exact fun he => congrArg₂ (· + ·) he.1 he.2

variable {S : Finset Pt} {D : DelaunayTriangulation S} {f : S → ℝ} {s t : S}

theorem StrictOptional.sub_le_dist (hs : StrictOptional D f)
    (hf : ForcedFeasible Subtype.val f) (i j : S) (h : D.graph.Adj i j) :
    f j - f i ≤ dist i j := by
  by_cases hg : (forcedGraph (Subtype.val : S → Pt)).Adj i j
  · exact (abs_sub_le_iff.mp (hf i j hg)).2
  · exact (abs_sub_lt_iff.mp (hs i j (optionalGraph_adj_iff.mpr ⟨h, hg⟩))).2.le

theorem StrictOptional.forced_of_tight (hs : StrictOptional D f) {i j : S}
    (h : D.graph.Adj i j) (he : f j - f i = dist i j) :
    (forcedGraph (Subtype.val : S → Pt)).Adj i j := by
  by_contra hg
  exact (abs_sub_lt_iff.mp (hs i j (optionalGraph_adj_iff.mpr ⟨h, hg⟩))).2.ne he

namespace StrictOptional

variable (hs : StrictOptional D (forcedDist Subtype.val s))
include hs

theorem d_D_eq_forcedDist (t : S) : d_D D s t = forcedDist Subtype.val s t := by
  refine le_antisymm (d_D_le_forcedDist D s t) ?_
  have hf := forcedFeasible_forcedDist Subtype.val_injective s
  simpa only [forcedDist_self Subtype.val_injective, sub_zero] using
    label_le_d_D D s t _ (hs.sub_le_dist hf)

theorem shortest_iff_tight_forced (p : D.graph.Walk s t) :
    walkCost dist p = d_D D s t ↔ ∀ d ∈ p.darts,
      (forcedGraph (Subtype.val : S → Pt)).Adj d.fst d.snd ∧
      forcedDist Subtype.val s d.snd - forcedDist Subtype.val s d.fst = dist d.fst d.snd := by
  have hf := forcedFeasible_forcedDist Subtype.val_injective s
  have he := label_eq_walkCost_iff dist _ (hs.sub_le_dist hf) p
  rw [forcedDist_self Subtype.val_injective, sub_zero, ← hs.d_D_eq_forcedDist t] at he
  rw [eq_comm, he]
  exact ⟨fun h d hd => ⟨hs.forced_of_tight d.adj (h d hd), h d hd⟩,
    fun h d hd => (h d hd).2⟩

theorem shortest_edges_forced (p : D.graph.Walk s t) (hp : walkCost dist p = d_D D s t) :
    ∀ e ∈ p.edges, e ∈ (forcedGraph (Subtype.val : S → Pt)).edgeSet := by
  rw [Walk.edges_eq_map_darts]
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ((hs.shortest_iff_tight_forced p).mp hp d hd).1

theorem shortest_iff_mapLe (p : D.graph.Walk s t) :
    walkCost dist p = d_D D s t ↔
      ∃ q : (forcedGraph (Subtype.val : S → Pt)).Walk s t,
        q.mapLe (forcedGraph_le D) = p ∧ walkCost dist q = forcedDist Subtype.val s t := by
  have cost (q : (forcedGraph (Subtype.val : S → Pt)).Walk s t) :
      walkCost dist (q.mapLe (forcedGraph_le D)) = walkCost dist q := by
    rw [walkCost, Walk.mapLe, Walk.darts_map, List.map_map]
    rfl
  constructor
  · intro hp
    let q := p.transfer _ (hs.shortest_edges_forced p hp)
    have he : q.mapLe (forcedGraph_le D) = p := by
      have hq : ∀ e ∈ q.edges, e ∈ D.graph.edgeSet :=
        fun _ he => edgeSet_mono (forcedGraph_le D) (q.edges_subset_edgeSet he)
      rw [← q.transfer_eq_mapLe hq (forcedGraph_le D)]
      exact (p.transfer_transfer _ hq).trans p.transfer_self
    exact ⟨q, he, by rw [← cost, he, hp, hs.d_D_eq_forcedDist]⟩
  · rintro ⟨q, rfl, hq⟩
    rw [cost, hq, hs.d_D_eq_forcedDist]

end StrictOptional

theorem exists_source_refinement (hnc : ¬Collinear ℝ (S : Set Pt)) (s : S) :
    ∃ D : DelaunayTriangulation S, StrictOptional D (forcedDist Subtype.val s) ∧
      ∀ t : S, d_D D s t = forcedDist Subtype.val s t := by
  obtain ⟨D, hs⟩ := exists_strictOptional hnc (forcedFeasible_forcedDist Subtype.val_injective s)
  exact ⟨D, hs, hs.d_D_eq_forcedDist⟩

def budgetRatios (N : ℕ) : Set ℝ :=
  {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (s t : S),
    3 ≤ S.card ∧ S.card ≤ N ∧ s ≠ t ∧ d_D D s t / dist s t = r}

def forcedBudgetRatios (N : ℕ) : Set ℝ :=
  {r | ∃ (S : Finset Pt) (s t : S), ¬Collinear ℝ (S : Set Pt) ∧
    3 ≤ S.card ∧ S.card ≤ N ∧ s ≠ t ∧ forcedDist Subtype.val s t / dist s t = r}

def C_N (N : ℕ) : ℝ := sSup (budgetRatios N)

theorem forcedBudgetRatios_subset_budgetRatios (N : ℕ) :
    forcedBudgetRatios N ⊆ budgetRatios N := by
  rintro _ ⟨S, s, t, hnc, h3, hN, hne, rfl⟩
  obtain ⟨D, _, he⟩ := exists_source_refinement hnc s
  exact ⟨S, D, s, t, h3, hN, hne, by rw [he]⟩

theorem C_N_eq_sSup_forcedBudgetRatios (N : ℕ) : C_N N = sSup (forcedBudgetRatios N) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨S, D, s, t, h3, hN, hne, rfl⟩
    exact ⟨_, ⟨S, s, t, D.noncollinear, h3, hN, hne, rfl⟩,
      div_le_div_of_nonneg_right (d_D_le_forcedDist D s t) dist_nonneg⟩
  · exact fun r hr => ⟨r, forcedBudgetRatios_subset_budgetRatios N hr, le_rfl⟩

end DelaunayDirect.GPMotion
