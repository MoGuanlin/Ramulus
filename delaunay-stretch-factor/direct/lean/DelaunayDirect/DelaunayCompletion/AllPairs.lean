import DelaunayDirect.DelaunayCompletion.RationalGP

namespace DelaunayDirect.DelaunayCompletion

open Filter Topology

variable {S X : Finset Pt} {D : DelaunayTriangulation S} {DX : DelaunayTriangulation X}
  {η : ℝ}

theorem compare_by_walks (f : S → X) {c b : ℝ} (hc : 0 ≤ c)
    (step : ∀ i j, D.graph.Adj i j →
      ∃ w : DX.graph.Walk (f i) (f j), c * walkCost dist w ≤ b * dist i j)
    (i j : S) : c * d_D DX (f i) (f j) ≤ b * d_D D i j := by
  have expand {u v : S} (w : D.graph.Walk u v) :
      ∃ w' : DX.graph.Walk (f u) (f v), c * walkCost dist w' ≤ b * walkCost dist w := by
    induction w with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a b' d hab w ih =>
      obtain ⟨p, hp⟩ := step a b' hab
      obtain ⟨q, hq⟩ := ih
      refine ⟨p.append q, ?_⟩
      rw [walkCost_cons, walkCost_append, mul_add, mul_add]
      exact add_le_add hp hq
  obtain ⟨p, hp⟩ := exists_shortest_d_D D i j
  obtain ⟨w, hw⟩ := expand p.val
  rw [← hp]
  exact (mul_le_mul_of_nonneg_left (d_D_le_walkCost DX _ _ w) hc).trans hw

def ExactReplacement (D : DelaunayTriangulation S) (i j : S) : Prop :=
  ∃ w : D.graph.Walk i j, walkCost dist w = dist i j

theorem allPairs_of_replacements (e : S ≃ X) (hη : η < 1)
    (hm : MetricTests (fun i : S => i.val) (fun i => (e i).val) η)
    (keep : ∀ i j, D.graph.Adj i j → DX.graph.Adj (e i) (e j))
    (replace : ∀ i j, DX.graph.Adj (e i) (e j) → ExactReplacement D i j)
    (i j : S) :
    (1 - η) * d_D D i j ≤ d_D DX (e i) (e j) ∧
    d_D DX (e i) (e j) ≤ (1 + η) * d_D D i j := by
  constructor
  · have lower : (1 - η) * d_D D (e.symm (e i)) (e.symm (e j)) ≤ 1 * d_D DX (e i) (e j) := by
      apply compare_by_walks e.symm (sub_nonneg.mpr hη.le)
      intro u v huv
      obtain ⟨w, hw⟩ := replace (e.symm u) (e.symm v) (by simpa using huv)
      refine ⟨w, ?_⟩
      rw [hw, one_mul]
      have hdist := (hm.lengths _ _ (e.symm.injective.ne huv.ne)).1.le
      rw [e.apply_symm_apply, e.apply_symm_apply] at hdist
      exact hdist
    simpa using lower
  · rw [← one_mul (d_D DX (e i) (e j))]
    apply compare_by_walks e zero_le_one
    intro u v huv
    refine ⟨.cons (keep u v huv) .nil, ?_⟩
    rw [one_mul, walkCost_cons, walkCost_nil, add_zero]
    exact (hm.lengths u v huv.ne).2.le

theorem exists_emptyTriple_of_adj {ι : Type*} (e : ι ≃ X) {i j : ι}
    (h : DX.graph.Adj (e i) (e j)) : ∃ k, EmptyTriple (fun l => (e l).val) i j k := by
  obtain ⟨hne, T, hT, hi, hj⟩ := h
  obtain ⟨v, hv, hnot⟩ : ∃ v ∈ T.vertices, v ∉ ({(e i).val, (e j).val} : Finset Pt) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [T.card_vertices]
    exact Finset.card_le_two.trans_lt (by decide)
  obtain ⟨k, hk⟩ := e.surjective ⟨v, DX.vertices_subset T hT hv⟩
  have hvk : (e k).val = v := congrArg Subtype.val hk
  rw [← hvk] at hv hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨k, ne_of_apply_ne e hne, ne_of_apply_ne (fun l => (e l).val) (Ne.symm hnot.1),
    ne_of_apply_ne (fun l => (e l).val) (Ne.symm hnot.2), T.circumdisk, T.on_circle hi,
    T.on_circle hj, T.on_circle hv, fun l => DX.empty_disk T hT _ (e l).property⟩

def RationalRealization (D : DelaunayTriangulation S) (η : ℝ) : Prop :=
  ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (e : S ≃ X),
    RationalSites X ∧ GeneralPosition X ∧
    MetricTests (fun i : S => i.val) (fun i => (e i).val) η ∧
    ∀ i j, (1 - η) * d_D D i j ≤ d_D DX (e i) (e j) ∧
      d_D DX (e i) (e j) ≤ (1 + η) * d_D D i j

theorem rationalRealization_of_strict_motion (w : S → Pt) (index : S ↪ ℕ)
    (triangulate : ∀ (X : Finset Pt) (e : S ≃ X), GeneralPosition X →
      ∃ DX : DelaunayTriangulation X, ∀ i j k,
        EmptyTriple (fun l => (e l).val) i j k → DX.graph.Adj (e i) (e j))
    (hη : 0 < η) (hη' : η < 1)
    (strict : ∀ᶠ τ in 𝓝[>] (0 : ℝ), StrictTests (motion Subtype.val w index τ))
    (retained : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i j, D.graph.Adj i j →
      ∃ k, EmptyTriple (motion Subtype.val w index τ) i j k)
    (replaced : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i j k,
      EmptyTriple (motion Subtype.val w index τ) i j k → ExactReplacement D i j) :
    RationalRealization D η := by
  have hlim := tendsto_motion Subtype.val w index
  have near := hlim.eventually (metricTests_self Subtype.val_injective (half_pos hη)).eventually
  obtain ⟨τ, hp, hm, keep, replace⟩ := (strict.and (near.and (retained.and replaced))).exists
  obtain ⟨X, e, hrat, hgp, hs, hq⟩ := exists_rational_sameSigns hp hm hη hη'
  obtain ⟨DX, hDX⟩ := triangulate X e hgp
  refine ⟨X, DX, e, hrat, hgp, hq, allPairs_of_replacements e hη' hq ?_ ?_⟩
  · intro i j hij
    obtain ⟨k, hk⟩ := keep i j hij
    exact hDX i j k ((hs.emptyTriple_iff hp i j k).mp hk)
  · intro i j hij
    obtain ⟨k, hk⟩ := exists_emptyTriple_of_adj e hij
    exact replace i j k ((hs.emptyTriple_iff hp i j k).mpr hk)

end DelaunayDirect.DelaunayCompletion
