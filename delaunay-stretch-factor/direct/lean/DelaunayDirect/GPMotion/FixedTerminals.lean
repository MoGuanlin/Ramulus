module

public import DelaunayDirect.GPMotion.Similarity
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter SimpleGraph
open scoped Topology

section Reindex

variable {ι κ : Type*} {p : ι → Pt}

theorem cell_comp_equiv (p : ι → Pt) (e : κ ≃ ι) (i : κ) :
    cell (p ∘ e) i = cell p (e i) := by
  ext c
  exact (e.surjective.forall (p := fun k => dist (p (e i)) c ≤ dist (p k) c)).symm

def forcedGraphIso (p : ι → Pt) (e : κ ≃ ι) : forcedGraph (p ∘ e) ≃g forcedGraph p where
  toEquiv := e
  map_rel_iff' := by
    intro i j
    change (forcedGraph p).Adj (e i) (e j) ↔ (forcedGraph (p ∘ e)).Adj i j
    simp only [forcedGraph, cell_comp_equiv, ne_eq, Equiv.apply_eq_iff_eq]

private theorem forcedDist_le_comp_equiv [Finite κ] (hp : Function.Injective p) (e : κ ≃ ι)
    (i j : κ) : forcedDist p (e i) (e j) ≤ forcedDist (p ∘ e) i j := by
  obtain ⟨q, hq⟩ := exists_shortest_forced_path (hp.comp e.injective) i j
  rw [← hq]
  have h := forcedDist_le_walkCost (q.val.map (forcedGraphIso p e).toHom)
  rw [walkCost, Walk.darts_map, List.map_map] at h
  exact h

theorem forcedDist_comp_equiv [Finite ι] [Finite κ] (hp : Function.Injective p) (e : κ ≃ ι)
    (i j : κ) : forcedDist (p ∘ e) i j = forcedDist p (e i) (e j) := by
  refine le_antisymm ?_ (forcedDist_le_comp_equiv hp e i j)
  have h := forcedDist_le_comp_equiv (hp.comp e.injective) e.symm (e i) (e j)
  simpa only [Equiv.symm_apply_apply, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id] using h

theorem NormalizedSites.comp_equiv {s t : κ} (e : κ ≃ ι) (hp : NormalizedSites (e s) (e t) p) :
    NormalizedSites s t (p ∘ e) where
  injective := hp.injective.comp e.injective
  noncollinear := by rw [e.surjective.range_comp]; exact hp.noncollinear
  source := hp.source
  target := hp.target

end Reindex

variable {N : ℕ}

theorem exists_fixed_terminals_subseq (q : ℕ → ForcedQuery N) :
    ∃ (m : ℕ) (s t : Fin m) (φ : ℕ → ℕ), 3 ≤ m ∧ m ≤ N ∧ s ≠ t ∧ StrictMono φ ∧
      ∀ n, ∃ e : Fin m ≃ (q (φ n)).sites, e s = (q (φ n)).s ∧ e t = (q (φ n)).t := by
  have h : ∃ᶠ n in atTop, ∃ m ∈ Set.Icc 3 N, ∃ s t : Fin m,
      ∃ e : Fin m ≃ (q n).sites, e s = (q n).s ∧ e t = (q n).t := by
    refine (Eventually.of_forall fun n => ?_).frequently
    let e := (q n).sites.equivFin
    exact ⟨_, ⟨(q n).card_ge, (q n).card_le⟩, e (q n).s, e (q n).t, e.symm,
      e.symm_apply_apply _, e.symm_apply_apply _⟩
  obtain ⟨m, hm, hm'⟩ := (Set.finite_Icc 3 N).frequently_exists.mp h
  obtain ⟨s, hs⟩ := frequently_exists.mp hm'
  obtain ⟨t, ht⟩ := frequently_exists.mp hs
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop ht
  obtain ⟨e, es, et⟩ := he 0
  refine ⟨m, s, t, φ, hm.1, hm.2, ?_, hφ, he⟩
  exact fun hst => (q (φ 0)).ne (es.symm.trans ((congrArg e hst).trans et))

theorem exists_fixed_normalized_seq (hN : 4 ≤ N) :
    ∃ (m : ℕ) (s t : Fin m) (p : ℕ → Fin m → Pt), 3 ≤ m ∧ m ≤ N ∧ s ≠ t ∧
      (∀ n, NormalizedSites s t (p n)) ∧ Monotone (fun n => forcedDist (p n) s t) ∧
      Tendsto (fun n => forcedDist (p n) s t) atTop (𝓝 (C_N N)) := by
  obtain ⟨q, hmon, hlim⟩ := exists_normalized_forcedQuery_seq hN
  obtain ⟨m, s, t, φ, hm, hmN, hne, hφ, he⟩ := exists_fixed_terminals_subseq q
  choose e hs ht using he
  let p (n : ℕ) := (q (φ n)).normalized ∘ e n
  refine ⟨m, s, t, p, hm, hmN, hne, fun n => ?_, ?_⟩
  · apply NormalizedSites.comp_equiv (e n)
    rw [hs, ht]
    exact (q (φ n)).normalized_sites
  · have hd (n : ℕ) : forcedDist (p n) s t =
        forcedDist (q (φ n)).normalized (q (φ n)).s (q (φ n)).t := by
      unfold p
      rw [forcedDist_comp_equiv (q (φ n)).normalized_sites.injective, hs, ht]
    simp_rw [hd]
    exact ⟨hmon.comp hφ.monotone, hlim.comp hφ.tendsto_atTop⟩

end DelaunayDirect.GPMotion
