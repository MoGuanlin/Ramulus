module

public import DelaunayDirect.LowerGP.MovedCoverage
public import DelaunayDirect.LowerGP.TerminalPaths
import Mathlib.Data.List.GetD
import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Filter Topology

variable {h φ : ℝ} {w : List ℝ}

namespace RunWalk

variable {ι : Type*} {s : ι → Site} {o u v : ι} {fs : List (Face ι)}
    {T : DirectionRun w φ} (A : RunWalk s h o fs T) {i j : ℕ}

theorem dist_vertices (hi : i < A.vertices.length) (hj : j < A.vertices.length) :
    dist (s A.vertices[i]).point (s A.vertices[j]).point = |(i : ℝ) - j| * h := by
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (s A.start).point,
    A.vertex_vector hi, A.vertex_vector hj, ← sub_smul, norm_smul, Real.norm_eq_abs,
    norm_displacement A.vectors.pos.le]

theorem dist_vertices_eq_sum (hi : i < A.vertices.length) (hj : j < A.vertices.length)
    (hij : i ≤ j) :
    dist (s A.vertices[i]).point (s A.vertices[j]).point = ∑ _k ∈ Finset.Ico i j, h := by
  rw [A.dist_vertices hi hj, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)),
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij]

theorem dist_vertices_succ (hi : i + 1 < A.vertices.length) :
    dist (s A.vertices[i]).point (s A.vertices[i + 1]).point = h := by
  rw [A.dist_vertices_eq_sum (Nat.lt_of_succ_lt hi) hi (Nat.le_succ i),
    Nat.Ico_succ_singleton, Finset.sum_singleton]

theorem exists_step_of_succ (hi : i + 1 < A.vertices.length) :
    ∃ G ∈ A.run, A.vertices[i] = G.src ∧ A.vertices[i + 1] = G.dst := by
  have hr : i < A.run.length := by simpa [vertices] using hi
  refine ⟨A.run[i], List.getElem_mem hr, ?_, ?_⟩
  · have hm : i < (A.run.map Face.src).length := by simpa using hr
    simp only [vertices, List.getElem_append_left hm, List.getElem_map]
  · simp only [vertices, ← A.along.vertices, List.getElem_cons_succ, List.getElem_map]

variable (hb : ∀ G ∈ A.run, (s G.src).EdgeBound (s G.dst))
include hb

theorem edgeBound_vertices_of_le (hi : i < A.vertices.length) (hj : j < A.vertices.length)
    (hij : i ≤ j) : (s A.vertices[i]).EdgeBound (s A.vertices[j]) := by
  let L : ℕ → ℝ := fun k => (s (A.vertices.getD k A.stop)).label
  have label {k : ℕ} (hk : k < A.vertices.length) : L k = (s A.vertices[k]).label := by
    simp only [L, List.getD_eq_getElem _ _ hk]
  rw [Site.EdgeBound, ← label hi, ← label hj, ← Real.dist_eq, A.dist_vertices_eq_sum hi hj hij]
  apply dist_le_Ico_sum_of_dist_le hij
  intro k _ hk
  have hs : k + 1 < A.vertices.length := (Nat.succ_le_of_lt hk).trans_lt hj
  obtain ⟨G, hg, ha, hd⟩ := A.exists_step_of_succ hs
  rw [label (hk.trans hj), label hs, Real.dist_eq]
  refine le_trans ?_ (A.dist_vertices_succ hs).le
  rw [ha, hd]
  exact hb G hg

theorem edgeBound_of_mem_vertices (hu : u ∈ A.vertices) (hv : v ∈ A.vertices) :
    (s u).EdgeBound (s v) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  rcases le_total i j with hij | hji
  · exact A.edgeBound_vertices_of_le hb hi hj hij
  exact (A.edgeBound_vertices_of_le hb hj hi hji).symm

end RunWalk

namespace RhombusSort

variable {n k : ℕ} {S : CoreStrip n} {D : RhombusSort S} {u v : D.Vertex}

def candidatePairs (D : RhombusSort S) (h : ℝ) (w : List ℝ) : Set (D.Vertex × D.Vertex) :=
  {p | p.1 ≠ p.2 ∧ (D.OldEdge p.1 p.2 ∨ D.CommonRun h w p.1 p.2)}

theorem finite_candidatePairs (D : RhombusSort S) (h : ℝ) (w : List ℝ) :
    (D.candidatePairs h w).Finite := Set.toFinite _

namespace Built

variable (B : Built h k D)
include B

theorem edgeBound_of_oldEdge (he : D.OldEdge u v) : (D.site u).EdgeBound (D.site v) := by
  obtain ⟨G, hg, heq⟩ := he
  have hb := B.edgeBound_of_mem_faceSides hg
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hb
  · exact hb.symm

theorem edgeBound_of_commonRun (hr : D.CommonRun h w u v) : (D.site u).EdgeBound (D.site v) := by
  obtain ⟨_, _, A, hu, hv⟩ := hr
  exact A.edgeBound_of_mem_vertices (fun G hg => (B.ok.2.2 G (A.run_subset hg)).1) hu hv

theorem edgeBound_of_mem_candidatePairs (hp : (u, v) ∈ D.candidatePairs h w) :
    (D.site u).EdgeBound (D.site v) :=
  hp.2.elim B.edgeBound_of_oldEdge B.edgeBound_of_commonRun

end Built

namespace Sorted

variable {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem dist_pos_of_mem_candidatePairs (hp : (u, v) ∈ D.candidatePairs h w) :
    0 < dist (D.site u).point (D.site v).point :=
  dist_pos.mpr (H.site_point_injective.ne hp.1)

theorem eventually_legal_adj_mem_candidatePairs :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), ∀ (C : D.StrictCircles x)
      (L : LegalDelaunay (D.movedSites x)) (u v : D.Vertex),
      L.graph.Adj (C.vertexEquiv H.built u) (C.vertexEquiv H.built v) →
        (u, v) ∈ D.candidatePairs h w := by
  filter_upwards [H.eventually_legal_adj_oldEdge_or_commonRun] with x hx C L u v huv
  exact ⟨(C.vertexEquiv H.built).injective.ne_iff.mp huv.ne, hx C L u v huv⟩

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
