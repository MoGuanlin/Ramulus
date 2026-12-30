import DelaunayChains.FigureMesh.ChordPieces
import DelaunayChains.FigureMesh.MeshCover
import DelaunayChains.MeshLimit.EdgeLabels

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension Set
open MeshLimit (chordArgs exists_dense_chord_list MeshData ChordSweep ChordDisks)

variable (N : LimitFigureBounds)

def chordList : ℕ → Pt × Pt :=
  (exists_dense_chord_list (chordPair N) (continuousOn_chordPair N)).choose

theorem chordList_spec :
    range (chordList N) = ⋃ i, chordPair N i '' chordArgs ∧
      ∀ i, chordPair N i 0 ∈ range (chordList N) ∧ chordPair N i 1 ∈ range (chordList N) ∧
        chordPair N i '' Icc 0 1 ⊆ closure (range (chordList N) ∩ chordPair N i '' Icc 0 1) :=
  (exists_dense_chord_list (chordPair N) (continuousOn_chordPair N)).choose_spec

theorem chordList_mem (j : ℕ) : chordList N j ∈ generatingPairs N := by
  have h : range (chordList N) ⊆ generatingPairs N := by
    rw [(chordList_spec N).1]
    exact iUnion_mono fun _ => image_mono inter_subset_left
  exact h (mem_range_self j)

theorem generating_endpoints (c : ProductChecks N) {e : Pt × Pt} (he : e ∈ generatingPairs N) :
    e.1 ∈ (figureContract N).Sigma ∧ e.2 ∈ (figureContract N).Sigma := by
  obtain ⟨D, hc⟩ := (mem_generatingPairs_iff N).mp he
  have hd := hc.emptyChord (periodTests N) (periodScaleBounds N) c.placementBounds (period N).joins
  rw [← sites_eq]
  exact ⟨hd.left_mem.1, hd.right_mem.1⟩

theorem sigma_eq_endpoints_union_tips (c : ProductChecks N) :
    let P := figureContract N
    P.Sigma = (⋃ e ∈ generatingPairs N, ({e.1, e.2} : Set Pt)) ∪ {P.T_tip_star, P.T_tip} := by
  intro P
  refine Subset.antisymm ?_ (union_subset
    (iUnion₂_subset fun _ he => pair_subset_iff.mpr (generating_endpoints N c he))
    (pair_subset P.hTstar_mem P.hT_mem))
  intro z hz
  by_cases ht : z ∈ ({P.T_tip_star, P.T_tip} : Set Pt)
  · exact Or.inr ht
  obtain ⟨D, C, hg, hC⟩ := (mainRun N).generator_of_site (period N) (period N).tip
    (periodScaleBounds N).pos ((sites_eq N).symm.subset hz)
    (fun h => ht (Or.inr (h.trans (tip_eq N)))) (fun h => ht (Or.inl (h.trans (tipStar_eq N))))
  obtain ⟨a, b, hc, hab⟩ := hg.chord_through hC
  exact Or.inl (mem_iUnion₂.mpr ⟨(a, b), (mem_generatingPairs_iff N).mpr ⟨D, hc⟩, hab⟩)

def listedDisk (j : ℕ) : Disk :=
  ((mem_generatingPairs_iff N).mp (chordList_mem N j)).choose

theorem listedDisk_chord (j : ℕ) :
    GeneratingChord N (listedDisk N j) (chordList N j).1 (chordList N j).2 :=
  ((mem_generatingPairs_iff N).mp (chordList_mem N j)).choose_spec

theorem listedDisk_empty (c : ProductChecks N) (j : ℕ) :
    EmptyChord (K N) (listedDisk N j) (chordList N j).1 (chordList N j).2 :=
  (listedDisk_chord N j).emptyChord_K (mainLabel N) (outgoingLabel N) (periodTests N)
    (periodScaleBounds N) (period N).joins c.placementBounds c.mainEndOrdinates

namespace CoveredExtension

variable {N} (E : CoveredExtension N) (c : ProductChecks N)

abbrev mesh : MeshData :=
  E.meshData c (chordList N) (fun j => generating_endpoints N c (chordList_mem N j))

def chordSweep : ChordSweep (E.mesh c) :=
  ChordSweep.ofPieces (chordPair N)
    (fun i t ht => generating_endpoints N c (mem_iUnion.mpr ⟨i, t, ht, rfl⟩))
    ((frameBox_sdiff_K N c).trans (sweptRegion_eq_iUnion N))
    (fun i => ((chordList_spec N).2 i).2.2)

theorem mem_chordSweep_pairs_iff {e : Pt × Pt} :
    e ∈ (E.chordSweep c).pairs ↔ ∃ D, GeneratingChord N D e.1 e.2 :=
  mem_generatingPairs_iff N

def chordDisks : ChordDisks (E.mesh c) where
  disk := listedDisk N
  ne j := (listedDisk_empty N c j).ne
  on_circle j := ⟨(listedDisk_empty N c j).left_mem.2, (listedDisk_empty N c j).right_mem.2⟩
  clear j := (listedDisk_empty N c j).clear.symm
  shared j k he := by
    have hk := listedDisk_chord N k
    rw [← he] at hk
    exact (listedDisk_chord N j).common_endpoint (periodTests N) (periodScaleBounds N)
      c.placementBounds (period N).joins hk

end CoveredExtension
end DelaunayChains.FigureMesh
