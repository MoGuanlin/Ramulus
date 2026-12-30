module

public import DelaunayChains.MeshLimit.EdgeCrossing

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter AffineMap
open scoped Topology

variable {X Y a b p : Pt}

theorem nontrivial_inter_of_line_eq (hne : X ≠ Y) (hab : a ≠ b)
    (hl : line[ℝ, X, Y] = line[ℝ, a, b])
    (hmeet : (openSegment ℝ X Y ∩ openSegment ℝ a b).Nonempty) :
    (openSegment ℝ X Y ∩ openSegment ℝ a b).Nontrivial := by
  have ha : a ∈ line[ℝ, X, Y] := hl.symm ▸ left_mem_affineSpan_pair ℝ a b
  have hb : b ∈ line[ℝ, X, Y] := hl.symm ▸ right_mem_affineSpan_pair ℝ a b
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  have hst : s ≠ t := by rintro rfl; exact hab rfl
  have hinj := lineMap_injective ℝ hne
  rw [openSegment_eq_image_lineMap ℝ X Y, ← image_openSegment,
    ← image_inter hinj, openSegment_eq_Ioo' hst, Ioo_inter_Ioo] at hmeet ⊢
  rw [image_nontrivial hinj]
  obtain ⟨r, hr⟩ := image_nonempty.mp hmeet
  obtain ⟨q, hrq, hq⟩ := exists_between hr.2
  exact ⟨r, hr, q, ⟨hr.1.trans hrq, hq⟩, hrq.ne⟩

theorem pair_eq_of_collinear_meet {K : Set Pt} (hne : X ≠ Y) (hab : a ≠ b)
    (hX : X ∈ K) (hY : Y ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hXY : Disjoint K (openSegment ℝ X Y)) (hAB : Disjoint K (openSegment ℝ a b))
    (hl : line[ℝ, X, Y] = line[ℝ, a, b])
    (hmeet : (openSegment ℝ X Y ∩ openSegment ℝ a b).Nonempty) :
    s(X, Y) = s(a, b) := by
  have ho : (segment ℝ X Y ∩ segment ℝ a b).Nontrivial :=
    (nontrivial_inter_of_line_eq hne hab hl hmeet).mono
      (inter_subset_inter (openSegment_subset_segment ..) (openSegment_subset_segment ..))
  have h₁ := ChainReduction.segment_subset_of_nontrivial_inter hne
    (Set.disjoint_left.mp hXY ha) (Set.disjoint_left.mp hXY hb) ho
  have h₂ := ChainReduction.segment_subset_of_nontrivial_inter hab
    (Set.disjoint_left.mp hAB hX) (Set.disjoint_left.mp hAB hY) (inter_comm _ _ ▸ ho)
  rw [Sym2.eq_iff, ← pair_eq_pair_iff, ← ChainReduction.extremePoints_segment,
    ← ChainReduction.extremePoints_segment a b, Set.Subset.antisymm h₁ h₂]

structure ChordSweep (D : MeshData) where
  pairs : Set (Pt × Pt)
  endpoints : ∀ e ∈ pairs, e.1 ∈ D.sigma ∧ e.2 ∈ D.sigma
  swept : frameBox \ D.K = ⋃ e ∈ pairs, openSegment ℝ e.1 e.2
  dense : pairs ⊆ closure (range D.chord)

variable {D : MeshData}

namespace ChordSweep

def ofPieces {ι : Type*} (P : ι → ℝ → Pt × Pt)
    (hend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (P i t).1 ∈ D.sigma ∧ (P i t).2 ∈ D.sigma)
    (hs : frameBox \ D.K = ⋃ i, ⋃ t ∈ Icc (0 : ℝ) 1, openSegment ℝ (P i t).1 (P i t).2)
    (hd : ∀ i, P i '' Icc 0 1 ⊆ closure (range D.chord ∩ P i '' Icc 0 1)) :
    ChordSweep D where
  pairs := ⋃ i, P i '' Icc 0 1
  endpoints := by
    intro e he
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp he
    exact hend i t ht
  swept := by simp only [hs, biUnion_iUnion, biUnion_image]
  dense := iUnion_subset fun i => (hd i).trans (closure_mono inter_subset_left)

variable (G : ChordSweep D) {e : Pt × Pt}

theorem endpoints_mem_K (he : e ∈ G.pairs) : e.1 ∈ D.K ∧ e.2 ∈ D.K :=
  ⟨D.boundary (.inl (.inl (G.endpoints e he).1)), D.boundary (.inl (.inl (G.endpoints e he).2))⟩

theorem clear (he : e ∈ G.pairs) : Disjoint D.K (openSegment ℝ e.1 e.2) := by
  have hs : openSegment ℝ e.1 e.2 ⊆ frameBox \ D.K := by
    rw [G.swept]
    exact subset_biUnion_of_mem (u := fun f => openSegment ℝ f.1 f.2) he
  exact Set.disjoint_left.mpr fun _ hk hp => (hs hp).2 hk

theorem ne (he : e ∈ G.pairs) : e.1 ≠ e.2 := by
  intro h
  apply Set.disjoint_left.mp (G.clear he) (G.endpoints_mem_K he).1
  rw [← h, openSegment_same]
  exact mem_singleton _

def IsGenerating (X Y : Pt) : Prop := ∃ e ∈ G.pairs, s(X, Y) = s(e.1, e.2)

theorem generating_of_swept (hX : X ∈ D.K) (hY : Y ∈ D.K) (hne : X ≠ Y)
    (hs : openSegment ℝ X Y ⊆ frameBox \ D.K)
    (hline : ∀ ⦃A B P : Pt⦄, A ≠ B → (A, B) ∈ closure (range D.chord) →
      P ∈ openSegment ℝ X Y → P ∈ openSegment ℝ A B → line[ℝ, X, Y] = line[ℝ, A, B]) :
    G.IsGenerating X Y := by
  have hm : midpoint ℝ X Y ∈ openSegment ℝ X Y := midpoint_mem_openSegment ..
  have hp := hs hm
  rw [G.swept] at hp
  obtain ⟨e, he, hq⟩ := mem_iUnion₂.mp hp
  have hl := hline (G.ne he) (G.dense he) hm hq
  obtain ⟨ha, hb⟩ := G.endpoints_mem_K he
  exact ⟨e, he, pair_eq_of_collinear_meet hne (G.ne he) hX hY ha hb
    (Set.disjoint_left.mpr fun _ hk hi => (hs hi).2 hk) (G.clear he) hl ⟨_, hm, hq⟩⟩

end ChordSweep

structure EdgeLabels (G : ChordSweep D) (F Fe : Pt → ℝ) : Prop where
  chord_le : ∀ e ∈ G.pairs, |F e.1 - F e.2| ≤ dist e.1 e.2
  agrees : EqOn Fe F D.sigma
  frame_zero : ∀ p ∈ frame, Fe p = 0

variable {G : ChordSweep D} {F Fe : Pt → ℝ}

theorem EdgeLabels.generating_le (L : EdgeLabels G F Fe) (h : G.IsGenerating X Y) :
    |Fe X - Fe Y| ≤ dist X Y := by
  obtain ⟨e, he, heq⟩ := h
  obtain ⟨ha, hb⟩ := G.endpoints e he
  have hle : |Fe e.1 - Fe e.2| ≤ dist e.1 e.2 := by
    rw [L.agrees ha, L.agrees hb]
    exact L.chord_le e he
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hle
  · rwa [abs_sub_comm, dist_comm]

namespace FiniteMesh

variable (M : FiniteMesh D) (C : ChordDisks D) {m : ℕ → ℕ}
  (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (he : ∀ n, (M.triangulation C (m n)).graph.Adj (u n) (v n))
  (hu : Tendsto (fun n => (u n).val) atTop (𝓝 X))
  (hv : Tendsto (fun n => (v n).val) atTop (𝓝 Y))

include hm he hu hv

theorem edge_limit_generating_of_empty_disk (G : ChordSweep D) (hne : X ≠ Y) {O : Disk}
    (hx : X ∈ O.circle) (hy : Y ∈ O.circle) (hclear : Disjoint D.K O.openDisk) :
    G.IsGenerating X Y := by
  have hX := M.mem_K_of_tendsto hu
  have hY := M.mem_K_of_tendsto hv
  exact G.generating_of_swept hX hY hne
    (D.openSegment_subset_of_empty_disk hX hY hne hx hy hclear)
    (fun _ _ _ => M.edge_limit_line_eq_of_meet C hm he hu hv hne)

theorem edge_limit_frame_or_chord (G : ChordSweep D) (hne : X ≠ Y) :
    segment ℝ X Y ⊆ frame ∨ G.IsGenerating X Y := by
  obtain ⟨hX, hY, h⟩ := M.edge_limit_frame_or_swept C hm he hu hv hne
  exact h.imp_right fun H => G.generating_of_swept hX hY hne H.1 H.2

theorem edge_limit_label_le (L : EdgeLabels G F Fe) (hne : X ≠ Y) :
    |Fe X - Fe Y| ≤ dist X Y := by
  rcases M.edge_limit_frame_or_chord C hm he hu hv G hne with hf | hg
  · rw [L.frame_zero X (hf (left_mem_segment ..)), L.frame_zero Y (hf (right_mem_segment ..)),
      sub_zero, abs_zero]
    exact dist_nonneg
  · exact L.generating_le hg

theorem edge_limit_openSegment (hne : X ≠ Y) (hp : p ∈ openSegment ℝ X Y) (hout : p ∉ D.K) :
    openSegment ℝ X Y ⊆ frameBox \ D.K := by
  obtain ⟨_, _, hf | hs⟩ := M.edge_limit_frame_or_swept C hm he hu hv hne
  · exact (hout (D.boundary (.inl (.inr (hf (openSegment_subset_segment _ _ _ hp)))))).elim
  · exact hs.1

end FiniteMesh

end DelaunayChains.MeshLimit
