module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingFace

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EdgeReading

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι}
  {X : P.vertices → Point} {h : P.vertices → ℝ} {f : Profile} {U : ℝ}

namespace Polygon

variable {F G : P.faces} {w : P.dual.Walk F G}
  {a : Fin (w.darts.length + 2) → P.vertices → ℝ} {p q : P.vertices}

theorem Facewise.exists_hinge_marks (ha : Facewise w a) (hw : w.IsTrail) :
    ∃ (M : ∀ i : Fin w.darts.length, SideMark (w.getVert i.val) (a i.castSucc.succ))
      (N : ∀ i : Fin w.darts.length, SideMark (w.getVert (i.val + 1)) (a i.castSucc.succ)),
      (∀ i, (M i).edge = (N i).edge) ∧
      ∀ ⦃i j⦄, i < j → (N i).edge ≠ (M j).edge := by
  have marks (i : Fin w.darts.length) :
      ∃ (M : SideMark (w.getVert i.val) (a i.castSucc.succ))
        (N : SideMark (w.getVert (i.val + 1)) (a i.castSucc.succ)),
        M.edge = (P.dualEdgeEquiv ⟨(w.darts.get i).edge, (w.darts.get i).edge_mem⟩).val ∧
          M.edge = N.edge := by
    have hx := mem_hingeChoices.mp (facewise_iff.mp ha).2.1 i
    rw [List.get_eq_getElem, SimpleGraph.Walk.darts_getElem_eq_getVert] at hx ⊢
    exact SideMark.exists_at_hinge _ hx
  choose M N he hs using marks
  refine ⟨M, N, hs, ?_⟩
  intro i j hij
  have hd : w.darts.Pairwise fun d e => d.edge ≠ e.edge :=
    List.pairwise_map.mp hw.edges_nodup
  rw [← hs i, he i, he j]
  exact fun h => hd.rel_get_of_lt hij
    (congrArg Subtype.val (P.dualEdgeEquiv.injective (Subtype.ext h)))

theorem Facewise.exists_step_readings (ha : Facewise w a) (hw : w.IsPath)
    (hp : a 0 = P.vertex p) (hq : a (Fin.last (w.darts.length + 1)) = P.vertex q)
    (hX : P.LegalPlacement X) (hh : EdgeAdmissible X h) (hf : IsReading f)
    (hc : SideComparison f U) :
    ∃ r : Fin (w.darts.length + 2) → ℝ,
      (∀ i v, a i = P.vertex v → r i = h v) ∧
      ∀ i : Fin (w.darts.length + 1), r i.succ - r i.castSucc ≤
        U * dist (P.develop X (a i.castSucc)) (P.develop X (a i.succ)) := by
  obtain ⟨M, N, hs, hne⟩ := ha.exists_hinge_marks hw.isTrail
  let r := withEndpoints (h p) (fun j => (M j).exit X h f) (h q)
  have hr₀ : r 0 = h p := withEndpoints_zero ..
  have hr₁ : r (Fin.last (w.darts.length + 1)) = h q := withEndpoints_last ..
  have hr (j : Fin w.darts.length) : r j.castSucc.succ = (M j).exit X h f :=
    withEndpoints_castSucc_succ ..
  have hentry (j : Fin w.darts.length) : (N j).entry X h f ≤ r j.castSucc.succ := by
    rw [hr j]
    exact (M j).entry_le_exit (N j) hX hh hf
      (w.adj_getVert_succ (w.length_darts ▸ j.isLt)).ne (hs j)
  refine ⟨r, ?_, ?_⟩
  · intro i v hv
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · rw [hr₀, P.vertex_injective (hp.symm.trans hv)]
    obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · exact (hr k).trans ((M k).readings_vertex hX.nondegenerate hh hf hv).2
    · rw [Fin.succ_last] at hv ⊢
      rw [hr₁, P.vertex_injective (hq.symm.trans hv)]
  intro i
  have hin : (a i.castSucc = P.vertex p ∧ r i.castSucc = h p) ∨
      ∃ B : SideMark (w.getVert i.val) (a i.castSucc), B.entry X h f ≤ r i.castSucc ∧
        ∃ j, i = j.succ ∧ B.edge = (N j).edge := by
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · exact Or.inl ⟨hp, hr₀⟩
    · rw [Fin.castSucc_succ]
      exact Or.inr ⟨N j, hentry j, j, rfl, rfl⟩
  obtain ⟨hx, hy⟩ := ha i
  obtain ⟨k, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · rw [hr k]
    rcases hin with ⟨ha₀, hr'⟩ | ⟨B, hb, j, hj, he⟩
    · rw [ha₀, hr', develop_vertex]
      exact (M k).exit_sub_label_le hX.nondegenerate hh hf hc (ha₀ ▸ hx)
    · refine (sub_le_sub_left hb _).trans (B.exit_sub_entry_le (M k) hX.nondegenerate hh hf hc ?_)
      rw [he]
      exact hne (Fin.succ_le_castSucc_iff.mp hj.ge)
  · rw [Fin.succ_last, hq] at hy
    rw [Fin.succ_last, hr₁, hq, develop_vertex]
    rcases hin with ⟨ha₀, hr'⟩ | ⟨B, hb, _⟩
    ·
      rw [ha₀, hr', develop_vertex]
      exact hh.sub_le_of_mem_face hX.nondegenerate hf hc (ha₀ ▸ hx) hy
    · exact (sub_le_sub_left hb _).trans (B.label_sub_entry_le hX.nondegenerate hh hf hc hy)

theorem EdgeAdmissible.sub_le_mul_developedLength (hh : EdgeAdmissible X h)
    (hX : P.LegalPlacement X) (hf : IsReading f) (hc : SideComparison f U)
    (hw : w.IsPath) (ha : Facewise w a) (hp : a 0 = P.vertex p)
    (hq : a (Fin.last (w.darts.length + 1)) = P.vertex q) :
    h q - h p ≤ U * developedLength X a := by
  obtain ⟨r, hv, hr⟩ := ha.exists_step_readings hw hp hq hX hh hf hc
  rw [← hv _ _ hq, ← hv _ _ hp, ← sum_succ_sub_castSucc, developedLength, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hr i

theorem EdgeAdmissible.sub_le_mul_intrinsicDist (hh : EdgeAdmissible X h)
    (hX : P.LegalPlacement X) (hf : IsReading f) (hc : SideComparison f U)
    (p q : P.vertices) :
    h q - h p ≤ U * intrinsicDist X (P.vertex p) (P.vertex q) := by
  obtain ⟨_, _, _, _, hw, ha, hp, hq, hlen⟩ :=
    exists_minimizing_facewise X (vertex_mem_realization p) (vertex_mem_realization q)
  rw [← hlen]
  exact hh.sub_le_mul_developedLength hX hf hc hw ha hp hq

theorem LegalPlacement.graphDist_le_of_sideComparison (hX : P.LegalPlacement X)
    (hf : IsReading f) (hc : SideComparison f U) (p q : P.vertices) :
    graphDist X p q ≤ U * intrinsicDist X (P.vertex p) (P.vertex q) :=
  graphDist_le_iff_labels.mpr fun _ hh => hh.sub_le_mul_intrinsicDist hX hf hc p q

end Polygon

open Polygon

theorem IsReconstructedReading.graphDist_le {P₀ : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hg : IsReconstructedReading P₀ g) (hP : 0 ≤ P₀) (hX : P.LegalPlacement X)
    (p q : P.vertices) :
    graphDist X p q ≤ P₀ * intrinsicDist X (P.vertex p) (P.vertex q) :=
  hX.graphDist_le_of_sideComparison hg.isReading (hg.sideComparison hP) p q

end DelaunayDirect.WeakPrice.UnitPolygon
