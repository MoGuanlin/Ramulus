module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyPortion
import Mathlib.Analysis.Convex.StrictConvexBetween

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem vertex_mem_segment_iff (k : C.Vertex) {X Y : ℂ} (hx : X ∈ C.hull) (hy : Y ∈ C.hull) :
    C.vertex k ∈ segment ℝ X Y ↔ C.vertex k = X ∨ C.vertex k = Y := by
  constructor
  · intro hm
    by_contra he
    have hs : Sbtw ℝ X (C.vertex k) Y := ⟨mem_segment_iff_wbtw.mp hm, not_or.mp he⟩
    have hle := max_le (Metric.mem_closedBall.mp (C.hull_subset_closedBall hx))
      (Metric.mem_closedBall.mp (C.hull_subset_closedBall hy))
    exact ((hs.dist_lt_max_dist C.center).trans_le hle).ne (C.dist_vertex_center k)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

theorem vertex_notMem_openSide (k s : C.Vertex) :
    C.vertex k ∉ openSegment ℝ (C.vertex s) (C.vertex (s + 1)) := by
  rw [openSegment_eq_image_lineMap]
  intro hk
  have hs := sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hk, C.side_endpoints_ne s⟩
  exact (not_or.mpr hs.2) ((C.vertex_mem_segment_iff k (C.vertex_mem _) (C.vertex_mem _)).mp
    hs.wbtw.mem_segment)

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} {C : ℝ}

theorem injOn_develop_cell (D : AuxiliaryDevelopment n) (i : Fin (n + 1)) :
    InjOn D.develop (range (D.vertexMap i)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
  rw [D.develop_vertexMap, D.develop_vertexMap] at he
  rw [(D.cell i).vertex_injective he]

theorem existsUnique_contact_vertex (D : AuxiliaryDevelopment n) {Z : ℂ}
    (hz : Z = (D.separator r).L ∨ Z = (D.separator r).U) :
    ∃! v, v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ) ∧
      Z = D.develop v := by
  obtain ⟨v, hv, he⟩ : ∃ v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ),
      Z = D.develop v := by
    rw [D.inter_adjacent]
    rcases hz with hl | hu
    · exact ⟨_, Sym2.mem_mk_left _ _, hl.trans (D.develop_joinLower r).symm⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, hu.trans (D.develop_joinUpper r).symm⟩
  exact ⟨v, ⟨hv, he⟩, fun w hw => D.injOn_develop_cell _ hw.1.1 hv.1 (hw.2.symm.trans he)⟩

structure ShortestCornerJourney (D : AuxiliaryDevelopment n) (i j : Fin (n + 1))
    (p : Fin (n + 2) → ℂ) (x y : D.boundary.Vertex) : Prop extends D.ShortestJourney i j p where
  start_incident : x ∈ range (D.vertexMap i)
  end_incident : y ∈ range (D.vertexMap j)
  start_eq : p i.castSucc = D.develop x
  end_eq : p j.succ = D.develop y

theorem exists_shortestCorner_split_of_endpoint (D : AuxiliaryDevelopment n)
    (hp : p ∈ D.fullJourneys)
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v ∧
      ∃ q s, D.ShortestCornerJourney 0 r.castSucc q D.boundary.source v ∧
        D.ShortestCornerJourney r.succ (Fin.last n) s v D.boundary.target ∧
        journeyLength 0 r.castSucc q + journeyLength r.succ (Fin.last n) s ≤
          journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, hmem, he, q, s, hq, hs, h₀, h₁, h₂, h₃, hle⟩ :=
    D.exists_shortest_split_of_endpoint hp hv
  have hi : v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ) := by
    rw [D.inter_adjacent]
    exact hmem
  exact ⟨v, hmem, he, q, s,
    ⟨hq, ⟨_, D.vertexMap_source⟩, hi.1, h₀.trans D.develop_source.symm, h₁⟩,
    ⟨hs, hi.2, ⟨_, D.vertexMap_target⟩, h₂, h₃.trans D.develop_target.symm⟩, hle⟩

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y)
include h

theorem split_of_endpoint (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, D.ShortestCornerJourney i r.castSucc p x v ∧
      D.ShortestCornerJourney r.succ j p v y ∧
      journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p := by
  obtain ⟨v, ⟨hm, he⟩, _⟩ := D.existsUnique_contact_vertex hv
  have hl := h.toShortestJourney.restrict le_rfl hi (r.castSucc_le_succ.trans hj)
  have hr := h.toShortestJourney.restrict (hi.trans r.castSucc_le_succ) hj le_rfl
  exact ⟨v, D.mem_joiningSide_of_mem_ranges r.castSucc_lt_succ hm.1 hm.2,
    ⟨hl, h.start_incident, hm.1, h.start_eq, he⟩,
    ⟨hr, hm.2, h.end_incident, he, h.end_eq⟩, journeyLength_split hi hj p⟩

theorem d_H_le_of_interiorMarks
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p →
        D.boundary.d_H D.develop u v ≤ C * journeyLength k l p) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  suffices aux : ∀ m : ℕ, ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → l.val - k.val = m →
      ∀ ⦃u v : D.boundary.Vertex⦄, D.ShortestCornerJourney k l p u v →
        D.boundary.d_H D.develop u v ≤ C * journeyLength k l p from
    aux _ le_rfl le_rfl rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k l hik hlj hm u v g
    by_cases ho : D.InteriorMarks k l p
    · exact bound hik hlj g ho
    rw [g.toJourney.interiorMarks_iff] at ho
    simp only [not_forall, not_and_or, ne_eq, not_not] at ho
    obtain ⟨r, hk, hl, hv⟩ := ho
    obtain ⟨w, _, gl, gr, he⟩ := g.split_of_endpoint hk hl hv
    have hlt := r.castSucc_lt_succ
    rw [he, mul_add]
    refine (D.boundary.d_H_triangle D.develop u w v).trans (add_le_add ?_ ?_)
    · exact ih _ (show r.castSucc.val - k.val < m by omega)
        hik (hlt.le.trans (hl.trans hlj)) rfl gl
    · exact ih _ (show l.val - r.succ.val < m by omega)
        ((hik.trans hk).trans hlt.le) hlj rfl gr

variable (ho : D.InteriorMarks i j p)
include ho

theorem piece_pos_of_lt (hlt : i < j) (hk : k ∈ Icc i j) :
    0 < dist (p k.castSucc) (p k.succ) := by
  rcases hk.1.eq_or_lt with rfl | hi
  · obtain ⟨a, ha⟩ := h.start_incident
    have he := h.start_eq
    rw [← ha, D.develop_vertexMap] at he
    refine dist_pos.mpr fun hz => ?_
    have hm := ho.mem_open_exit le_rfl hlt
    rw [← hz, he] at hm
    exact (D.cell i).vertex_notMem_openSide _ _ hm
  rcases hk.2.eq_or_lt with rfl | hj
  · obtain ⟨b, hb⟩ := h.end_incident
    have he := h.end_eq
    rw [← hb, D.develop_vertexMap] at he
    refine dist_pos.mpr fun hz => ?_
    have hm := ho.mem_open_entry hlt le_rfl
    rw [hz, he] at hm
    exact (D.cell k).vertex_notMem_openSide _ _ hm
  exact ho.piece_pos hi hj

theorem endpoints_eq_iff : p i.castSucc = p j.succ ↔ i = j ∧ x = y := by
  constructor
  · intro he
    rcases h.le.eq_or_lt with rfl | hlt
    · exact ⟨rfl, D.injOn_develop_cell i h.start_incident h.end_incident
        (h.start_eq.symm.trans (he.trans h.end_eq))⟩
    have hz := (h.toShortestJourney.journeyLength_eq_dist ho).trans (dist_eq_zero.mpr he)
    have hi : i ∈ Icc i j := ⟨le_rfl, h.le⟩
    exact (dist_pos.mp (h.piece_pos_of_lt ho hlt hi) (journeyLength_eq_zero_iff.mp hz i hi)).elim
  · rintro ⟨rfl, rfl⟩
    exact h.start_eq.trans h.end_eq.symm

theorem piece_pos (hne : p i.castSucc ≠ p j.succ) (hk : k ∈ Icc i j) :
    0 < dist (p k.castSucc) (p k.succ) := by
  rcases h.le.eq_or_lt with rfl | hlt
  · obtain rfl := hk.1.antisymm hk.2
    exact dist_pos.mpr hne
  exact h.piece_pos_of_lt ho hlt hk

theorem strictMonoOn_journeyFraction (hne : p i.castSucc ≠ p j.succ) :
    StrictMonoOn (journeyFraction i j p) (Icc i.castSucc j.succ) := by
  intro a ha b hb hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨k, rfl⟩ | rfl
  · have hkb := Fin.castSucc_lt_iff_succ_le.mp hab
    have hj := hkb.trans hb.2
    have hk : k ∈ Icc i j :=
      ⟨Fin.castSucc_le_castSucc_iff.mp ha.1, Fin.succ_le_succ_iff.mp hj⟩
    have hstep := (h.toShortestJourney.journeyFraction_lt_iff ho ha.1
      k.castSucc_le_succ hj).mpr (dist_pos.mp (h.piece_pos ho hne hk))
    exact hstep.trans_le (h.toShortestJourney.monotoneOn_journeyFraction ho
      ⟨ha.1.trans k.castSucc_le_succ, hj⟩ hb hkb)
  · exact (hab.not_ge b.le_last).elim

theorem journeyFraction_mem_Ioo (hne : p i.castSucc ≠ p j.succ)
    {a : Fin (n + 2)} (ha : a ∈ Ioo i.castSucc j.succ) :
    journeyFraction i j p a ∈ Ioo (0 : ℝ) 1 := by
  have hs := h.strictMonoOn_journeyFraction ho hne
  have hab := (Fin.castSucc_lt_succ_iff.mpr h.le).le
  have hl := hs (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ha) ha.1
  have hr := hs (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr hab) ha.2
  simpa only [journeyFraction, dist_self, zero_div, div_self (dist_pos.mpr hne).ne', mem_Ioo]
    using And.intro hl hr

omit ho in
theorem d_H_le_of_nonconstant_portions
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p → p k.castSucc ≠ p l.succ →
        D.boundary.d_H D.develop u v ≤ C * dist (p k.castSucc) (p l.succ)) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  apply h.d_H_le_of_interiorMarks
  intro k l hik hlj u v g hm
  rw [g.toShortestJourney.journeyLength_eq_dist hm]
  by_cases he : p k.castSucc = p l.succ
  · rw [((g.endpoints_eq_iff hm).mp he).2, D.boundary.d_H_self, he, dist_self, mul_zero]
  exact bound hik hlj g hm he

end ShortestCornerJourney

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
