module

public import DelaunayChains.MeshLimit.EdgeLimits
public import DelaunayChains.MeshLimit.MeshEdges

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped InnerProductSpace Topology

variable {X Y a b c d p : Pt}

theorem mem_frame_of_support (hp : p ∈ frameBox) (hd : ‖d‖ = 1)
    (hmax : ∀ q ∈ frameBox, ⟪d, q⟫_ℝ ≤ ⟪d, p⟫_ℝ) : p ∈ frame := by
  refine ⟨hp, ?_⟩
  by_contra hn
  have near (i : Fin 2) (hi : p i ∈ Icc (-10) 10) (hne : |p i| ≠ 10) :
      {q : Pt | q i ∈ Icc (-10) 10} ∈ 𝓝 p := by
    have hs := abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hi) hne)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt
      (Icc_mem_nhds hs.1 hs.2)
  have hbox : frameBox ∈ 𝓝 p :=
    inter_mem (near 0 hp.1 (fun h => hn (.inl h))) (near 1 hp.2 (fun h => hn (.inr h)))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hbox
  have hq : r • d + p ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hr.le, hd, mul_one]
  have h := hmax _ (hball hq)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd, one_pow,
    mul_one] at h
  exact (lt_add_of_pos_left _ hr).not_ge h

theorem MeshData.segment_subset_frame_of_support (D : MeshData) (hX : X ∈ D.K)
    (hY : Y ∈ D.K) (hd : ‖d‖ = 1) (heq : ⟪d, Y⟫_ℝ = ⟪d, X⟫_ℝ)
    (hs : ∀ V ∈ D.K, ⟪d, V⟫_ℝ ≤ ⟪d, X⟫_ℝ) : segment ℝ X Y ⊆ frame := by
  have hbox : frameBox ⊆ {V | ⟪d, V⟫_ℝ ≤ ⟪d, X⟫_ℝ} := by
    rw [← convexHull_frameCorners]
    refine convexHull_min ?_ (convex_halfSpace_le (innerₗ Pt d).isLinear _)
    exact fun V hV => hs V (D.boundary (.inl (.inr (frameCorners_subset_frame hV))))
  intro p hp
  have he : ⟪d, p⟫_ℝ = ⟪d, X⟫_ℝ :=
    (convex_hyperplane (innerₗ Pt d).isLinear _).segment_subset rfl heq hp
  exact mem_frame_of_support (convex_frameBox.segment_subset (D.in_box hX) (D.in_box hY) hp)
    hd fun _ hq => (hbox hq).trans_eq he.symm

def ProperCrossing (a b c d : Pt) : Prop :=
  chordSide a b c * chordSide a b d < 0 ∧ chordSide c d a * chordSide c d b < 0

theorem chordSide_mul_neg_iff (hab : a ≠ b) (hcd : c ≠ d) :
    chordSide a b c * chordSide a b d < 0 ↔
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ ∃ p ∈ openSegment ℝ c d, p ∈ line[ℝ, a, b] := by
  have hz : (∃ p ∈ openSegment ℝ c d, p ∈ line[ℝ, a, b]) ↔
      (0 : ℝ) ∈ openSegment ℝ (chordSide a b c) (chordSide a b d) := by
    rw [← image_openSegment]
    simp only [mem_image, chordSide_eq_zero_iff hab]
  rw [hz]
  constructor
  · intro h
    refine ⟨fun e => left_ne_zero_of_mul h.ne ((chordSide_eq_zero_iff hab).mpr ?_), ?_⟩
    · rw [e]
      exact left_mem_affineSpan_pair ..
    rcases mul_neg_iff.mp h with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [openSegment_symm]
      exact Ioo_subset_openSegment ⟨hd, hc⟩
    · exact Ioo_subset_openSegment ⟨hc, hd⟩
  · rintro ⟨hne, h⟩
    rcases lt_trichotomy (chordSide a b c) (chordSide a b d) with hl | he | hl
    · exact (openSegment_subset_Ioo hl h).elim mul_neg_of_neg_of_pos
    · rw [he, openSegment_same, mem_singleton_iff] at h
      exact (hne.symm (affineSpan_pair_eq_of_mem_of_mem_of_ne
        ((chordSide_eq_zero_iff hab).mp (he.trans h.symm))
        ((chordSide_eq_zero_iff hab).mp h.symm) hcd)).elim
    · rw [openSegment_symm] at h
      exact (openSegment_subset_Ioo hl h).elim fun hd hc => mul_neg_of_pos_of_neg hc hd

theorem properCrossing_iff (hab : a ≠ b) (hcd : c ≠ d) :
    ProperCrossing a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] := by
  have onLine {u v q : Pt} (hq : q ∈ openSegment ℝ u v) : q ∈ line[ℝ, u, v] :=
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hq)).mem_affineSpan
  rw [ProperCrossing, chordSide_mul_neg_iff hab hcd, chordSide_mul_neg_iff hcd hab]
  constructor
  · rintro ⟨⟨hne, q, hq, hq'⟩, _, p, hp, hp'⟩
    have he : p = q := by
      by_contra hpq
      exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (onLine hp) hq' hpq).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hp' (onLine hq) hpq))
    exact ⟨⟨p, hp, he.symm ▸ hq⟩, hne⟩
  · rintro ⟨⟨p, hp, hq⟩, hne⟩
    exact ⟨⟨hne, p, hq, onLine hp⟩, hne.symm, p, hp, onLine hq⟩

section Perturbation

variable {ι : Type*} {l : Filter ι} {u v w z : ι → Pt}

theorem tendsto_chordSide (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hw : Tendsto w l (𝓝 c)) :
    Tendsto (fun i => chordSide (u i) (v i) (w i)) l (𝓝 (chordSide a b c)) := by
  have coord {f : ι → Pt} {q : Pt} (hf : Tendsto f l (𝓝 q)) (k : Fin 2) :
      Tendsto (fun i => f i k) l (𝓝 (q k)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).continuousAt.tendsto.comp hf
  exact (((coord hv 0).sub (coord hu 0)).mul ((coord hw 1).sub (coord hu 1))).sub
    (((coord hv 1).sub (coord hu 1)).mul ((coord hw 0).sub (coord hu 0)))

theorem ProperCrossing.eventually (h : ProperCrossing a b c d)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hw : Tendsto w l (𝓝 c)) (hz : Tendsto z l (𝓝 d)) :
    ∀ᶠ i in l, ProperCrossing (u i) (v i) (w i) (z i) :=
  (((tendsto_chordSide hu hv hw).mul (tendsto_chordSide hu hv hz)).eventually_lt_const h.1).and
    (((tendsto_chordSide hw hz hu).mul (tendsto_chordSide hw hz hv)).eventually_lt_const h.2)

end Perturbation

theorem ProperCrossing.exists_listed (h : ProperCrossing a b c d) {L : ℕ → Pt × Pt}
    (hc : (c, d) ∈ closure (range L)) : ∃ j, ProperCrossing a b (L j).1 (L j).2 := by
  have he : ∀ᶠ e : Pt × Pt in 𝓝 (c, d), ProperCrossing a b e.1 e.2 :=
    h.eventually tendsto_const_nhds tendsto_const_nhds continuousAt_fst continuousAt_snd
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually he).exists
  exact ⟨j, hj⟩

theorem adj_not_properCrossing {S : Finset Pt} (A : DelaunayTriangulation S)
    {u v w z : S} (he : A.graph.Adj u v) (hf : A.graph.Adj w z) :
    ¬ProperCrossing u.val v.val w.val z.val := by
  intro h
  obtain ⟨⟨p, hp, hq⟩, hne⟩ := (properCrossing_iff (Subtype.coe_ne_coe.mpr he.1)
    (Subtype.coe_ne_coe.mpr hf.1)).mp h
  have heq := adj_eq_of_meet A he hf hp hq
  rw [Sym2.eq_iff, ← pair_eq_pair_iff] at heq
  exact hne (congrArg (affineSpan ℝ) heq)

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D) {m : ℕ → ℕ}
  (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (he : ∀ n, (M.triangulation C (m n)).graph.Adj (u n) (v n))
  (hu : Tendsto (fun n => (u n).val) atTop (𝓝 X))
  (hv : Tendsto (fun n => (v n).val) atTop (𝓝 Y))

include hm he hu hv

theorem edge_limit_not_properCrossing (hc : (a, b) ∈ closure (range D.chord)) :
    ¬ProperCrossing X Y a b := by
  intro h
  obtain ⟨j, hj⟩ := h.exists_listed hc
  have ht := hj.eventually hu hv tendsto_const_nhds tendsto_const_nhds
  obtain ⟨n, hn, hcross⟩ := ((hm.eventually_ge_atTop j).and ht).exists
  exact adj_not_properCrossing _ (he n) (M.chord_adj C hn) hcross

theorem edge_limit_line_eq_of_meet (hne : X ≠ Y) (hab : a ≠ b)
    (hc : (a, b) ∈ closure (range D.chord)) (hp : p ∈ openSegment ℝ X Y)
    (hq : p ∈ openSegment ℝ a b) : line[ℝ, X, Y] = line[ℝ, a, b] := by
  by_contra hl
  exact M.edge_limit_not_properCrossing C hm he hu hv hc
    ((properCrossing_iff hne hab).mpr ⟨⟨p, hp, hq⟩, hl⟩)

theorem edge_limit_frame_or_swept (hne : X ≠ Y) :
    X ∈ D.K ∧ Y ∈ D.K ∧
      (segment ℝ X Y ⊆ frame ∨
        openSegment ℝ X Y ⊆ frameBox \ D.K ∧
          ∀ ⦃A B P : Pt⦄, A ≠ B → (A, B) ∈ closure (range D.chord) →
            P ∈ openSegment ℝ X Y → P ∈ openSegment ℝ A B →
              line[ℝ, X, Y] = line[ℝ, A, B]) := by
  obtain ⟨hX, hY, h⟩ := M.edge_limit (M.triangulation C) hm he hu hv hne
  refine ⟨hX, hY, ?_⟩
  rcases h with ⟨O, hx, hy, hempty⟩ | ⟨d, hd, heq, hs⟩
  · exact .inr ⟨D.openSegment_subset_of_empty_disk hX hY hne hx hy hempty,
      fun _ _ _ => M.edge_limit_line_eq_of_meet C hm he hu hv hne⟩
  · exact .inl (D.segment_subset_frame_of_support hX hY hd heq hs)

end FiniteMesh

end DelaunayChains.MeshLimit
