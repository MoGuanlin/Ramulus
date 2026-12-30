module

public import DelaunayDirect.WeakPrice.Bridge.FanAngles

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

namespace Polygon

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {P : Polygon ι}
    {L : Sym2 ι → ℝ} {K : Sym2 κ → ℝ} {X : P.vertices → Point}

theorem mem_relabel_triple (P : Polygon ι) (e : ι ↪ κ) (a b c : ι) :
    {e a, e b, e c} ∈ (P.relabel e).faces ↔ {a, b, c} ∈ P.faces := by
  simpa only [Finset.map_insert, Finset.map_singleton] using P.mem_relabel_faces e {a, b, c}

def relabelPlacement (e : ι ↪ κ) (X : P.vertices → Point) : (P.relabel e).vertices → Point :=
  X ∘ (P.relabelVertex e).symm

@[simp] theorem relabelPlacement_apply (e : ι ↪ κ) (v : P.vertices) :
    relabelPlacement e X (P.relabelVertex e v) = X v :=
  congrArg X ((P.relabelVertex e).symm_apply_apply v)

theorem RealizesLengths.relabel (hX : P.RealizesLengths L X) (e : ι ↪ κ)
    (hw : ∀ p, K (p.map e) = L p) :
    (P.relabel e).RealizesLengths K (relabelPlacement e X) := by
  intro u v
  obtain ⟨u, rfl⟩ := (P.relabelVertex e).surjective u
  obtain ⟨v, rfl⟩ := (P.relabelVertex e).surjective v
  simp only [relabelVertex_val, mem_relabel_edges, relabelPlacement_apply]
  exact fun he => (hX u v he).trans (hw s(u.val, v.val)).symm

theorem OppositeTips.relabel (ho : P.OppositeTips X) (e : ι ↪ κ) :
    (P.relabel e).OppositeTips (relabelPlacement e X) := by
  intro u v w z
  obtain ⟨u, rfl⟩ := (P.relabelVertex e).surjective u
  obtain ⟨v, rfl⟩ := (P.relabelVertex e).surjective v
  obtain ⟨w, rfl⟩ := (P.relabelVertex e).surjective w
  obtain ⟨z, rfl⟩ := (P.relabelVertex e).surjective z
  simp only [relabelVertex_val, mem_relabel_triple, ne_eq, Equiv.apply_eq_iff_eq,
    relabelPlacement_apply]
  exact ho u v w z

variable {Y : P.vertices → Point}

private theorem agree_across_hinge (hX : P.RealizesLengths L X) (hY : P.RealizesLengths L Y)
    (hnd : P.Nondegenerate X) (hoX : P.OppositeTips X) (hoY : P.OppositeTips Y)
    {f g : P.faces} (hfg : P.dual.Adj f g)
    (hf : ∀ t : P.vertices, t.val ∈ f.val → X t = Y t) :
    ∀ t : P.vertices, t.val ∈ g.val → X t = Y t := by
  obtain ⟨u, v, w, z, _, hw, hz, hne⟩ := exists_adjacent_triples hfg
  have hw' : {u.val, v.val, w.val} ∈ P.faces := hw ▸ f.property
  have hz' : {u.val, v.val, z.val} ∈ P.faces := hz ▸ g.property
  have hu := hf u (by rw [hw]; simp)
  have hv := hf v (by rw [hw]; simp)
  have he := hf w (by rw [hw]; simp)
  have hL := hX.validLengths hnd
  obtain ⟨huv, huz, hvz⟩ := edges_of_face hz'
  obtain ⟨hlo, hhi⟩ := hL.bounds hz'
  rw [← hX u v huv] at hlo hhi
  have ht := existsUnique_tip_opposite (nondegenerate_iff.mp hnd u v w hw')
    (hL.pos _ huz) (hL.pos _ hvz) hlo hhi
  have he' : X z = Y z := by
    apply ht.unique ⟨hX u z huz, hX v z hvz, hoX u v w z hw' hz' hne⟩
    rw [hu, hv, he]
    exact ⟨hY u z huz, hY v z hvz, hoY u v w z hw' hz' hne⟩
  intro t ht
  simp only [hz, Finset.mem_insert, Finset.mem_singleton, Subtype.val_inj] at ht
  rcases ht with rfl | rfl | rfl
  · exact hu
  · exact hv
  · exact he'

theorem RealizesLengths.eq_of_face (hX : P.RealizesLengths L X) (hY : P.RealizesLengths L Y)
    (hnd : P.Nondegenerate X) (hoX : P.OppositeTips X) (hoY : P.OppositeTips Y)
    {f : Finset ι} (hf : f ∈ P.faces) (he : ∀ t : P.vertices, t.val ∈ f → X t = Y t) :
    X = Y := by
  let agree (g : P.faces) := ∀ t : P.vertices, t.val ∈ g.val → X t = Y t
  have along {g k : P.faces} (p : P.dual.Walk g k) : agree g → agree k := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hg => ih (agree_across_hinge hX hY hnd hoX hoY h hg)
  funext v
  obtain ⟨g, hg, hv⟩ := mem_vertices.mp v.property
  obtain ⟨p⟩ := P.dual_connected ⟨f, hf⟩ ⟨g, hg⟩
  exact along p he v hv

end Polygon

namespace FanCap.Base

variable {b : ℕ} {ι : Type} [DecidableEq ι] {F : FanCap b} {G : WeightedGraph ι}
    {B : F.Base G} {P : Polygon ι} {i : Fin (F.J - 1)} {Q : Polygon (F.WithFan ι)}

theorem IsFanSuffix.faces_subset (H : B.IsFanSuffix P i Q) (h : s(B.u, B.v) ∈ P.boundary) :
    Q.faces ⊆ (B.fanPolygon h).faces := by
  rw [H.faces, B.fanPolygon_faces h]
  exact Finset.union_subset_union (Finset.image_subset_image (Finset.subset_univ _))
    Finset.Subset.rfl

def IsFanSuffix.oldVertex (H : B.IsFanSuffix P i Q) : P.vertices ↪ Q.vertices where
  toFun v := ⟨Sum.inl v.val, by
    rw [H.vertices]
    exact Finset.mem_union_right _ ((F.inl_mem_oldPolygon_vertices P _).mpr v.property)⟩
  inj' := fun _ _ he =>
    Subtype.ext (Sum.inl.inj (congrArg (fun v : Q.vertices => v.val) he))

@[simp] theorem IsFanSuffix.oldVertex_val (H : B.IsFanSuffix P i Q) (v : P.vertices) :
    (H.oldVertex v).val = Sum.inl v.val := rfl

variable (B) (h : s(B.u, B.v) ∈ P.boundary) {X : P.vertices → Point}

def fanOldVertex : P.vertices ↪ (B.fanPolygon h).vertices :=
  (B.fanPolygon_isFanSuffix h).oldVertex

@[simp] theorem fanOldVertex_val (v : P.vertices) :
    (B.fanOldVertex h v).val = Sum.inl v.val := rfl

include h in
theorem exists_fanSuffix_extension (hX : P.RealizesLengths G.weight X)
    (hnd : P.Nondegenerate X) (ho : P.OppositeTips X) (i : Fin (F.J - 1)) :
    ∃ (Q : Polygon (F.WithFan ι)) (H : B.IsFanSuffix P i Q) (Y : Q.vertices → Point),
      Q.RealizesLengths B.attach.weight Y ∧ Q.Nondegenerate Y ∧ Q.OppositeTips Y ∧
      ∀ v, Y (H.oldVertex v) = X v := by
  have hL := B.fanPolygon_validLengths h (hX.validLengths hnd)
  induction i using (Finite.wellFounded_of_trans_of_irrefl
      (α := Fin (F.J - 1)) (· > ·)).induction with
  | h i ih =>
    rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
    · obtain ⟨Q, H, Y, hY, _, hoY, he⟩ := ih j (show i < j by omega)
      have H' := H.step hij
      obtain ⟨Z, hZ, hnZ, hoZ, heZ⟩ := Polygon.exists_attach_placement H.exposed
        (H.fresh (show i < j by omega)) (hL.mono (H'.faces_subset h)) hY hoY
      exact ⟨_, H', Z, hZ, hnZ, hoZ, fun v => (heZ (H.oldVertex v)).trans (he v)⟩
    · have H := B.firstEar_isFanSuffix h
      obtain ⟨Y, hY, hnY, hoY, he⟩ := Polygon.exists_attach_placement
        (B.base_mem_oldPolygon_boundary h) (F.inr_notMem_oldPolygon_vertices P F.lastRimIndex)
        (hL.mono (H.faces_subset h)) (hX.relabel Function.Embedding.inl B.weight_map_inl)
        (ho.relabel Function.Embedding.inl)
      refine ⟨_, H, Y, hY, hnY, hoY, fun v => ?_⟩
      exact (he (P.relabelVertex Function.Embedding.inl v)).trans
        (Polygon.relabelPlacement_apply _ _)

theorem exists_fanPolygon_extension (hX : P.RealizesLengths G.weight X)
    (hnd : P.Nondegenerate X) (ho : P.OppositeTips X) :
    ∃ Y : (B.fanPolygon h).vertices → Point,
      (B.fanPolygon h).RealizesLengths B.attach.weight Y ∧
      (B.fanPolygon h).Nondegenerate Y ∧ (B.fanPolygon h).OppositeTips Y ∧
      ∀ v, Y (B.fanOldVertex h v) = X v := by
  obtain ⟨Q, H, Y, hY, hnY, hoY, he⟩ := B.exists_fanSuffix_extension h hX hnd ho F.firstRimIndex
  have hQ : Q = B.fanPolygon h := Polygon.ext (H.faces.trans (B.fanPolygon_isFanSuffix h).faces.symm)
  subst Q
  exact ⟨Y, hY, hnY, hoY, he⟩

theorem existsUnique_fanPolygon_extension (hX : P.RealizesLengths G.weight X)
    (hnd : P.Nondegenerate X) (ho : P.OppositeTips X) :
    ∃! Y : (B.fanPolygon h).vertices → Point,
      (B.fanPolygon h).RealizesLengths B.attach.weight Y ∧
      (B.fanPolygon h).Nondegenerate Y ∧ (B.fanPolygon h).OppositeTips Y ∧
      ∀ v, Y (B.fanOldVertex h v) = X v := by
  obtain ⟨Y, hY, hnY, hoY, heY⟩ := B.exists_fanPolygon_extension h hX hnd ho
  refine ⟨Y, ⟨hY, hnY, hoY, heY⟩, ?_⟩
  rintro Z ⟨hZ, hnZ, hoZ, heZ⟩
  obtain ⟨f, ⟨hf, _⟩, _⟩ := Polygon.incident_boundary h
  apply hZ.eq_of_face hY hnZ hoZ hoY ((B.map_mem_fanPolygon_faces_iff h f).mpr hf)
  intro t ht
  obtain ⟨x, hx, he⟩ := Finset.mem_map.mp ht
  let v : P.vertices := ⟨x, Polygon.mem_vertices.mpr ⟨_, hf, hx⟩⟩
  rw [← show B.fanOldVertex h v = t from Subtype.ext he, heZ, heY]

end FanCap.Base

end DelaunayDirect.WeakPrice.UnitPolygon
