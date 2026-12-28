module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonTrianglePlacement

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Geometry

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {L : Sym2 ι → ℝ}
  {X : P.vertices → Point} {a b c d : ι} {f : Finset ι}

structure ValidLengths (P : Polygon ι) (L : Sym2 ι → ℝ) : Prop where
  pos : ∀ e ∈ P.edges, 0 < L e
  triangle : ∀ a b c, {a, b, c} ∈ P.faces → L s(a, b) < L s(a, c) + L s(b, c)

def RealizesLengths (P : Polygon ι) (L : Sym2 ι → ℝ) (X : P.vertices → Point) : Prop :=
  ∀ u v : P.vertices, s(u.val, v.val) ∈ P.edges → dist (X u) (X v) = L s(u.val, v.val)

def OppositeTips (P : Polygon ι) (X : P.vertices → Point) : Prop :=
  ∀ u v w z : P.vertices, {u.val, v.val, w.val} ∈ P.faces →
    {u.val, v.val, z.val} ∈ P.faces → w ≠ z →
      side (X u) (X v) (X w) * side (X u) (X v) (X z) < 0

theorem vertices_of_face (hf : {a, b, c} ∈ P.faces) :
    a ∈ P.vertices ∧ b ∈ P.vertices ∧ c ∈ P.vertices :=
  ⟨mem_vertices.mpr ⟨_, hf, by simp⟩, mem_vertices.mpr ⟨_, hf, by simp⟩,
    mem_vertices.mpr ⟨_, hf, by simp⟩⟩

theorem edges_of_face (hf : {a, b, c} ∈ P.faces) :
    s(a, b) ∈ P.edges ∧ s(a, c) ∈ P.edges ∧ s(b, c) ∈ P.edges := by
  obtain ⟨hab, hac, hbc⟩ := Finset.card_triple_eq_three_iff.mp (card_face hf)
  have hs : faceSides {a, b, c} ⊆ P.edges := Finset.subset_biUnion_of_mem faceSides hf
  rw [faceSides_triple hab hac hbc] at hs
  exact ⟨hs (by simp), hs (by simp), hs (by simp)⟩

theorem ValidLengths.mono {Q : Polygon ι} (hL : P.ValidLengths L) (h : Q.faces ⊆ P.faces) :
    Q.ValidLengths L where
  pos e he := hL.pos e (Finset.biUnion_subset_biUnion_of_subset_left faceSides h he)
  triangle i j k hf := hL.triangle i j k (h hf)

theorem ValidLengths.bounds (hL : P.ValidLengths L) (hf : {a, b, c} ∈ P.faces) :
    |L s(a, c) - L s(b, c)| < L s(a, b) ∧ L s(a, b) < L s(a, c) + L s(b, c) := by
  have hac := hL.triangle a c b (by rwa [Finset.pair_comm c b])
  have hbc := hL.triangle b c a (by rwa [Finset.pair_comm c a, Finset.insert_comm b a])
  rw [Sym2.eq_swap (a := c) (b := b)] at hac
  rw [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := c) (b := a)] at hbc
  refine ⟨abs_lt.mpr ⟨?_, sub_lt_iff_lt_add.mpr hac⟩, hL.triangle a b c hf⟩
  rwa [neg_lt, neg_sub, sub_lt_iff_lt_add]

theorem RealizesLengths.nondegenerate (hX : P.RealizesLengths L X) (hL : P.ValidLengths L) :
    P.Nondegenerate X := by
  apply nondegenerate_iff_triangle_bounds.mpr
  intro u v w hf
  obtain ⟨huv, huw, hvw⟩ := edges_of_face hf
  rw [hX u v huv, hX u w huw, hX v w hvw]
  exact hL.bounds hf

theorem RealizesLengths.validLengths (hX : P.RealizesLengths L X) (hnd : P.Nondegenerate X) :
    P.ValidLengths L where
  pos := by
    rintro ⟨a, b⟩ he
    obtain ⟨_, ha, hb⟩ := edge_vertices he
    exact lt_of_lt_of_eq (hnd.edge_pos he) (hX ⟨a, ha⟩ ⟨b, hb⟩ he)
  triangle a b c hf := by
    obtain ⟨ha, hb, hc⟩ := vertices_of_face hf
    obtain ⟨hab, hac, hbc⟩ := edges_of_face hf
    have h := (nondegenerate_iff_triangle_bounds.mp hnd ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hf).2
    rwa [hX _ _ hab, hX _ _ hac, hX _ _ hbc] at h

theorem exists_tip_of_side (hf : f ∈ P.faces) (he : s(a, b) ∈ faceSides f) :
    ∃ c, f = {a, b, c} := by
  obtain ⟨hab, ha, hb⟩ := mk_mem_faceSides.mp he
  have hs : {a, b} ⊆ f := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨c, _, h⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hs, by rw [Finset.card_pair hab, card_face hf]⟩
  exact ⟨c, by rw [← h, Finset.insert_comm c a, Finset.pair_comm c b]⟩

theorem tip_eq_of_face_eq (hf : {a, b, c} ∈ P.faces)
    (h : ({a, b, c} : Finset ι) = {a, b, d}) : c = d := by
  obtain ⟨_, hac, hbc⟩ := Finset.card_triple_eq_three_iff.mp (card_face hf)
  have hc : c ∈ ({a, b, d} : Finset ι) := by rw [← h]; simp
  simpa [hac.symm, hbc.symm] using hc

theorem incident_of_two_tips (hf : {a, b, c} ∈ P.faces) (hg : {a, b, d} ∈ P.faces)
    (hne : c ≠ d) : P.incident s(a, b) = {{a, b, c}, {a, b, d}} := by
  have hab := (Finset.card_triple_eq_three_iff.mp (card_face hf)).1
  apply incident_of_shared_side (f := ⟨_, hf⟩) (g := ⟨_, hg⟩) (mt (tip_eq_of_face_eq hf) hne)
  simp [mk_mem_faceSides, hab]

theorem hinge_of_two_tips (hf : {a, b, c} ∈ P.faces) (hg : {a, b, d} ∈ P.faces)
    (hne : c ≠ d) : s(a, b) ∈ P.hinges := by
  rw [mem_hinges, incident_of_two_tips hf hg hne, Finset.card_pair (mt (tip_eq_of_face_eq hf) hne)]

theorem exists_adjacent_triples {u v : P.faces} (h : P.dual.Adj u v) :
    ∃ i j k l : P.vertices, (P.dualEdgeEquiv ⟨s(u, v), h⟩).val = s(i.val, j.val) ∧
      u.val = {i.val, j.val, k.val} ∧ v.val = {i.val, j.val, l.val} ∧ k ≠ l := by
  have hs := shared_side_of_dual_adj h
  generalize (P.dualEdgeEquiv ⟨s(u, v), h⟩).val = e at hs ⊢
  obtain ⟨a, b⟩ := e
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp (show s(a, b) ∈ _ by rw [hs]; simp)
  obtain ⟨_, ha, hb⟩ := mk_mem_faceSides.mp hu
  obtain ⟨c, hc⟩ := exists_tip_of_side u.property hu
  obtain ⟨d, hd⟩ := exists_tip_of_side v.property hv
  refine ⟨⟨a, mem_vertices.mpr ⟨_, u.property, ha⟩⟩, ⟨b, mem_vertices.mpr ⟨_, u.property, hb⟩⟩,
    ⟨c, mem_vertices.mpr ⟨_, u.property, by rw [hc]; simp⟩⟩,
    ⟨d, mem_vertices.mpr ⟨_, v.property, by rw [hd]; simp⟩⟩, rfl, hc, hd, ?_⟩
  intro he
  have hcd : c = d := congrArg Subtype.val he
  exact (dual_adj.mp h).1 (by rw [hc, hd, hcd])

theorem OppositeTips.at_hinge (hX : P.OppositeTips X) {e : Sym2 ι} (he : e ∈ P.hinges) :
    ∃ u v w z : P.vertices, e = s(u.val, v.val) ∧ {u.val, v.val, w.val} ∈ P.faces ∧
      {u.val, v.val, z.val} ∈ P.faces ∧ w ≠ z ∧
      side (X u) (X v) (X w) * side (X u) (X v) (X z) < 0 := by
  obtain ⟨⟨⟨f, g⟩, h⟩, hd⟩ := P.dualEdgeEquiv.surjective ⟨e, he⟩
  obtain ⟨u, v, w, z, hs, hf, hg, hne⟩ := exists_adjacent_triples (P.dual.mem_edgeSet.mp h)
  have hw : {u.val, v.val, w.val} ∈ P.faces := hf ▸ f.property
  have hz : {u.val, v.val, z.val} ∈ P.faces := hg ▸ g.property
  exact ⟨u, v, w, z, (congrArg Subtype.val hd).symm.trans hs, hw, hz, hne, hX u v w z hw hz hne⟩

variable {Y : ι → Point}

private def labelDist (Y : ι → Point) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => dist (Y i) (Y j), fun _ _ => dist_comm ..⟩

private def Across (P : Polygon ι) (Y : ι → Point) (a b : ι) : Prop :=
  ∃ c d, {a, b, c} ∈ P.faces ∧ {a, b, d} ∈ P.faces ∧
    side (Y a) (Y b) (Y c) * side (Y a) (Y b) (Y d) < 0

private theorem Across.swap (h : P.Across Y a b) : P.Across Y b a := by
  obtain ⟨c, d, hc, hd, hs⟩ := h
  refine ⟨c, d, by rwa [Finset.insert_comm b a], by rwa [Finset.insert_comm b a], ?_⟩
  rwa [side_swap (Y a) (Y b) (Y c), side_swap (Y a) (Y b) (Y d), neg_mul_neg]

private theorem Across.side_mul_neg (h : P.Across Y a b)
    (hc : {a, b, c} ∈ P.faces) (hd : {a, b, d} ∈ P.faces) (hne : c ≠ d) :
    side (Y a) (Y b) (Y c) * side (Y a) (Y b) (Y d) < 0 := by
  have tips {i : ι} (hi : {a, b, i} ∈ P.faces) : i = c ∨ i = d := by
    have hab := (Finset.card_triple_eq_three_iff.mp (card_face hi)).1
    have hm : {a, b, i} ∈ P.incident s(a, b) :=
      mem_incident.mpr ⟨hi, by simp [mk_mem_faceSides, hab]⟩
    rw [incident_of_two_tips hc hd hne, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.imp (tip_eq_of_face_eq hi) (tip_eq_of_face_eq hi)
  obtain ⟨i, j, hi, hj, hs⟩ := h
  rcases tips hi with rfl | rfl <;> rcases tips hj with rfl | rfl
  · exact ((mul_self_nonneg _).not_gt hs).elim
  · exact hs
  · rwa [mul_comm]
  · exact ((mul_self_nonneg _).not_gt hs).elim

private structure LabelPlacement (P : Polygon ι) (L : Sym2 ι → ℝ) (Y : ι → Point) : Prop where
  dist_eq : ∀ e ∈ P.edges, labelDist Y e = L e
  across : ∀ i j, s(i, j) ∈ P.hinges → P.Across Y i j

private theorem LabelPlacement.realizes (hY : P.LabelPlacement L Y) :
    P.RealizesLengths L (fun v => Y v.val) :=
  fun _ _ he => hY.dist_eq _ he

private theorem LabelPlacement.opposite (hY : P.LabelPlacement L Y) :
    P.OppositeTips (fun v => Y v.val) := by
  intro u v w z hw hz hne
  have ht := Subtype.coe_ne_coe.mpr hne
  exact (hY.across _ _ (hinge_of_two_tips hw hz ht)).side_mul_neg hw hz ht

private theorem LabelPlacement.attach (hY : P.LabelPlacement L Y)
    (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices) (hd : {a, b, d} ∈ P.faces)
    {C : Point} (haC : dist (Y a) C = L s(a, c)) (hbC : dist (Y b) C = L s(b, c))
    (hs : side (Y a) (Y b) (Y d) * side (Y a) (Y b) C < 0) :
    (P.attach hab hc).LabelPlacement L (Function.update Y c C) := by
  have old {i : ι} (hi : i ∈ P.vertices) : Function.update Y c C i = Y i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi hc) _ _
  obtain ⟨_, ha, hb⟩ := edge_vertices (P.boundary_subset_edges hab)
  constructor
  · intro e he
    rw [edges_attach, Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · simpa only [labelDist, Sym2.lift_mk, old ha, Function.update_self] using haC
    · simpa only [labelDist, Sym2.lift_mk, old hb, Function.update_self] using hbC
    · obtain ⟨i, j⟩ := e
      obtain ⟨_, hi, hj⟩ := edge_vertices he
      simpa only [labelDist, Sym2.lift_mk, old hi, old hj] using hY.dist_eq _ he
  · intro i j he
    rw [hinges_attach, Finset.mem_insert] at he
    rcases he with he | he
    · have hnew : (P.attach hab hc).Across (Function.update Y c C) a b := by
        refine ⟨d, c, Finset.mem_insert_of_mem hd, Finset.mem_insert_self .., ?_⟩
        rw [old ha, old hb, old (vertices_of_face hd).2.2, Function.update_self]
        exact hs
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnew
      · exact hnew.swap
    · obtain ⟨k, l, hk, hl, hkl⟩ := hY.across i j he
      obtain ⟨hi, hj, hk'⟩ := vertices_of_face hk
      refine ⟨k, l, Finset.mem_insert_of_mem hk, Finset.mem_insert_of_mem hl, ?_⟩
      rw [old hi, old hj, old hk', old (vertices_of_face hl).2.2]
      exact hkl

private theorem LabelPlacement.exists_attach (hY : P.LabelPlacement L Y)
    (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices)
    (hL : (P.attach hab hc).ValidLengths L) :
    ∃ C, (P.attach hab hc).LabelPlacement L (Function.update Y c C) := by
  obtain ⟨f, ⟨hf, he⟩, _⟩ := incident_boundary hab
  obtain ⟨d, rfl⟩ := exists_tip_of_side hf he
  obtain ⟨ha, hb, hd⟩ := vertices_of_face hf
  have hP : P.ValidLengths L := hL.mono (Finset.subset_insert ..)
  have hnd : ¬ Collinear ℝ ({Y a, Y b, Y d} : Set Point) :=
    nondegenerate_iff.mp (hY.realizes.nondegenerate hP) ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ hf
  have hbase : dist (Y a) (Y b) = L s(a, b) := hY.dist_eq _ (P.boundary_subset_edges hab)
  have hface : {a, b, c} ∈ (P.attach hab hc).faces := Finset.mem_insert_self ..
  obtain ⟨_, hr, ht⟩ := edges_of_face hface
  obtain ⟨hlo, hhi⟩ := hL.bounds hface
  rw [← hbase] at hlo hhi
  obtain ⟨C, haC, hbC, hs⟩ :=
    (existsUnique_tip_opposite hnd (hL.pos _ hr) (hL.pos _ ht) hlo hhi).exists
  exact ⟨_, hY.attach hab hc hf haC hbC hs⟩

private theorem labelPlacement_of_vertices
    (hX : P.RealizesLengths L (fun v => Y v.val)) (ho : P.OppositeTips (fun v => Y v.val)) :
    P.LabelPlacement L Y where
  dist_eq := by
    rintro ⟨i, j⟩ he
    obtain ⟨_, hi, hj⟩ := edge_vertices he
    exact hX ⟨i, hi⟩ ⟨j, hj⟩ he
  across := by
    intro i j he
    obtain ⟨u, v, w, z, huv, hw, hz, _, hs⟩ := ho.at_hinge he
    have h : P.Across Y u.val v.val := ⟨w.val, z.val, hw, hz, hs⟩
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.swap

def attachVertex (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices) :
    P.vertices ↪ (P.attach hab hc).vertices where
  toFun v := ⟨v.val, by rw [vertices_attach]; exact Finset.mem_insert_of_mem v.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun v : (P.attach hab hc).vertices => v.val) h)

@[simp] theorem attachVertex_val (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices)
    (v : P.vertices) : (attachVertex hab hc v).val = v.val := rfl

theorem exists_attach_placement (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices)
    (hL : (P.attach hab hc).ValidLengths L) (hX : P.RealizesLengths L X)
    (ho : P.OppositeTips X) :
    ∃ Z : (P.attach hab hc).vertices → Point,
      (P.attach hab hc).RealizesLengths L Z ∧ (P.attach hab hc).Nondegenerate Z ∧
      (P.attach hab hc).OppositeTips Z ∧ ∀ v, Z (attachVertex hab hc v) = X v := by
  let Y : ι → Point := Function.extend Subtype.val X 0
  have he : (fun v : P.vertices => Y v.val) = X :=
    funext (Subtype.val_injective.extend_apply X 0)
  have hY : P.LabelPlacement L Y :=
    labelPlacement_of_vertices (by rw [he]; exact hX) (by rw [he]; exact ho)
  obtain ⟨C, hC⟩ := hY.exists_attach hab hc hL
  refine ⟨_, hC.realizes, hC.realizes.nondegenerate hL, hC.opposite, fun v => ?_⟩
  exact (Function.update_of_ne (ne_of_mem_of_not_mem v.property hc) C Y).trans (congrFun he v)

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
