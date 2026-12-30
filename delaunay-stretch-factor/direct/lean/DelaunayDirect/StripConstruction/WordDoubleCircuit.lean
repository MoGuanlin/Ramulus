import DelaunayDirect.StripConstruction.WordDoubleSides
import DelaunayDirect.StripConstruction.WordBoundaryPath

noncomputable section
namespace DelaunayDirect.StripConstruction

variable {α β : Type}

def SideTriple.mapRev (f : α → β) (t : SideTriple α) : SideTriple β :=
  (f t.2.1, f t.1, f t.2.2)

namespace TriplePath

variable {a b : α} {l : List (SideTriple α)}

theorem map (h : TriplePath a l b) (f : α → β) :
    TriplePath (f a) (l.map (SideTriple.map f)) (f b) := by
  unfold TriplePath at *
  simpa only [List.map_append, List.map_nil, List.map_cons, List.map_map,
    Function.comp_def, SideTriple.map] using congrArg (List.map f) h

theorem reverseMap (h : TriplePath a l b) (f : α → β) :
    TriplePath (f b) (l.reverse.map (SideTriple.mapRev f)) (f a) := by
  have hm := h.map f
  unfold TriplePath at hm ⊢
  simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_reverse, List.map_map, Function.comp_def,
    SideTriple.map, SideTriple.mapRev] using congrArg List.reverse hm.symm

theorem first (h : TriplePath a l b) (hl : 0 < l.length) : (l.get ⟨0, hl⟩).1 = a := by
  have ht := List.getElem_of_eq h (i := 0) (by simp)
  rw [List.getElem_append_left (by rwa [List.length_map]), List.getElem_map,
    List.getElem_cons_zero] at ht
  exact ht

theorem closed_next (h : TriplePath a l a) (i : Fin l.length) :
    (l.get i).2.1 = (l.get (finRotate _ i)).1 := by
  have ht := List.getElem_of_eq h (i := i.val + 1) (by simp)
  rw [List.getElem_cons_succ, List.getElem_map] at ht
  have hs : (finRotate _ i).val = (i.val + 1) % l.length := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.lt_or_eq_of_le i.isLt with hi | hi
  · rw [List.getElem_append_left (by rwa [List.length_map]), List.getElem_map] at ht
    have he : finRotate _ i = ⟨i.val + 1, hi⟩ := Fin.ext (hs.trans (Nat.mod_eq_of_lt hi))
    rw [he]
    exact ht.symm
  · change i.val + 1 = l.length at hi
    have hl : 0 < l.length := Nat.zero_lt_of_lt i.isLt
    have he : finRotate _ i = ⟨0, hl⟩ := Fin.ext (by rw [hs, hi, Nat.mod_self])
    rw [List.getElem_append_right (by rw [List.length_map, hi]), List.getElem_singleton] at ht
    rw [he, h.first hl]
    exact ht.symm

end TriplePath

namespace GroupWord

open scoped EuclideanGeometry

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

def circuitTriples : List (SideTriple w.indexedHalf.Vertex) :=
  w.rightTriples.map (SideTriple.map w.indexedHalf.right) ++
    w.rightTriples.reverse.map (SideTriple.mapRev w.indexedHalf.left)

theorem mem_circuitTriples_iff (u v o : w.indexedHalf.Vertex) :
    (u, v, o) ∈ w.circuitTriples ↔ w.DoubledBoundarySide (v, u) o := by
  rw [circuitTriples, List.mem_append, w.doubledBoundarySide_iff]
  simp only [List.mem_map, List.mem_reverse]
  constructor
  · rintro (⟨⟨a, b, c⟩, h, he⟩ | ⟨⟨a, b, c⟩, h, he⟩) <;> cases he
    · exact .inl ⟨b, a, c, (w.mem_rightTriples_iff _ _ _).mp h, rfl, rfl⟩
    · exact .inr ⟨b, a, c, (w.mem_rightTriples_iff _ _ _).mp h, rfl, rfl⟩
  · rintro (⟨a, b, c, h, he, rfl⟩ | ⟨a, b, c, h, he, rfl⟩) <;> cases he
    · exact .inl ⟨(b, a, c), (w.mem_rightTriples_iff _ _ _).mpr h, rfl⟩
    · exact .inr ⟨(b, a, c), (w.mem_rightTriples_iff _ _ _).mpr h, rfl⟩

theorem circuitTriples_points :
    w.circuitTriples.map (SideTriple.map w.indexedHalf.doubledPoint) =
      w.circuit.map BoundaryEntry.points := by
  rw [circuitTriples, circuit, List.map_append, List.map_append]
  congr 1
  · rw [List.map_map]
    exact w.rightTriples_points
  · have hm := congrArg (List.map (SideTriple.mapRev reflectPt)) w.rightTriples_points
    simp only [List.map_reverse, List.map_map, Function.comp_def, SideTriple.mapRev,
      SideTriple.map, IndexedHalf.doubledPoint_left] at hm ⊢
    exact congrArg List.reverse hm

theorem circuitTriples_length : w.circuitTriples.length = w.circuit.length := by
  simpa only [List.length_map] using congrArg List.length w.circuitTriples_points

theorem circuitTriples_closed :
    TriplePath (w.indexedHalf.right (.fan 0)) w.circuitTriples (w.indexedHalf.right (.fan 0)) := by
  have hl := w.rightTriples_path.reverseMap w.indexedHalf.left
  rw [w.left_seam.2, w.left_seam.1] at hl
  exact (w.rightTriples_path.map w.indexedHalf.right).append hl

def circuitVertices : List w.indexedHalf.Vertex := w.circuitTriples.map Prod.fst

theorem circuitVertices_length : w.circuitVertices.length = w.circuit.length := by
  rw [circuitVertices, List.length_map, w.circuitTriples_length]

theorem mem_circuitVertices (v : w.indexedHalf.Vertex) : v ∈ w.circuitVertices := by
  have he : v ∈ Set.range w.indexedHalf.right ∪ Set.range w.indexedHalf.left := by
    rw [w.indexedHalf.range_right_union_left]
    exact Set.mem_univ _
  have hs : w.circuitVertices =
      (w.rightTriples.map Prod.fst).map w.indexedHalf.right ++
        ((w.rightTriples.map fun t => t.2.1).map w.indexedHalf.left).reverse := by
    simp only [circuitVertices, circuitTriples, List.map_append, List.map_reverse,
      List.map_map, Function.comp_def, SideTriple.map, SideTriple.mapRev]
  rw [hs, List.mem_append, List.mem_reverse]
  rcases he with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx := w.mem_rightVertices x
    rw [rightVertices, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact .inl (List.mem_map_of_mem h)
    · have hb := w.mem_rightVertices .base
      rw [w.rightVertices_eq] at hb
      rw [← w.left_seam.2]
      exact .inr (List.mem_map_of_mem (by simpa using hb))
  · have hx := w.mem_rightVertices x
    rw [w.rightVertices_eq, List.mem_cons] at hx
    rcases hx with rfl | h
    · rw [w.left_seam.1]
      exact .inl (List.mem_map_of_mem (by simpa [rightVertices] using w.mem_rightVertices (.fan 0)))
    · exact .inr (List.mem_map_of_mem h)

theorem circuitVertices_bijective : Function.Bijective w.circuitVertices.get := by
  refine (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨fun v => List.mem_iff_get.mp (w.mem_circuitVertices v), ?_⟩
  rw [Nat.card_fin, w.circuitVertices_length, w.circuit_length, w.doubledVertex_card]

theorem circuitVertices_nodup : w.circuitVertices.Nodup :=
  List.nodup_iff_injective_get.mpr w.circuitVertices_bijective.1

theorem circuitVertices_count (v : w.indexedHalf.Vertex) : w.circuitVertices.count v = 1 :=
  List.get_bijective_iff.mp w.circuitVertices_bijective v

def circuitVertex : Fin w.circuit.length ≃ w.indexedHalf.Vertex :=
  (finCongr w.circuitVertices_length.symm).trans
    (Equiv.ofBijective w.circuitVertices.get w.circuitVertices_bijective)

def circuitTriple (i : Fin w.circuit.length) : SideTriple w.indexedHalf.Vertex :=
  w.circuitTriples.get (i.cast w.circuitTriples_length.symm)

private theorem cast_finRotate {m d : ℕ} (h : m = d) (i : Fin m) :
    (finRotate _ i).cast h = finRotate _ (i.cast h) := by
  subst d
  rfl

theorem circuitTriple_endpoints (i : Fin w.circuit.length) :
    (w.circuitTriple i).1 = w.circuitVertex i ∧
      (w.circuitTriple i).2.1 = w.circuitVertex (finRotate _ i) := by
  have hs (j : Fin w.circuit.length) : (w.circuitTriple j).1 = w.circuitVertex j := by
    change _ = (w.circuitTriples.map Prod.fst)[j.val]'(by
      rw [List.length_map, w.circuitTriples_length]; exact j.isLt)
    rw [List.getElem_map]
    rfl
  refine ⟨hs i, ?_⟩
  rw [← hs, circuitTriple, circuitTriple, w.circuitTriples_closed.closed_next, cast_finRotate]

theorem circuitVertex_zero :
    w.circuitVertex ⟨0, w.circuit_length_pos⟩ = w.indexedHalf.right (.fan 0) := by
  rw [← (w.circuitTriple_endpoints _).1]
  exact w.circuitTriples_closed.first (by rw [w.circuitTriples_length]; exact w.circuit_length_pos)

theorem circuitVertex_half :
    w.circuitVertex ⟨w.rightHalf.length, by rw [w.rightHalf_length, w.circuit_length]; omega⟩ =
      w.indexedHalf.right .base := by
  have h := w.rightTriples_path.reverseMap w.indexedHalf.left
  have hl : (w.rightTriples.map (SideTriple.map w.indexedHalf.right)).length =
      w.rightHalf.length := (List.length_map ..).trans w.rightTriples_length
  rw [← (w.circuitTriple_endpoints _).1, ← w.left_seam.2]
  change (w.circuitTriples[w.rightHalf.length]'(by
    rw [w.circuitTriples_length, w.circuit_length, w.rightHalf_length]; omega)).1 = _
  unfold circuitTriples
  rw [List.getElem_append_right hl.le]
  simp only [hl, Nat.sub_self]
  exact h.first (by rw [List.length_map, List.length_reverse, w.rightTriples_length,
    w.rightHalf_length]; positivity)

theorem circuitTriple_points (i : Fin w.circuit.length) :
    SideTriple.map w.indexedHalf.doubledPoint (w.circuitTriple i) =
      (w.circuit.get i).points := by
  have h := List.getElem_of_eq w.circuitTriples_points (i := i.val)
    (by rw [List.length_map, w.circuitTriples_length]; exact i.isLt)
  rw [List.getElem_map, List.getElem_map] at h
  exact h

theorem circuitTriple_entry (i : Fin w.circuit.length) :
    let t := w.circuitTriple i
    let e := w.circuit.get i
    let P := w.indexedHalf.doubledPoint
    w.DoubledBoundarySide (t.2.1, t.1) t.2.2 ∧
    P t.2.1 - P t.1 = ray e.len e.w ∧ ∠ (P t.1) (P t.2.2) (P t.2.1) = e.ω := by
  have hm : w.circuitTriple i ∈ w.circuitTriples := w.circuitTriples.get_mem _
  have hp := w.circuitTriple_points i
  simp only [SideTriple.map, BoundaryEntry.points, Prod.mk.injEq] at hp
  refine ⟨(w.mem_circuitTriples_iff _ _ _).mp hm, ?_⟩
  rw [hp.1, hp.2.1, hp.2.2]
  exact ⟨(w.circuit.get i).vector, (w.circuit.get i).angle⟩

theorem doubledBoundarySide_iff_circuitVertex (u v o : w.indexedHalf.Vertex) :
    w.DoubledBoundarySide (v, u) o ↔ ∃! i : Fin w.circuit.length,
      w.circuitVertex i = u ∧ w.circuitVertex (finRotate _ i) = v ∧
        (w.circuitTriple i).2.2 = o := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((w.mem_circuitTriples_iff _ _ _).mpr h)
    let i := j.cast w.circuitTriples_length
    have ht : w.circuitTriple i = (u, v, o) := hj
    obtain ⟨ha, hb⟩ := w.circuitTriple_endpoints i
    rw [ht] at ha hb
    refine ⟨i, ⟨ha.symm, hb.symm, congrArg (fun t => t.2.2) ht⟩, ?_⟩
    exact fun _ hl => w.circuitVertex.injective (hl.1.trans ha)
  · rintro ⟨i, ⟨rfl, rfl, rfl⟩, _⟩
    rw [← (w.circuitTriple_endpoints i).1, ← (w.circuitTriple_endpoints i).2]
    exact (w.circuitTriple_entry i).1

end GroupWord
end DelaunayDirect.StripConstruction
