import DelaunayDirect.StripConstruction.WordBoundaryRows

noncomputable section
namespace DelaunayDirect.StripConstruction

def TriplePath {α : Type} (a : α) (l : List (SideTriple α)) (b : α) : Prop :=
  l.map Prod.fst ++ [b] = a :: l.map (fun t => t.2.1)

namespace TriplePath

variable {α : Type} {a b c : α} {l r : List (SideTriple α)}

theorem single (t : SideTriple α) : TriplePath t.1 [t] t.2.1 := rfl

theorem append (hl : TriplePath a l b) (hr : TriplePath b r c) :
    TriplePath a (l ++ r) c := by
  unfold TriplePath at *
  rw [List.map_append, List.append_assoc, hr, ← List.singleton_append,
    ← List.append_assoc, hl, List.cons_append, List.map_append]

variable {m : ℕ} (v : Fin (m + 1) → α)

private theorem vertices :
    (List.ofFn fun i : Fin m => v i.castSucc) ++ [v (Fin.last m)] =
      v 0 :: List.ofFn (fun i : Fin m => v i.succ) := by
  rw [← List.concat_eq_append, ← List.ofFn_succ' v, List.ofFn_succ]

theorem steps (f : Fin m → SideTriple α)
    (h : ∀ i, (f i).1 = v i.castSucc ∧ (f i).2.1 = v i.succ) :
    TriplePath (v 0) (List.ofFn f) (v (Fin.last m)) := by
  simp only [TriplePath, List.map_ofFn, Function.comp_def, (h _).1, (h _).2]
  exact vertices v

theorem backSteps (f : Fin m → SideTriple α)
    (h : ∀ i, (f i).1 = v i.succ ∧ (f i).2.1 = v i.castSucc) :
    TriplePath (v (Fin.last m)) (List.ofFn f).reverse (v 0) := by
  simp only [TriplePath, List.map_reverse, List.map_ofFn, Function.comp_def, (h _).1, (h _).2]
  have ht := congrArg List.reverse (vertices v).symm
  rwa [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append] at ht

theorem blocks (f : Fin m → List (SideTriple α))
    (h : ∀ i, TriplePath (v i.castSucc) (f i) (v i.succ)) :
    TriplePath (v 0) (List.ofFn f).flatten (v (Fin.last m)) := by
  induction m with
  | zero => rw [List.ofFn_zero]; rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih (fun i => v i.succ) (fun i => f i.succ) (fun i => h i.succ))

theorem backBlocks (f : Fin m → List (SideTriple α))
    (h : ∀ i, TriplePath (v i.succ) (f i) (v i.castSucc)) :
    TriplePath (v (Fin.last m)) (List.ofFn f).reverse.flatten (v 0) := by
  induction m with
  | zero => rw [List.ofFn_zero]; rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.flatten_append, List.flatten_singleton]
    exact (ih (fun i => v i.succ) (fun i => f i.succ) (fun i => h i.succ)).append (h 0)

end TriplePath

theorem WordIndex.fanTriples_path (n k : ℕ) :
    TriplePath (.fan 0) (List.ofFn fanTriple) (.fan (Fin.last n) : WordIndex n k) :=
  TriplePath.steps fan fanTriple (fun _ => ⟨rfl, rfl⟩)

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

theorem blockTriples_paths (i : Fin k) :
    TriplePath (w.firstIndex i.castSucc) (w.firstTriples i) (w.firstIndex i.succ) ∧
    TriplePath (w.secondIndex i.succ) (w.secondTriples i) (w.secondIndex i.castSucc) := by
  rw [(w.row_exchange i).1, (w.row_exchange i).2]
  by_cases hi : Even i.val <;>
    simp only [firstIndex, secondIndex, firstTriples, secondTriples, Fin.val_castSucc,
      hi, ite_true, ite_false, highTriples, lowTriples, List.reverse_append, List.reverse_reverse]
  · refine ⟨TriplePath.steps (w.pairHigh i) (w.highTriple i) ?_,
      (TriplePath.backSteps (w.switchMoving i) (w.switchTriple i) ?_).append
        (TriplePath.backSteps (w.pairLow i) (w.lowTriple i) ?_)⟩
    · intro j; simp [highTriple, orientSide, hi, w.pairHigh_succ]
    · intro j; simp [switchTriple, orientSide, hi, w.switchMoving_succ]
    · intro j; simp [lowTriple, orientSide, hi, w.pairLow_succ]
  · refine ⟨(TriplePath.steps (w.pairLow i) (w.lowTriple i) ?_).append
        (TriplePath.steps (w.switchMoving i) (w.switchTriple i) ?_),
      TriplePath.backSteps (w.pairHigh i) (w.highTriple i) ?_⟩
    · intro j; simp [lowTriple, orientSide, hi, w.pairLow_succ]
    · intro j; simp [switchTriple, orientSide, hi, w.switchMoving_succ]
    · intro j; simp [highTriple, orientSide, hi, w.pairHigh_succ]

theorem rightTriples_path : TriplePath (.fan 0) w.rightTriples .base := by
  have ha := TriplePath.blocks w.firstIndex w.firstTriples (fun i => (w.blockTriples_paths i).1)
  have hb := TriplePath.backBlocks w.secondIndex w.secondTriples (fun i => (w.blockTriples_paths i).2)
  rw [show w.firstIndex 0 = .fan (Fin.last n) by simp [firstIndex, boundaryHigh]] at ha
  rw [show w.secondIndex 0 = .base by simp [secondIndex, boundaryLow]] at hb
  exact ((fanTriples_path n k).append ha).append ((TriplePath.single w.lastTriple).append hb)

def rightVertices : List (WordIndex n k) := w.rightTriples.map Prod.fst ++ [.base]

theorem rightVertices_eq :
    w.rightVertices = .fan 0 :: w.rightTriples.map (fun t => t.2.1) :=
  w.rightTriples_path

theorem rightVertices_length : w.rightVertices.length = w.rightHalf.length + 1 := by
  rw [rightVertices, List.length_append, List.length_map, w.rightTriples_length, List.length_singleton]

theorem OuterSide.endpoints {w : GroupWord p n k} {s : WordIndex n k × WordIndex n k}
    {o : WordIndex n k} (h : w.OuterSide s o) :
    s.1 ∈ w.rightVertices ∧ s.2 ∈ w.rightVertices := by
  have ht := h.mem_rightTriples
  constructor
  · rw [w.rightVertices_eq]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun t => t.2.1) ht)
  · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) ht)

private theorem mem_of_orient {g : ℕ} {a b : WordIndex n k}
    (h : (orientSide g a b).1 ∈ w.rightVertices ∧ (orientSide g a b).2 ∈ w.rightVertices) :
    b ∈ w.rightVertices := by
  unfold orientSide at h
  split at h
  · exact h.2
  · exact h.1

theorem mem_rightVertices (v : WordIndex n k) : v ∈ w.rightVertices := by
  cases v with
  | base => simp [rightVertices]
  | fan j =>
    cases j using Fin.cases with
    | zero => rw [w.rightVertices_eq]; exact List.mem_cons_self
    | succ j => exact (OuterSide.fan (w := w) j).endpoints.1
  | pairA i j => exact w.mem_of_orient (OuterSide.pairA (w := w) i j).endpoints.symm
  | pairB i j => exact w.mem_of_orient (OuterSide.pairB (w := w) i j).endpoints
  | moving i j => exact w.mem_of_orient (OuterSide.moving (w := w) i j).endpoints

theorem rightVertices_bijective : Function.Bijective w.rightVertices.get := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun v => List.mem_iff_get.mp (w.mem_rightVertices v), ?_⟩
  rw [Fintype.card_fin, w.rightVertices_length, ← w.rightTriples_length,
    w.rightTriples_length_add_one]

theorem rightVertices_nodup : w.rightVertices.Nodup :=
  List.nodup_iff_injective_get.mpr w.rightVertices_bijective.1

theorem rightVertices_count (v : WordIndex n k) : w.rightVertices.count v = 1 :=
  List.get_bijective_iff.mp w.rightVertices_bijective v

def rightVertex : Fin (w.rightHalf.length + 1) ≃ WordIndex n k :=
  (finCongr w.rightVertices_length.symm).trans
    (Equiv.ofBijective w.rightVertices.get w.rightVertices_bijective)

theorem rightVertex_get (i : Fin (w.rightHalf.length + 1)) :
    w.rightVertex i = w.rightVertices[i.val]'(by rw [w.rightVertices_length]; exact i.isLt) := rfl

theorem rightVertex_zero : w.rightVertex 0 = .fan 0 := by
  have h := List.getElem_of_eq w.rightVertices_eq (i := 0) (by rw [w.rightVertices_length]; omega)
  rw [List.getElem_cons_zero] at h
  exact h

theorem rightVertex_last : w.rightVertex (Fin.last w.rightHalf.length) = .base := by
  have h : (w.rightTriples.map Prod.fst).length = w.rightHalf.length :=
    (List.length_map ..).trans w.rightTriples_length
  simp only [w.rightVertex_get, Fin.val_last, rightVertices, List.getElem_append_right h.le,
    h, Nat.sub_self, List.getElem_cons_zero]

theorem rightVertex_onSeam_iff (i : Fin (w.rightHalf.length + 1)) :
    w.indexedHalf.OnSeam (w.rightVertex i) ↔ i = 0 ∨ i = Fin.last w.rightHalf.length := by
  change w.rightVertex i = .fan 0 ∨ w.rightVertex i = .base ↔ _
  rw [← w.rightVertex_zero, ← w.rightVertex_last, w.rightVertex.injective.eq_iff,
    w.rightVertex.injective.eq_iff]

theorem rightTriple_endpoints (i : Fin w.rightHalf.length) :
    (w.rightTriple i).1 = w.rightVertex i.castSucc ∧
    (w.rightTriple i).2.1 = w.rightVertex i.succ := by
  constructor
  · have hi : i.val < (w.rightTriples.map Prod.fst).length := by
      rw [List.length_map, w.rightTriples_length]
      exact i.isLt
    simp only [w.rightVertex_get, Fin.val_castSucc, rightVertices, List.getElem_append_left hi,
      List.getElem_map]
    rfl
  · have h := List.getElem_of_eq w.rightVertices_eq (i := i.val + 1)
      (by rw [w.rightVertices_length]; exact Nat.succ_lt_succ i.isLt)
    rw [List.getElem_cons_succ, List.getElem_map] at h
    exact h.symm

theorem outerSide_iff_rightVertex (u v o : WordIndex n k) :
    w.OuterSide (v, u) o ↔ ∃! i : Fin w.rightHalf.length,
      w.rightVertex i.castSucc = u ∧ w.rightVertex i.succ = v ∧ (w.rightTriple i).2.2 = o := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp h.mem_rightTriples
    let i := j.cast w.rightTriples_length
    have ht : w.rightTriple i = (u, v, o) := hj
    obtain ⟨ha, hb⟩ := w.rightTriple_endpoints i
    rw [ht] at ha hb
    refine ⟨i, ⟨ha.symm, hb.symm, congrArg (fun t => t.2.2) ht⟩, ?_⟩
    intro l hl
    exact Fin.castSucc_injective _ (w.rightVertex.injective (hl.1.trans ha))
  · rintro ⟨i, ⟨rfl, rfl, rfl⟩, _⟩
    rw [← (w.rightTriple_endpoints i).1, ← (w.rightTriple_endpoints i).2]
    exact (w.rightTriple_entry i).1

end GroupWord
end DelaunayDirect.StripConstruction
