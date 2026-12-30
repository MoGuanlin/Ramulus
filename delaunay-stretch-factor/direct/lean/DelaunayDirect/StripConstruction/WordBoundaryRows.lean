import DelaunayDirect.StripConstruction.WordBoundarySides
import DelaunayDirect.StripConstruction.BoundaryRows

noncomputable section
namespace DelaunayDirect.StripConstruction

abbrev SideTriple (α : Type) := α × α × α

def SideTriple.map {α β : Type} (f : α → β) (t : SideTriple α) : SideTriple β :=
  (f t.1, f t.2.1, f t.2.2)

def BoundaryEntry.points (e : BoundaryEntry) : SideTriple Pt := (e.src, e.dst, e.opp)

def BoundaryEntry.originalPoints (g : ℕ) : BoundaryEntry → SideTriple Pt :=
  if Even g then BoundaryEntry.points else BoundaryEntry.points ∘ BoundaryEntry.flip

variable {n k : ℕ}

def WordIndex.fanTriple (j : Fin n) : SideTriple (WordIndex n k) :=
  (.fan j.castSucc, .fan j.succ, .base)

namespace GroupWord

open WordIndex
open scoped EuclideanGeometry

variable {p : GroupProfile} (w : GroupWord p n k)

def highTriple (i : Fin k) (j : Fin n) : SideTriple (WordIndex n k) :=
  let s := orientSide i.val (w.pairHigh i j.castSucc) (.pairA i j)
  (s.1, s.2, .pairB i j)

def lowTriple (i : Fin k) (j : Fin n) : SideTriple (WordIndex n k) :=
  let s := orientSide i.val (w.pairLow i j.castSucc) (.pairB i j)
  (s.2, s.1, w.pairHigh i j.castSucc)

def switchTriple (i : Fin k) (j : Fin n) : SideTriple (WordIndex n k) :=
  let s := orientSide i.val (w.switchMoving i j.castSucc) (.moving i j)
  (s.2, s.1, w.pivot i)

def highTriples (i : Fin k) := List.ofFn (w.highTriple i)

def lowTriples (i : Fin k) :=
  (List.ofFn (w.switchTriple i)).reverse ++ (List.ofFn (w.lowTriple i)).reverse

def firstTriples (i : Fin k) :=
  if Even i.val then w.highTriples i else (w.lowTriples i).reverse

def secondTriples (i : Fin k) :=
  if Even i.val then w.lowTriples i else (w.highTriples i).reverse

def lastTriple : SideTriple (WordIndex n k) :=
  (w.firstIndex (Fin.last k), w.secondIndex (Fin.last k),
    w.switchMoving w.lastGroup (w.group w.lastGroup).lastIdx.castSucc)

def rightTriples : List (SideTriple (WordIndex n k)) :=
  List.ofFn fanTriple ++ (List.ofFn w.firstTriples).flatten ++
    (w.lastTriple :: (List.ofFn w.secondTriples).reverse.flatten)

theorem mem_blockTriples_iff (i : Fin k) (t : SideTriple (WordIndex n k)) :
    t ∈ w.firstTriples i ∨ t ∈ w.secondTriples i ↔
      (∃ j, w.highTriple i j = t) ∨ (∃ j, w.switchTriple i j = t) ∨
        ∃ j, w.lowTriple i j = t := by
  unfold firstTriples secondTriples
  split <;> simp only [highTriples, lowTriples, List.mem_reverse, List.mem_append, List.mem_ofFn]
  exact or_comm

private theorem mem_rightTriples_cases (t : SideTriple (WordIndex n k)) :
    t ∈ w.rightTriples ↔
      (∃ j, fanTriple j = t) ∨
      (∃ i, (∃ j, w.highTriple i j = t) ∨ (∃ j, w.switchTriple i j = t) ∨
        ∃ j, w.lowTriple i j = t) ∨ t = w.lastTriple := by
  simp only [rightTriples, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_reverse,
    List.mem_ofFn, ← w.mem_blockTriples_iff]
  constructor
  · rintro ((h | ⟨_, ⟨i, rfl⟩, h⟩) | h | ⟨_, ⟨i, rfl⟩, h⟩)
    · exact .inl h
    · exact .inr (.inl ⟨i, .inl h⟩)
    · exact .inr (.inr h)
    · exact .inr (.inl ⟨i, .inr h⟩)
  · rintro (h | ⟨i, h | h⟩ | h)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨_, ⟨i, rfl⟩, h⟩)
    · exact .inr (.inr ⟨_, ⟨i, rfl⟩, h⟩)
    · exact .inr (.inl h)

variable {w}

theorem outerSide_of_mem_rightTriples {t : SideTriple (WordIndex n k)}
    (h : t ∈ w.rightTriples) : w.OuterSide (t.2.1, t.1) t.2.2 := by
  rcases (w.mem_rightTriples_cases t).mp h with
    ⟨j, rfl⟩ | ⟨i, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ | rfl
  · exact .fan j
  · exact .pairA i j
  · exact .moving i j
  · exact .pairB i j
  · exact .terminal

theorem OuterSide.mem_rightTriples {s : WordIndex n k × WordIndex n k} {o : WordIndex n k}
    (h : w.OuterSide s o) : (s.2, s.1, o) ∈ w.rightTriples := by
  rw [w.mem_rightTriples_cases]
  cases h with
  | fan j => exact .inl ⟨j, rfl⟩
  | pairA i j => exact .inr (.inl ⟨i, .inl ⟨j, rfl⟩⟩)
  | moving i j => exact .inr (.inl ⟨i, .inr (.inl ⟨j, rfl⟩)⟩)
  | pairB i j => exact .inr (.inl ⟨i, .inr (.inr ⟨j, rfl⟩)⟩)
  | terminal => exact .inr (.inr rfl)

variable (w)

theorem mem_rightTriples_iff (u v o : WordIndex n k) :
    (u, v, o) ∈ w.rightTriples ↔ w.OuterSide (v, u) o :=
  ⟨fun h => outerSide_of_mem_rightTriples h, fun h => h.mem_rightTriples⟩

theorem fanTriple_points (j : Fin n) :
    SideTriple.map w.point (fanTriple j) = (w.fan.entry j).points := rfl

private theorem oriented_points (g : ℕ) (a b o : WordIndex n k) (e : BoundaryEntry)
    (ha : w.point a = toOriginal g e.src) (hb : w.point b = toOriginal g e.dst)
    (ho : w.point o = toOriginal g e.opp) :
    SideTriple.map w.point ((orientSide g a b).1, (orientSide g a b).2, o) =
      BoundaryEntry.originalPoints g e := by
  by_cases h : Even g <;>
    simp only [orientSide, h, ite_true, ite_false, SideTriple.map, ha, hb, ho, toOriginal,
      BoundaryEntry.originalPoints] <;> rfl

theorem highTriple_points (i : Fin k) (j : Fin n) :
    SideTriple.map w.point (w.highTriple i j) =
      BoundaryEntry.originalPoints i.val ((w.group i).highEntry j) :=
  w.oriented_points i.val (w.pairHigh i j.castSucc) (.pairA i j) (.pairB i j)
    ((w.group i).highEntry j) (w.pair_data i j.castSucc).1.1 rfl rfl

theorem lowTriple_points (i : Fin k) (j : Fin n) :
    SideTriple.map w.point (w.lowTriple i j) =
      BoundaryEntry.originalPoints i.val ((w.group i).lowEntry j) := by
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := w.pair_data i j.castSucc
  have h := w.oriented_points i.val (.pairB i j) (w.pairLow i j.castSucc)
    (w.pairHigh i j.castSucc) ((w.group i).lowEntry j) rfl hb ha
  rwa [← orientSide_swap] at h

theorem switchTriple_points (i : Fin k) (j : Fin n) :
    SideTriple.map w.point (w.switchTriple i j) =
      BoundaryEntry.originalPoints i.val (w.switchEntry i j) := by
  have h := w.oriented_points i.val (.moving i j) (w.switchMoving i j.castSucc) (w.pivot i)
    (w.switchEntry i j) rfl (w.moving_data i j.castSucc).1 (w.pivot_data i).1
  rwa [← orientSide_swap] at h

theorem highTriples_points (i : Fin k) :
    (w.highTriples i).map (SideTriple.map w.point) =
      (w.highBlock i).map (BoundaryEntry.originalPoints i.val) := by
  simp only [highTriples, highBlock, List.map_ofFn, Function.comp_def, w.highTriple_points]

theorem lowTriples_points (i : Fin k) :
    (w.lowTriples i).map (SideTriple.map w.point) =
      (w.lowBlock i).map (BoundaryEntry.originalPoints i.val) := by
  simp only [lowTriples, lowBlock, List.map_append, List.map_reverse, List.map_ofFn,
    Function.comp_def, w.switchTriple_points, w.lowTriple_points]

theorem blockTriples_points (i : Fin k) :
    (w.firstTriples i).map (SideTriple.map w.point) = (w.firstBlock i).map BoundaryEntry.points ∧
    (w.secondTriples i).map (SideTriple.map w.point) = (w.secondBlock i).map BoundaryEntry.points := by
  by_cases h : Even i.val <;>
    simp only [firstTriples, secondTriples, firstBlock, secondBlock, h, ite_true, ite_false,
      List.map_reverse, w.highTriples_points, w.lowTriples_points, BoundaryEntry.originalPoints,
      List.map_map, and_self]

theorem lastTriple_points :
    SideTriple.map w.point w.lastTriple = w.lastEntry.points := by
  have hk : w.lastGroup.val + 1 = k := congrArg Fin.val w.lastGroup_succ
  have ho : w.point (w.switchMoving w.lastGroup (w.group w.lastGroup).lastIdx.castSucc) =
      toOriginal k w.localLast.opp := by
    rw [(w.moving_data _ _).1, ← toOriginal_exchange w.lastGroup.val, hk]
    rfl
  obtain ⟨ha, hb⟩ := w.row_points (Fin.last k)
  rw [lastTriple, SideTriple.map, ha, hb, ho]
  simp only [firstPoint, secondPoint, Fin.val_last, lastEntry, toOriginal]
  split <;> rfl

theorem rightTriples_points :
    w.rightTriples.map (SideTriple.map w.point) = w.rightHalf.map BoundaryEntry.points := by
  simp only [rightTriples, rightHalf, List.map_append, List.map_cons, List.map_flatten,
    List.map_reverse, List.map_ofFn, Function.comp_def, w.fanTriple_points, w.lastTriple_points,
    (w.blockTriples_points _).1, (w.blockTriples_points _).2]

theorem rightTriples_length : w.rightTriples.length = w.rightHalf.length := by
  simpa only [List.length_map] using congrArg List.length w.rightTriples_points

theorem rightTriples_length_add_one :
    w.rightTriples.length + 1 = Fintype.card (WordIndex n k) := by
  rw [w.rightTriples_length, w.rightHalf_length, card, offset]
  omega

def rightTriple (i : Fin w.rightHalf.length) : SideTriple (WordIndex n k) :=
  w.rightTriples.get (i.cast w.rightTriples_length.symm)

theorem rightTriple_points (i : Fin w.rightHalf.length) :
    SideTriple.map w.point (w.rightTriple i) = (w.rightHalf.get i).points := by
  have h := List.getElem_of_eq w.rightTriples_points (i := i.val)
    (by rw [List.length_map, w.rightTriples_length]; exact i.isLt)
  rw [List.getElem_map, List.getElem_map] at h
  exact h

theorem rightTriple_entry (i : Fin w.rightHalf.length) :
    let t := w.rightTriple i
    let e := w.rightHalf.get i
    w.OuterSide (t.2.1, t.1) t.2.2 ∧
    w.point t.2.1 - w.point t.1 = ray e.len e.w ∧
    ∠ (w.point t.1) (w.point t.2.2) (w.point t.2.1) = e.ω := by
  have hm : w.rightTriple i ∈ w.rightTriples := w.rightTriples.get_mem _
  have hp := w.rightTriple_points i
  simp only [SideTriple.map, BoundaryEntry.points, Prod.mk.injEq] at hp
  refine ⟨outerSide_of_mem_rightTriples hm, ?_⟩
  rw [hp.1, hp.2.1, hp.2.2]
  exact ⟨(w.rightHalf.get i).vector, (w.rightHalf.get i).angle⟩

end GroupWord
end DelaunayDirect.StripConstruction
