module

public import DelaunayDirect.LowerGP.Rhombus
public import Mathlib.Data.Option.Basic
import DelaunayDirect.LowerGP.CoreGluing
import Mathlib.Data.List.Nodup

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

variable {ι : Type*} {u v : ι} {l r : List (Face ι)} {F G : Face ι}

namespace Face.Walk

theorem eq_of_nil (p : Walk u [] v) : u = v := by cases p; rfl

theorem cut (p : Walk u (l ++ F :: r) v) : Walk u l F.src ∧ Walk F.dst r v := by
  induction l generalizing u with
  | nil =>
    cases p with
    | cons _ q => exact ⟨.nil _, q⟩
  | cons H l ih =>
    cases p with
    | cons _ q =>
      obtain ⟨a, b⟩ := ih q
      exact ⟨.cons H a, b⟩

theorem cut_pair (p : Walk u (l ++ F :: G :: r) v) :
    Walk u l F.src ∧ F.dst = G.src ∧ Walk G.dst r v := by
  obtain ⟨a, b⟩ := p.cut
  have h := cut (l := []) (F := G) b
  exact ⟨a, h.1.eq_of_nil, h.2⟩

theorem start_mem {fs : List (Face ι)} (p : Walk u fs v) (hne : fs ≠ []) :
    u ∈ fs.map Face.src := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons => exact List.mem_cons_self

theorem closed_vertices {fs : List (Face ι)} (p : Walk u fs u) :
    (fs.map Face.dst).Perm (fs.map Face.src) := by
  apply (List.perm_cons u).mp
  rw [p.vertices]
  exact List.perm_append_singleton ..

end Face.Walk

variable {s : ι → Site} {h α β : ℝ}

structure RhombusStep (s : ι → Site) (h α β : ℝ) where
  left : List (Face ι)
  first : Face ι
  second : Face ι
  right : List (Face ι)
  join : first.dst = second.src
  pos : 0 < h
  turn : β - α ∈ Ioo 0 (π / 2)
  firstBearing : (first.map s).HasBearing h α
  secondBearing : (second.map s).HasBearing h β

namespace RhombusStep

variable (T : RhombusStep s h α β)

def oldBoundary : List (Face ι) := T.left ++ T.first :: T.second :: T.right

theorem rhombus : Rhombus (T.first.map s) (T.second.map s) h α β :=
  ⟨T.pos, T.turn, congrArg s T.join, T.firstBearing, T.secondBearing⟩

def site : Option ι → Site := Option.elim' T.rhombus.fourth s

@[simp] theorem site_old (i : ι) : T.site (some i) = s i := rfl

@[simp] theorem site_new : T.site none = T.rhombus.fourth := rfl

@[simp] theorem retain (E : Face ι) : (E.map some).map T.site = E.map s := rfl

def firstFace : Face (Option ι) := ⟨some T.first.src, none, some T.first.dst⟩

def secondFace : Face (Option ι) := ⟨some T.first.dst, none, some T.second.dst⟩

def faces : List (Face (Option ι)) := [T.firstFace, T.secondFace]

def firstHinge : Hinge (Option ι) := ⟨T.first.map some, T.firstFace.rot.rot⟩

def secondHinge : Hinge (Option ι) := ⟨T.second.map some, T.secondFace.rot.rot⟩

def diagonal : Hinge (Option ι) := ⟨T.firstFace.rot, T.secondFace⟩

def hinges : List (Hinge (Option ι)) := [T.firstHinge, T.secondHinge, T.diagonal]

def boundary : List (Face (Option ι)) :=
  T.left.map (·.map some) ++ T.firstFace :: T.secondFace.rot :: T.right.map (·.map some)

theorem faces_ok (hf : (T.first.map s).BaseBound) (hg : (T.second.map s).BaseBound) :
    ∀ E ∈ T.faces, (E.map T.site).Clockwise ∧ (E.map T.site).Bounded := by
  have hb := T.rhombus.bounded hf hg
  rw [faces, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨⟨T.rhombus.clockwise.1, hb.1⟩, T.rhombus.clockwise.2, hb.2⟩

theorem hinges_strict (hf : (T.first.map s).Permanent h) (hg : (T.second.map s).Permanent h) :
    ∀ H ∈ T.hinges, H.Strict T.site := by
  obtain ⟨ha, hb⟩ := T.rhombus.covered_strict hf hg
  have he : T.secondHinge.after.edge = T.secondHinge.before.edge.swap :=
    congrArg (fun i => (some T.second.dst, some i)) T.join
  rw [hinges, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨⟨rfl, ha.2⟩, ⟨he, hb.2⟩, rfl, T.rhombus.diagonal_strict.2⟩

theorem bearings :
    (T.firstFace.map T.site).HasBearing h β ∧ (T.secondFace.rot.map T.site).HasBearing h α :=
  T.rhombus.bearings

theorem permanent (hf : (T.first.map s).BaseBound) (hg : (T.second.map s).BaseBound) :
    (T.firstFace.map T.site).Permanent h ∧ (T.secondFace.rot.map T.site).Permanent h :=
  T.rhombus.permanent hf hg

theorem incidence :
    ({T.first.map some} + {T.second.map some} : Multiset (Face (Option ι))) +
        (T.faces : Multiset (Face (Option ι))).bind Face.sides =
      {T.firstFace} + {T.secondFace.rot} +
        (T.hinges : Multiset (Hinge (Option ι))).bind Hinge.sides := by
  simp only [faces, hinges, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_bind,
    Multiset.zero_bind, add_zero, Face.sides, Hinge.sides, firstHinge, secondHinge, diagonal]
  ac_rfl

theorem boundary_incidence :
    ↑(T.oldBoundary.map (·.map some)) + (T.faces : Multiset (Face (Option ι))).bind Face.sides =
      ↑T.boundary + (T.hinges : Multiset (Hinge (Option ι))).bind Hinge.sides := by
  have split (a b : Face (Option ι)) (xs ys : List (Face (Option ι)))
      (m : Multiset (Face (Option ι))) :
      ↑(xs ++ a :: b :: ys) + m = (↑xs + ↑ys) + ({a} + {b} + m) := by
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    ac_rfl
  rw [oldBoundary, boundary, List.map_append, List.map_cons, List.map_cons, split, split,
    T.incidence]

theorem closed (p : Face.Walk u T.oldBoundary u) : Face.Walk (some u) T.boundary (some u) := by
  unfold oldBoundary at p
  obtain ⟨a, _, b⟩ := p.cut_pair
  exact (a.map some).append (.cons T.firstFace (.cons T.secondFace.rot (b.map some)))

theorem boundary_length : T.boundary.length = T.oldBoundary.length := by
  simp only [boundary, oldBoundary, List.length_append, List.length_cons, List.length_map]

private theorem exchange_middle {δ : Type*} (x y : δ) (xs ys : List δ) :
    (x :: (xs ++ y :: ys)).Perm (y :: (xs ++ x :: ys)) :=
  ((List.perm_middle.cons x).trans (.swap ..)).trans (List.perm_middle.symm.cons y)

theorem sources_perm :
    (some T.first.dst :: T.boundary.map Face.src).Perm
      (none :: (T.oldBoundary.map Face.src).map some) := by
  simpa only [boundary, oldBoundary, List.map_append, List.map_cons, List.map_map,
    Function.comp_def, List.append_assoc, List.singleton_append, firstFace, secondFace,
    Face.map, Face.rot, ← T.join] using
    exchange_middle (some T.first.dst) none ((T.left.map Face.src).map some ++ [some T.first.src])
      ((T.right.map Face.src).map some)

theorem boundary_nodup (hn : (T.oldBoundary.map Face.src).Nodup) :
    some T.first.dst ∉ T.boundary.map Face.src ∧ (T.boundary.map Face.src).Nodup := by
  apply List.nodup_cons.mp
  exact T.sources_perm.nodup_iff.mpr (.cons (by simp) (hn.map (Option.some_injective _)))

theorem fresh_mem : none ∈ T.boundary.map Face.src := by
  have h := T.sources_perm.mem_iff.mpr (List.mem_cons_self (a := none))
  simpa using h

theorem mem_boundary_iff (hn : (T.oldBoundary.map Face.src).Nodup) (i : ι) :
    some i ∈ T.boundary.map Face.src ↔ i ∈ T.oldBoundary.map Face.src ∧ i ≠ T.first.dst := by
  by_cases hi : i = T.first.dst
  · simp [hi, (T.boundary_nodup hn).1]
  simpa [hi] using (T.sources_perm.mem_iff (a := some i))

theorem attachment (hp : ∀ E ∈ T.oldBoundary, (E.map s).Permanent h) :
    (∀ E ∈ T.faces, (E.map T.site).Clockwise ∧ (E.map T.site).Bounded) ∧
    (∀ H ∈ T.hinges, H.Strict T.site) ∧
    ∀ E ∈ T.boundary, (E.map T.site).Permanent h := by
  rw [oldBoundary, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons] at hp
  obtain ⟨hl, hf, hg, hr⟩ := hp
  refine ⟨T.faces_ok hf.1 hg.1, T.hinges_strict hf hg, ?_⟩
  obtain ⟨ha, hb⟩ := T.permanent hf.1 hg.1
  simp only [boundary, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, retain]
  exact ⟨hl, ha, hb, hr⟩

theorem boundary_bearings {xs ys : List ℝ}
    (hl : List.Forall₂ (fun E φ => (E.map s).HasBearing h φ) T.left xs)
    (hr : List.Forall₂ (fun E φ => (E.map s).HasBearing h φ) T.right ys) :
    List.Forall₂ (fun E φ => (E.map T.site).HasBearing h φ) T.boundary (xs ++ β :: α :: ys) := by
  unfold boundary
  apply List.rel_append
  · exact List.forall₂_map_left_iff.mpr hl
  · exact .cons T.bearings.1 (.cons T.bearings.2 (List.forall₂_map_left_iff.mpr hr))

theorem exists_of_bearings {fs : List (Face ι)} {xs ys : List ℝ}
    (hh : 0 < h) (ht : β - α ∈ Ioo 0 (π / 2)) (p : Face.Walk u fs u)
    (hb : List.Forall₂ (fun E φ => (E.map s).HasBearing h φ) fs (xs ++ α :: β :: ys)) :
    ∃ T : RhombusStep s h α β, T.oldBoundary = fs ∧
      List.Forall₂ (fun E φ => (E.map T.site).HasBearing h φ) T.boundary (xs ++ β :: α :: ys) := by
  have hl := List.forall₂_take_append _ _ _ hb
  obtain ⟨A, rest, ha, tail, e₁⟩ := List.forall₂_cons_right_iff.mp
    (List.forall₂_drop_append _ _ _ hb)
  obtain ⟨B, rs, hb', hr, e₂⟩ := List.forall₂_cons_right_iff.mp tail
  have he : fs.take xs.length ++ A :: B :: rs = fs := by
    rw [← e₂, ← e₁, List.take_append_drop]
  have hw : Face.Walk u (fs.take xs.length ++ A :: B :: rs) u := by rw [he]; exact p
  let S : RhombusStep s h α β :=
    ⟨fs.take xs.length, A, B, rs, hw.cut_pair.2.1, hh, ht, ha, hb'⟩
  exact ⟨S, he, S.boundary_bearings hl hr⟩

def extendFaces (fs : List (Face ι)) : List (Face (Option ι)) :=
  fs.map (·.map some) ++ T.faces

def extendHinges (hs : List (Hinge ι)) : List (Hinge (Option ι)) :=
  hs.map (·.map some) ++ T.hinges

variable {fs : List (Face ι)} {hs : List (Hinge ι)}

theorem extend_partition
    (hp : (fs : Multiset (Face ι)).bind Face.sides =
      ↑T.oldBoundary + (hs : Multiset (Hinge ι)).bind Hinge.sides) :
    (T.extendFaces fs : Multiset (Face (Option ι))).bind Face.sides =
      ↑T.boundary + (T.extendHinges hs : Multiset (Hinge (Option ι))).bind Hinge.sides := by
  have lifted : (fs.map (·.map some) : Multiset (Face (Option ι))).bind Face.sides =
      ↑(T.oldBoundary.map (·.map some)) +
        (hs.map (·.map some) : Multiset (Hinge (Option ι))).bind Hinge.sides := by
    have he := congrArg (Multiset.map (fun E => E.map some)) hp
    simp only [← Multiset.map_coe, Multiset.bind_map, Multiset.map_bind, Face.sides,
      Hinge.sides, Hinge.map, Multiset.map_add, Multiset.map_singleton, Face.map_rot] at he ⊢
    exact he
  rw [extendFaces, extendHinges, ← Multiset.coe_add, ← Multiset.coe_add,
    Multiset.add_bind, Multiset.add_bind, lifted, add_right_comm, T.boundary_incidence]
  ac_rfl

theorem retain_angleSum (H : Hinge ι) : (H.map some).angleSum T.site = H.angleSum s := rfl

theorem extend_ok (hf : ∀ E ∈ fs, (E.map s).Clockwise ∧ (E.map s).Bounded)
    (hh : ∀ H ∈ hs, H.Legal s) (hp : ∀ E ∈ T.oldBoundary, (E.map s).Permanent h) :
    (∀ E ∈ T.extendFaces fs, (E.map T.site).Clockwise ∧ (E.map T.site).Bounded) ∧
    (∀ H ∈ T.extendHinges hs, H.Legal T.site) ∧
    ∀ E ∈ T.boundary, (E.map T.site).Permanent h := by
  obtain ⟨hf', hh', hp'⟩ := T.attachment hp
  simp only [extendFaces, extendHinges, List.forall_mem_append, List.forall_mem_map, retain]
  refine ⟨⟨hf, hf'⟩, ⟨fun H hm => ?_, fun H hm => (hh' H hm).legal⟩, hp'⟩
  obtain ⟨he, ha⟩ := hh H hm
  exact ⟨congrArg (Prod.map some some) he, ha⟩

end RhombusStep

end DelaunayDirect.LowerGP
