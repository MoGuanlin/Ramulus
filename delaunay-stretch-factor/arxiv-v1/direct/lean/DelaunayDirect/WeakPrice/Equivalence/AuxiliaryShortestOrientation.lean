module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySides
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ) {a b x y z : B.Vertex}

variable {B p} in
theorem SideAdmissible.sub_eq_walkLength_of_isSubwalk {h : B.Vertex → ℝ}
    (hh : B.SideAdmissible p h) {w : B.H.Walk a b} {v : B.H.Walk x y}
    (hw : h b - h a = B.walkLength p w) (hv : v.IsSubwalk w) :
    h y - h x = B.walkLength p v := by
  obtain ⟨l, r, rfl⟩ := hv
  rw [walkLength_append, walkLength_append] at hw
  refine le_antisymm (abs_sub_le_iff.mp (hh.le_walkLength v)).2 ?_
  linarith only [hw, (abs_sub_le_iff.mp (hh.le_walkLength l)).2,
    (abs_sub_le_iff.mp (hh.le_walkLength r)).2]

variable {w : B.H.Walk B.source z}

theorem sourceLabel_sub_of_isSubwalk (hw : B.walkLength p w = B.sourceLabel p z)
    {v : B.H.Walk x y} (hv : v.IsSubwalk w) :
    B.sourceLabel p y - B.sourceLabel p x = B.walkLength p v :=
  (B.sourceLabel_admissible p).sub_eq_walkLength_of_isSubwalk
    (by rw [sourceLabel_source, sub_zero, hw]) hv

theorem sourceLabel_sub_of_mem_darts (hw : B.walkLength p w = B.sourceLabel p z)
    {d : B.H.Dart} (hd : d ∈ w.darts) :
    B.sourceLabel p d.snd - B.sourceLabel p d.fst = B.edgeLength p d.edge := by
  have h := B.sourceLabel_sub_of_isSubwalk p hw
    ((w.isSubwalk_toWalk_adj_iff_mem_darts).mpr hd)
  simpa only [Adj.toWalk, walkLength_cons, walkLength_nil, add_zero, Dart.edge,
    edgeLength_mk] using h

theorem shortest_iff_sourceLabel_darts (w : B.H.Walk B.source z) :
    B.walkLength p w = B.sourceLabel p z ↔
      ∀ d ∈ w.darts, B.sourceLabel p d.snd - B.sourceLabel p d.fst =
        B.edgeLength p d.edge := by
  refine ⟨fun hw _ hd => B.sourceLabel_sub_of_mem_darts p hw hd, ?_⟩
  suffices ∀ {x y} (v : B.H.Walk x y),
      (∀ d ∈ v.darts, B.sourceLabel p d.snd - B.sourceLabel p d.fst =
        B.edgeLength p d.edge) →
      B.walkLength p v = B.sourceLabel p y - B.sourceLabel p x by
    simpa only [sourceLabel_source, sub_zero] using this w
  intro x y v
  induction v with
  | nil => simp
  | @cons a b c e v ih =>
    intro h
    have he : B.sourceLabel p b - B.sourceLabel p a = dist (p a) (p b) :=
      h ⟨(a, b), e⟩ List.mem_cons_self
    rw [walkLength_cons, ← he, ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      add_comm, sub_add_sub_cancel]

theorem sourceLabel_tight_of_mem_edges (hw : B.walkLength p w = B.sourceLabel p z)
    (he : s(x, y) ∈ w.edges) :
    |B.sourceLabel p x - B.sourceLabel p y| = dist (p x) (p y) := by
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges (w.adj_of_mem_edges he)).mpr he with h | h
  · rw [abs_sub_comm, B.sourceLabel_sub_of_isSubwalk p hw h]
    simp [Adj.toWalk, abs_of_nonneg dist_nonneg]
  · rw [B.sourceLabel_sub_of_isSubwalk p hw h, dist_comm (p x)]
    simp [Adj.toWalk, abs_of_nonneg dist_nonneg]

def Forward (d : B.H.Dart) : Prop :=
  toLex (B.sourceLabel p d.fst, d.fst) < toLex (B.sourceLabel p d.snd, d.snd)

theorem forward_iff (d : B.H.Dart) :
    B.Forward p d ↔ B.sourceLabel p d.fst < B.sourceLabel p d.snd ∨
      B.sourceLabel p d.fst = B.sourceLabel p d.snd ∧ d.fst < d.snd :=
  Prod.Lex.toLex_lt_toLex

theorem forward_symm_iff (d : B.H.Dart) : B.Forward p d.symm ↔ ¬ B.Forward p d := by
  unfold Forward
  refine ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) ?_⟩
  exact fun he => d.snd_ne_fst (congrArg (fun t : ℝ ×ₗ B.Vertex => (ofLex t).2) he)

theorem existsUnique_forward (e : B.H.edgeSet) :
    ∃! d : B.H.Dart, d.edge = e.val ∧ B.Forward p d := by
  apply existsUnique_of_exists_of_unique
  · obtain ⟨⟨x, y⟩, hxy⟩ := e
    let d : B.H.Dart := ⟨(x, y), hxy⟩
    by_cases hd : B.Forward p d
    · exact ⟨d, rfl, hd⟩
    · exact ⟨d.symm, d.edge_symm, (B.forward_symm_iff p d).mpr hd⟩
  · rintro d f ⟨hd, h⟩ ⟨hf, h'⟩
    rcases (dart_edge_eq_iff d f).mp (hd.trans hf.symm) with he | rfl
    · exact he
    · exact ((B.forward_symm_iff p f).mp h h').elim

def orient (e : B.H.edgeSet) : B.H.Dart := (B.existsUnique_forward p e).choose

theorem orient_eq_iff (e : B.H.edgeSet) (d : B.H.Dart) :
    B.orient p e = d ↔ d.edge = e.val ∧ B.Forward p d :=
  (B.existsUnique_forward p e).choose_eq_iff

@[simp] theorem edge_orient (e : B.H.edgeSet) : (B.orient p e).edge = e.val :=
  ((B.orient_eq_iff p e _).mp rfl).1

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n) {x y : D.boundary.Vertex}
  {w : D.boundary.H.Walk D.boundary.source x} {d : D.boundary.H.Dart}

theorem sourceLabel_lt_of_mem_darts
    (hw : D.boundary.walkLength D.develop w = D.boundary.sourceLabel D.develop x)
    (hd : d ∈ w.darts) :
    D.boundary.sourceLabel D.develop d.fst < D.boundary.sourceLabel D.develop d.snd :=
  sub_pos.mp ((D.edgeLength_pos d.edge_mem).trans_eq
    (D.boundary.sourceLabel_sub_of_mem_darts D.develop hw hd).symm)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
