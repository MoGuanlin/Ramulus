module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.CoreModel
import Mathlib.Algebra.Order.Group.MinMax

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

structure WeightedGraph (X : Type) where
  graph : SimpleGraph X
  weight : Sym2 X → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  connected : graph.Connected

namespace WeightedGraph

variable {X : Type} (G : WeightedGraph X) {x y z : X}

def walkLength (w : G.graph.Walk x y) : ℝ := (w.edges.map G.weight).sum

@[simp] theorem walkLength_nil (x : X) : G.walkLength (.nil : G.graph.Walk x x) = 0 := rfl

@[simp] theorem walkLength_cons (h : G.graph.Adj x y) (w : G.graph.Walk y z) :
    G.walkLength (w.cons h) = G.weight s(x, y) + G.walkLength w := rfl

@[simp] theorem walkLength_append (w : G.graph.Walk x y) (v : G.graph.Walk y z) :
    G.walkLength (w.append v) = G.walkLength w + G.walkLength v := by
  simp [walkLength, SimpleGraph.Walk.edges_append]

@[simp] theorem walkLength_reverse (w : G.graph.Walk x y) :
    G.walkLength w.reverse = G.walkLength w := by
  simp [walkLength, SimpleGraph.Walk.edges_reverse]

theorem walkLength_nonneg (w : G.graph.Walk x y) : 0 ≤ G.walkLength w := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (G.nonneg _) ih

theorem walkLength_bypass_le [DecidableEq X] (w : G.graph.Walk x y) :
    G.walkLength w.bypass ≤ G.walkLength w := by
  apply (w.edges_bypass_sublist_edges.map G.weight).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact G.nonneg e

def d_G (x y : X) : ℝ := sInf (Set.range fun w : G.graph.Walk x y => G.walkLength w)

def Admissible (f : X → ℝ) : Prop :=
  ∀ ⦃x y⦄, G.graph.Adj x y → |f x - f y| ≤ G.weight s(x, y)

theorem le_walkLength {f : X → ℝ} (hf : G.Admissible f) (w : G.graph.Walk x y) :
    |f x - f y| ≤ G.walkLength w := by
  induction w with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hf e) ih)

theorem d_G_le_walkLength (w : G.graph.Walk x y) : G.d_G x y ≤ G.walkLength w := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact G.walkLength_nonneg v

theorem d_G_le_weight (h : G.graph.Adj x y) : G.d_G x y ≤ G.weight s(x, y) := by
  simpa [SimpleGraph.Adj.toWalk] using G.d_G_le_walkLength h.toWalk

variable [Fintype X]

theorem exists_shortest_path (x y : X) :
    ∃ w : G.graph.Path x y, G.walkLength w.val = G.d_G x y := by
  classical
  obtain ⟨v⟩ := G.connected x y
  have : Nonempty (G.graph.Path x y) := ⟨v.toPath⟩
  obtain ⟨w, hw⟩ := Finite.exists_min (fun p : G.graph.Path x y => G.walkLength p.val)
  refine ⟨w, le_antisymm (le_csInf ⟨_, v, rfl⟩ ?_) (G.d_G_le_walkLength w.val)⟩
  rintro _ ⟨u, rfl⟩
  exact (hw u.toPath).trans (G.walkLength_bypass_le u)

theorem d_G_nonneg (x y : X) : 0 ≤ G.d_G x y := by
  obtain ⟨w, hw⟩ := G.exists_shortest_path x y
  exact (G.walkLength_nonneg w.val).trans_eq hw

@[simp] theorem d_G_self (x : X) : G.d_G x x = 0 :=
  le_antisymm (G.d_G_le_walkLength (.nil : G.graph.Walk x x)) (G.d_G_nonneg x x)

theorem d_G_comm (x y : X) : G.d_G x y = G.d_G y x := by
  have h (a b : X) : G.d_G a b ≤ G.d_G b a := by
    obtain ⟨w, hw⟩ := G.exists_shortest_path b a
    simpa [hw] using G.d_G_le_walkLength w.val.reverse
  exact le_antisymm (h x y) (h y x)

theorem d_G_triangle (x y z : X) : G.d_G x z ≤ G.d_G x y + G.d_G y z := by
  obtain ⟨w, hw⟩ := G.exists_shortest_path x y
  obtain ⟨v, hv⟩ := G.exists_shortest_path y z
  simpa [hw, hv] using G.d_G_le_walkLength (w.val.append v.val)

theorem le_d_G {f : X → ℝ} (hf : G.Admissible f) (x y : X) :
    |f x - f y| ≤ G.d_G x y := by
  obtain ⟨w, hw⟩ := G.exists_shortest_path x y
  exact (G.le_walkLength hf w.val).trans_eq hw

theorem admissible_d_G (p : X) : G.Admissible (G.d_G p) := by
  intro x y e
  have h := G.d_G_triangle p y x
  rw [G.d_G_comm y x] at h
  refine le_trans (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (G.d_G_le_weight e)
  · linarith only [h]
  · linarith only [G.d_G_triangle p x y]

theorem d_G_le_iff_labels {r : ℝ} :
    G.d_G x y ≤ r ↔ ∀ f, G.Admissible f → |f x - f y| ≤ r := by
  refine ⟨fun h _ hf => (G.le_d_G hf x y).trans h, fun h => ?_⟩
  simpa [abs_of_nonneg (G.d_G_nonneg x y)] using h _ (G.admissible_d_G x)

end WeightedGraph

namespace Core

variable {b n : ℕ} (C : Core b n)

def weighted : WeightedGraph (Vertex n) :=
  ⟨C.graph, C.weight, fun e => zero_le_one.trans (C.one_le_weight e), C.connected⟩

abbrev walkLength {x y : Vertex n} (w : C.graph.Walk x y) := C.weighted.walkLength w
abbrev d_G := C.weighted.d_G
abbrev Admissible := C.weighted.Admissible

theorem exists_shortest_path (x y : Vertex n) :
    ∃ w : C.graph.Path x y, C.walkLength w.val = C.d_G x y :=
  C.weighted.exists_shortest_path x y

theorem d_G_le_iff_labels {x y : Vertex n} {r : ℝ} :
    C.d_G x y ≤ r ↔ ∀ f, C.Admissible f → |f x - f y| ≤ r :=
  C.weighted.d_G_le_iff_labels

theorem admissible_iff (f : Vertex n → ℝ) :
    C.Admissible f ↔
      (∀ j, |f (C.endpoint j false) - f (C.endpoint j true)| ≤ C.L j) ∧
      (∀ i, |f (C.moving i) - f (.inr i)| ≤ 1) := by
  let gap := Sym2.lift ⟨fun x y => |f x - f y|, fun _ _ => abs_sub_comm _ _⟩
  constructor
  · intro h
    exact ⟨fun j => (h (C.adj_active j)).trans_eq (C.weight_active j),
      fun i => (h (C.adj_unit i)).trans_eq (C.weight_unit i)⟩
  · rintro ⟨ha, hu⟩ x y h
    have he : s(x, y) ∈ C.graph.edgeSet := h
    rw [edgeSet] at he
    change gap s(x, y) ≤ C.weight s(x, y)
    rcases he with ⟨j, hj⟩ | ⟨i, hi⟩
    · rw [← hj, weight_active]; exact ha j
    · rw [← hi, weight_unit]; exact hu i

private def leftEnd : Fin (n + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 fun i a =>
    if C.move i then a else a + C.L i.castSucc - C.L i.succ

private def level (j : Fin (n + 1)) (a : Bool) : ℝ :=
  if a then C.leftEnd j + C.L j else C.leftEnd j

private def lineLabel : Vertex n → ℝ :=
  Sum.elim (C.level 0) (fun i => C.level i.succ (C.move i))

private theorem lineLabel_endpoint (j : Fin (n + 1)) (a : Bool) :
    C.lineLabel (C.endpoint j a) = C.level j a := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [endpoint_succ]
    split
    · subst a; rfl
    · rw [ih]
      cases a <;> cases hm : C.move i <;> simp_all [level, leftEnd, Fin.induction_succ]

private theorem lineLabel_gap (j : Fin (n + 1)) :
    |C.lineLabel (C.endpoint j false) - C.lineLabel (C.endpoint j true)| = C.L j := by
  rw [lineLabel_endpoint, lineLabel_endpoint, abs_sub_comm]
  simp [level, abs_of_pos ((R_pos b).trans_le (C.hL j).1)]

theorem d_G_active (j : Fin (n + 1)) :
    C.d_G (C.endpoint j false) (C.endpoint j true) = C.L j := by
  have h : C.Admissible C.lineLabel := by
    refine (C.admissible_iff _).mpr ⟨fun k => (C.lineLabel_gap k).le, fun i => ?_⟩
    have hd := abs_dist_sub_le (C.face i).old (C.face i).fresh 0
    rw [(C.face_lengths i).1, (C.face_lengths i).2, (C.face i).exposed_edge.1] at hd
    rw [moving, lineLabel_endpoint, ← C.endpoint_move i, lineLabel_endpoint]
    cases hm : C.move i <;> simp [level, leftEnd, Fin.induction_succ, hm]
    · rw [abs_sub_le_iff] at hd ⊢
      constructor <;> linarith only [hd]
    · exact hd
  exact le_antisymm ((C.weighted.d_G_le_weight (C.adj_active j)).trans_eq (C.weight_active j))
    ((C.lineLabel_gap j).symm.trans_le (C.weighted.le_d_G h _ _))

def maxLabel (k : ℝ) (v : Vertex n) : ℝ :=
  min (C.d_G (.inl false) v) (C.L 0 * k + C.d_G (.inl true) v)

theorem maxLabel_isGreatest {k : ℝ} (hk : k ∈ Set.Icc (-1) 1) :
    IsGreatest {f | C.Admissible f ∧ f (.inl false) = 0 ∧ f (.inl true) = C.L 0 * k}
      (C.maxLabel k) := by
  have hL := (R_pos b).le.trans (C.hL 0).1
  have hd : C.weighted.d_G (.inl false) (.inl true) = C.L 0 := C.d_G_active 0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y h
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [add_sub_add_left_eq_sub]
    exact max_le (C.weighted.admissible_d_G _ h) (C.weighted.admissible_d_G _ h)
  · rw [maxLabel, d_G, C.weighted.d_G_self, C.weighted.d_G_comm, hd, min_eq_left]
    linarith only [mul_le_mul_of_nonneg_left hk.1 hL]
  · rw [maxLabel, d_G, hd, C.weighted.d_G_self, add_zero, min_eq_right]
    exact mul_le_of_le_one_right hL hk.2
  · rintro f ⟨hf, h₀, h₁⟩ v
    have ha := (abs_sub_le_iff.mp (C.weighted.le_d_G hf (.inl false) v)).2
    have hb := (abs_sub_le_iff.mp (C.weighted.le_d_G hf (.inl true) v)).2
    rw [h₀, sub_zero] at ha
    rw [h₁] at hb
    exact le_min ha (sub_le_iff_le_add'.mp hb)

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
