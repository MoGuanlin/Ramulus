module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public noncomputable section

namespace DelaunayStretch
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}

def walkCost (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d => w d.fst d.snd).sum

@[simp] theorem walkCost_nil : walkCost w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem walkCost_cons (h : G.Adj u v) (p : G.Walk v z) :
    walkCost w (.cons h p) = w u v + walkCost w p := by
  simp [walkCost]

@[simp] theorem walkCost_append (p : G.Walk u v) (q : G.Walk v z) :
    walkCost w (p.append q) = walkCost w p + walkCost w q := by
  simp [walkCost]

theorem walkCost_reverse (hs : ∀ a b, w a b = w b a) (p : G.Walk u v) :
    walkCost w p.reverse = walkCost w p := by
  simp only [walkCost, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 2
  exact funext fun d => hs d.snd d.fst

theorem label_le_walkCost (f : V → ℝ) (h : ∀ a b, G.Adj a b → f b - f a ≤ w a b)
    (p : G.Walk u v) : f v - f u ≤ walkCost w p := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [walkCost_cons, ← sub_add_sub_cancel (f c) (f b) (f a), add_comm]
    exact add_le_add (h a b hab) ih

theorem walkCost_bypass_le [DecidableEq V] (hw : ∀ a b, 0 ≤ w a b) (p : G.Walk u v) :
    walkCost w p.bypass ≤ walkCost w p := by
  apply (p.darts_bypass_sublist_darts.map (fun d => w d.fst d.snd)).sum_le_sum
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact hw _ _

def pathDist (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf (Set.range fun p : G.Walk u v => walkCost w p)

theorem pathDist_le_walkCost (hw : ∀ a b, 0 ≤ w a b) (p : G.Walk u v) :
    pathDist G w u v ≤ walkCost w p := by
  apply csInf_le _ (Set.mem_range_self p)
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  simpa using label_le_walkCost w (fun _ => 0) (fun a b _ => by simpa using hw a b) q

theorem exists_shortest_path [Finite V] (hw : ∀ a b, 0 ≤ w a b) (h : G.Reachable u v) :
    ∃ p : G.Path u v, walkCost w p.val = pathDist G w u v := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨q, hq⟩ := h.exists_isPath
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_min_image
    (fun p : G.Path u v => walkCost w p.val) ⟨⟨q, hq⟩, Finset.mem_univ _⟩
  refine ⟨p, le_antisymm ?_ (pathDist_le_walkCost w hw p.val)⟩
  apply le_csInf ⟨_, Set.mem_range_self q⟩
  rintro _ ⟨r, rfl⟩
  exact (hp ⟨r.bypass, r.bypass_isPath⟩ (Finset.mem_univ _)).trans (walkCost_bypass_le w hw r)

theorem pathDist_triangle [Finite V] (hw : ∀ a b, 0 ≤ w a b)
    (huv : G.Reachable u v) (hvz : G.Reachable v z) :
    pathDist G w u z ≤ pathDist G w u v + pathDist G w v z := by
  obtain ⟨p, hp⟩ := exists_shortest_path w hw huv
  obtain ⟨q, hq⟩ := exists_shortest_path w hw hvz
  rw [← hp, ← hq, ← walkCost_append]
  exact pathDist_le_walkCost w hw _

theorem pathDist_comm [Finite V] (hw : ∀ a b, 0 ≤ w a b)
    (hs : ∀ a b, w a b = w b a) (h : G.Reachable u v) :
    pathDist G w u v = pathDist G w v u := by
  have aux {a b : V} (hab : G.Reachable a b) : pathDist G w b a ≤ pathDist G w a b := by
    obtain ⟨p, hp⟩ := exists_shortest_path w hw hab
    rw [← hp, ← walkCost_reverse w hs p.val]
    exact pathDist_le_walkCost w hw _
  exact le_antisymm (aux h.symm) (aux h)

end DelaunayStretch
