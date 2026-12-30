module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.GraphDistance
import Mathlib.Algebra.Order.Group.MinMax

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

namespace FanCap

variable {b : ℕ} {X : Type} {F : FanCap b} {G : WeightedGraph X}

abbrev WithFan (F : FanCap b) (X : Type) := X ⊕ Fin (F.J - 1)

structure Base (F : FanCap b) (G : WeightedGraph X) where
  u : X
  v : X
  adj : G.graph.Adj u v
  length_eq : G.weight s(u, v) = F.L

namespace Base

variable (B : F.Base G)

def Adj : F.WithFan X → F.WithFan X → Prop
  | .inl x, .inl y => G.graph.Adj x y
  | .inl x, .inr i | .inr i, .inl x => x = B.u ∨ x = B.v ∧ i.val + 2 = F.J
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

def graph : SimpleGraph (F.WithFan X) where
  Adj := B.Adj
  symm := by
    constructor
    rintro (x | i) (y | j) h
    · exact (show G.graph.Adj x y from h).symm
    · exact h
    · exact h
    · exact Or.symm h
  loopless := by
    constructor
    rintro (x | i) <;> simp [Adj]

theorem connected : B.graph.Connected := by
  apply B.graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl B.u, ?_⟩
  rintro (x | i)
  · let f : SimpleGraph.Hom G.graph B.graph := ⟨Sum.inl, fun h => h⟩
    exact (G.connected B.u x).map f
  · exact (show B.graph.Adj (.inl B.u) (.inr i) from Or.inl rfl).reachable

def InFan : F.WithFan X → Prop
  | .inl x => x = B.u ∨ x = B.v
  | .inr _ => True

open Classical in
def develop : F.WithFan X → Point
  | .inl x => if x = B.v then F.point F.J else 0
  | .inr i => F.point (i.val + 1)

theorem develop_u : B.develop (.inl B.u) = 0 := by simp [develop, B.adj.ne]
theorem develop_v : B.develop (.inl B.v) = F.point F.J := by simp [develop]

def cost (x y : F.WithFan X) : ℝ :=
  match x, y with
  | .inl a, .inl c => G.weight s(a, c)
  | _, _ => dist (B.develop x) (B.develop y)

def attach : WeightedGraph (F.WithFan X) where
  graph := B.graph
  weight := Sym2.lift ⟨B.cost, by
    rintro (x | i) (y | j)
    · exact congrArg G.weight Sym2.eq_swap
    all_goals exact dist_comm _ _⟩
  nonneg := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      change 0 ≤ B.cost x y
      cases x <;> cases y
      · exact G.nonneg _
      all_goals exact dist_nonneg
  connected := B.connected

theorem dist_le_weight {x y : F.WithFan X} (hx : B.InFan x) (hy : B.InFan y) :
    dist (B.develop x) (B.develop y) ≤ B.attach.weight s(x, y) := by
  change _ ≤ B.cost x y
  cases x <;> cases y <;> try exact le_rfl
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa [cost] using G.nonneg s(B.u, B.u)
  · rw [cost, B.develop_u, B.develop_v, dist_comm, F.dist_base, B.length_eq]
  · rw [cost, Sym2.eq_swap, B.length_eq, B.develop_v, B.develop_u, F.dist_base]
  · simpa [cost] using G.nonneg s(B.v, B.v)

def fanBound (f : X → ℝ) (p : Point) : ℝ :=
  min (f B.u + dist p 0) (f B.v + dist p (F.point F.J))

def extendLabel (f : X → ℝ) : F.WithFan X → ℝ :=
  Sum.elim f fun i => B.fanBound f (F.point (i.val + 1))

private theorem extend_on_fan {f : X → ℝ} (hf : G.Admissible f)
    {x : F.WithFan X} (hx : B.InFan x) : B.extendLabel f x = B.fanBound f (B.develop x) := by
  have h := hf B.adj
  rw [B.length_eq, abs_sub_le_iff] at h
  cases x with
  | inr => rfl
  | inl x =>
    rcases hx with rfl | rfl
    · rw [B.develop_u, fanBound, dist_self, add_zero, dist_comm, F.dist_base,
        min_eq_left (sub_le_iff_le_add'.mp h.1)]
      rfl
    · rw [B.develop_v, fanBound, dist_self, add_zero, F.dist_base,
        min_eq_right (sub_le_iff_le_add'.mp h.2)]
      rfl

theorem admissible_extend {f : X → ℝ} (hf : G.Admissible f) :
    B.attach.Admissible (B.extendLabel f) := by
  intro x y e
  have fan (hx : B.InFan x) (hy : B.InFan y) :
      |B.extendLabel f x - B.extendLabel f y| ≤ B.attach.weight s(x, y) := by
    rw [B.extend_on_fan hf hx, B.extend_on_fan hf hy, fanBound, fanBound]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact (max_le (abs_dist_sub_le _ _ _) (abs_dist_sub_le _ _ _)).trans (B.dist_le_weight hx hy)
  cases x <;> cases y
  · exact hf e
  · exact fan (Or.imp_right And.left e) trivial
  · exact fan trivial (Or.imp_right And.left e)
  · exact fan trivial trivial

theorem d_G_inl [Fintype X] (x y : X) :
    B.attach.d_G (.inl x) (.inl y) = G.d_G x y := by
  apply le_antisymm
  · apply B.attach.d_G_le_iff_labels.mpr
    intro f hf
    exact G.le_d_G (f := fun a => f (.inl a)) (fun _ _ e => hf e) x y
  · apply G.d_G_le_iff_labels.mpr
    intro f hf
    exact B.attach.le_d_G (B.admissible_extend hf) (.inl x) (.inl y)

end Base

end FanCap

namespace Core

variable {b n : ℕ} (P : Core b (n + 1))

def initialBase : P.initialCap.Base P.weighted :=
  ⟨P.endpoint 0 false, P.endpoint 0 true, P.adj_active 0, P.weight_active 0⟩

def finalBase : P.finalCap.Base P.initialBase.attach :=
  ⟨.inl (P.endpoint (Fin.last _) false), .inl (P.endpoint (Fin.last _) true),
    P.adj_active (Fin.last _), P.weight_active (Fin.last _)⟩

abbrev CappedVertex := P.finalCap.WithFan (P.initialCap.WithFan (Vertex (n + 1)))

def cappedGraph : WeightedGraph P.CappedVertex := P.finalBase.attach

def oldVertex (x : Vertex (n + 1)) : P.CappedVertex := .inl (.inl x)

theorem oldVertex_injective : Function.Injective P.oldVertex :=
  Sum.inl_injective.comp Sum.inl_injective

theorem card_cappedVertex_lt : Fintype.card P.CappedVertex < vertexLimit b := by
  simpa only [CappedVertex, FanCap.WithFan, Vertex, Fintype.card_sum, Fintype.card_fin]
    using P.capped_vertex_count_lt

theorem capped_d_G (x y : Vertex (n + 1)) :
    P.cappedGraph.d_G (P.oldVertex x) (P.oldVertex y) = P.d_G x y :=
  (P.finalBase.d_G_inl (.inl x) (.inl y)).trans (P.initialBase.d_G_inl x y)

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
