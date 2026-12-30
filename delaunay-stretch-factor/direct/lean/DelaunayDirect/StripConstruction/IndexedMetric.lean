module

public import DelaunayDirect.StripConstruction.FanPairAngles

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open SimpleGraph

theorem reflectPt_dist (p q : Pt) : dist (reflectPt p) (reflectPt q) = dist p q := by
  rw [reflectPt, reflectPt, dist_neg_neg, conjPt_dist]

theorem reflectPt_separation (p : Pt) : dist (reflectPt p) p = 2 * |x p| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq_coordinates, mul_pow, sq_abs]
  simp [reflectPt, conjPt, x, y]
  ring

structure IndexedHalf (V : Type*) where
  graph : SimpleGraph V
  point : V → Pt
  label : V → ℝ
  rank : V → ℕ
  top : V
  base : V
  seam : graph.Adj top base
  fixed : ∀ s, s = top ∨ s = base → reflectPt (point s) = point s
  zero : ∀ s, s = top ∨ s = base → label s = 0
  feasible : ∀ u v, graph.Adj u v → |label v - label u| ≤ dist (point u) (point v)
  predecessor : ∀ v, ¬(v = top ∨ v = base) → ∃ u, rank u < rank v ∧ graph.Adj u v ∧
    label v = label u + dist (point u) (point v)

namespace IndexedHalf

variable {V : Type*} (H : IndexedHalf V)

def OnSeam (s : V) : Prop := s = H.top ∨ s = H.base

def weight (u v : V) : ℝ := dist (H.point u) (H.point v)

theorem tight_walk (v : V) :
    ∃ s, H.OnSeam s ∧ ∃ p : H.graph.Walk s v, walkCost H.weight p = H.label v := by
  induction v using (measure H.rank).wf.induction with
  | h v ih =>
    by_cases hv : H.OnSeam v
    · exact ⟨v, hv, .nil, (H.zero v hv).symm⟩
    obtain ⟨u, hu, huv, he⟩ := H.predecessor v hv
    obtain ⟨s, hs, p, hp⟩ := ih u hu
    refine ⟨s, hs, p.append (.cons huv .nil), ?_⟩
    rw [walkCost_append, walkCost_cons, walkCost_nil, add_zero, hp, he, weight]

theorem seam_reachable {s : V} (hs : H.OnSeam s) (v : V) : H.graph.Reachable s v := by
  obtain ⟨t, ht, p, _⟩ := H.tight_walk v
  have hst : H.graph.Reachable s t := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact .rfl
    · exact H.seam.reachable
    · exact H.seam.symm.reachable
    · exact .rfl
  exact hst.trans p.reachable

theorem label_le_pathDist [Finite V] {s : V} (hs : H.OnSeam s) (v : V) :
    H.label v ≤ pathDist H.graph H.weight s v := by
  obtain ⟨p, hp⟩ := exists_shortest_path H.weight (fun _ _ => dist_nonneg)
    (H.seam_reachable hs v)
  have h := label_le_walkCost H.weight H.label
    (fun a b hab => (le_abs_self _).trans (H.feasible a b hab)) p.val
  rwa [H.zero s hs, sub_zero, hp] at h

theorem label_eq_min_pathDist [Finite V] (v : V) :
    H.label v = min (pathDist H.graph H.weight H.top v)
      (pathDist H.graph H.weight H.base v) := by
  refine le_antisymm (le_min (H.label_le_pathDist (.inl rfl) v)
    (H.label_le_pathDist (.inr rfl) v)) ?_
  obtain ⟨s, hs, p, hp⟩ := H.tight_walk v
  have h := (pathDist_le_walkCost H.weight (fun _ _ => dist_nonneg) p).trans_eq hp
  rcases hs with rfl | rfl
  · exact min_le_of_left_le h
  · exact min_le_of_right_le h

abbrev Vertex := V ⊕ {v : V // ¬H.OnSeam v}

def right : V ↪ H.Vertex := Function.Embedding.inl

open Classical in
def left : V ↪ H.Vertex where
  toFun v := if h : H.OnSeam v then H.right v else Sum.inr ⟨v, h⟩
  inj' := by
    apply Function.LeftInverse.injective (g := Sum.elim id Subtype.val)
    intro v
    by_cases h : H.OnSeam v <;> simp [h, right]

theorem left_eq_right_iff (u v : V) :
    H.left u = H.right v ↔ u = v ∧ H.OnSeam u := by
  by_cases h : H.OnSeam u <;> simp [left, right, h]

def doubledPoint : H.Vertex → Pt :=
  Sum.elim H.point (fun v => reflectPt (H.point v.val))

def signedLabel : H.Vertex → ℝ :=
  Sum.elim H.label (fun v => -H.label v.val)

@[simp] theorem doubledPoint_right (v : V) : H.doubledPoint (H.right v) = H.point v := rfl

@[simp] theorem doubledPoint_left (v : V) :
    H.doubledPoint (H.left v) = reflectPt (H.point v) := by
  by_cases h : H.OnSeam v
  · rw [(H.left_eq_right_iff v v).mpr ⟨rfl, h⟩, H.doubledPoint_right, H.fixed v h]
  · simp [left, h, doubledPoint]

@[simp] theorem signedLabel_right (v : V) : H.signedLabel (H.right v) = H.label v := rfl

@[simp] theorem signedLabel_left (v : V) : H.signedLabel (H.left v) = -H.label v := by
  by_cases h : H.OnSeam v
  · rw [(H.left_eq_right_iff v v).mpr ⟨rfl, h⟩, H.signedLabel_right, H.zero v h, neg_zero]
  · simp [left, h, signedLabel]

def doubled : SimpleGraph H.Vertex := H.graph.map H.right ⊔ H.graph.map H.left

def doubledWeight (u v : H.Vertex) : ℝ := dist (H.doubledPoint u) (H.doubledPoint v)

theorem doubled_adj (a b : H.Vertex) :
    H.doubled.Adj a b ↔
      (∃ u v, H.graph.Adj u v ∧ H.right u = a ∧ H.right v = b) ∨
      (∃ u v, H.graph.Adj u v ∧ H.left u = a ∧ H.left v = b) := by
  rw [doubled, sup_adj, map_adj, map_adj]

theorem signed_feasible (a b : H.Vertex) (hab : H.doubled.Adj a b) :
    |H.signedLabel b - H.signedLabel a| ≤ H.doubledWeight a b := by
  rcases (H.doubled_adj a b).mp hab with ⟨u, v, h, rfl, rfl⟩ | ⟨u, v, h, rfl, rfl⟩
  · exact H.feasible u v h
  · rw [H.signedLabel_left, H.signedLabel_left, neg_sub_neg, abs_sub_comm,
      doubledWeight, H.doubledPoint_left, H.doubledPoint_left, reflectPt_dist]
    exact H.feasible u v h

theorem terminal_walk_lower {v : V} (p : H.doubled.Walk (H.left v) (H.right v)) :
    2 * H.label v ≤ walkCost H.doubledWeight p := by
  have h := label_le_walkCost H.doubledWeight H.signedLabel
    (fun a b hab => (le_abs_self _).trans (H.signed_feasible a b hab)) p
  rwa [H.signedLabel_right, H.signedLabel_left, sub_neg_eq_add, ← two_mul] at h

abbrev rightHom : H.graph →g H.doubled where
  toFun := H.right
  map_rel' h := Or.inl (map_adj_apply.mpr h)

abbrev leftHom : H.graph →g H.doubled where
  toFun := H.left
  map_rel' h := Or.inr (map_adj_apply.mpr h)

private theorem walkCost_map (f : H.graph →g H.doubled)
    (hf : ∀ a b, H.doubledWeight (f a) (f b) = H.weight a b)
    {s v : V} (p : H.graph.Walk s v) :
    walkCost H.doubledWeight (p.map f) = walkCost H.weight p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [Walk.map_cons, walkCost_cons, walkCost_cons, hf, ih]

theorem walkCost_right {s v : V} (p : H.graph.Walk s v) :
    walkCost H.doubledWeight (p.map H.rightHom) = walkCost H.weight p :=
  H.walkCost_map H.rightHom (fun _ _ => rfl) p

theorem walkCost_left {s v : V} (p : H.graph.Walk s v) :
    walkCost H.doubledWeight (p.map H.leftHom) = walkCost H.weight p := by
  refine H.walkCost_map H.leftHom (fun a b => ?_) p
  change H.doubledWeight (H.left a) (H.left b) = H.weight a b
  rw [doubledWeight, H.doubledPoint_left, H.doubledPoint_left, reflectPt_dist, weight]

theorem terminal_walk (v : V) :
    ∃ p : H.doubled.Walk (H.left v) (H.right v), walkCost H.doubledWeight p = 2 * H.label v := by
  obtain ⟨s, hs, p, hp⟩ := H.tight_walk v
  have hl : ∃ q : H.doubled.Walk (H.right s) (H.left v),
      walkCost H.doubledWeight q = H.label v := by
    rw [← (H.left_eq_right_iff s s).mpr ⟨rfl, hs⟩]
    exact ⟨p.map H.leftHom, (H.walkCost_left p).trans hp⟩
  obtain ⟨q, hq⟩ := hl
  refine ⟨q.reverse.append (p.map H.rightHom), ?_⟩
  rw [walkCost_append, walkCost_reverse H.doubledWeight (fun _ _ => dist_comm _ _),
    hq, H.walkCost_right, hp, two_mul]

theorem terminal_pathDist [Finite V] (v : V) :
    pathDist H.doubled H.doubledWeight (H.left v) (H.right v) = 2 * H.label v := by
  obtain ⟨p, hp⟩ := H.terminal_walk v
  obtain ⟨q, hq⟩ := exists_shortest_path H.doubledWeight (fun _ _ => dist_nonneg) p.reachable
  exact le_antisymm ((pathDist_le_walkCost H.doubledWeight (fun _ _ => dist_nonneg) p).trans_eq hp)
    ((H.terminal_walk_lower q.val).trans_eq hq)

variable {v : V} (hx : 0 < x (H.point v))

include hx

theorem terminal_separation :
    dist (H.doubledPoint (H.left v)) (H.doubledPoint (H.right v)) = 2 * x (H.point v) := by
  rw [H.doubledPoint_left, H.doubledPoint_right, reflectPt_separation, abs_of_pos hx]

theorem terminal_points_ne : H.doubledPoint (H.left v) ≠ H.doubledPoint (H.right v) := by
  apply dist_pos.mp
  rw [H.terminal_separation hx]
  exact mul_pos two_pos hx

theorem terminal_indices_ne : H.left v ≠ H.right v :=
  fun he => H.terminal_points_ne hx (congrArg H.doubledPoint he)

theorem terminal_ratio [Finite V] :
    pathDist H.doubled H.doubledWeight (H.left v) (H.right v) /
      dist (H.doubledPoint (H.left v)) (H.doubledPoint (H.right v)) = H.label v / x (H.point v) := by
  rw [H.terminal_pathDist, H.terminal_separation hx, mul_div_mul_left _ _ two_ne_zero]

end IndexedHalf
end DelaunayDirect.StripConstruction
