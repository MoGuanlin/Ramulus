module

public import DelaunayStretch.Transfer.ArcEdges

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

variable {S : Finset Pt} {n : ℕ}

theorem abs_d_D_sub_le (D : DelaunayTriangulation S) (z a b : S) :
    |d_D D z a - d_D D z b| ≤ d_D D a b := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨by rw [d_D_comm D a b]; exact d_D_triangle D z b a, d_D_triangle D z a b⟩

theorem Ladder.walk_induction {b : Tag n}
    {motive : ∀ a : Tag n, (graph n).Walk (.inl a) (.inl b) → Prop}
    {a : Tag n} (p : (graph n).Walk (.inl a) (.inl b))
    (nil : motive b .nil)
    (cons : ∀ (a : Tag n) (e : Edge n) (c : Tag n)
      (ha : (graph n).Adj (.inl a) (.inr e)) (hc : (graph n).Adj (.inr e) (.inl c))
      (q : (graph n).Walk (.inl c) (.inl b)), motive c q → motive a (.cons ha (.cons hc q))) :
    motive a p := by
  induction hp : p.length using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    cases p with
    | nil => exact nil
    | @cons _ z _ ha p =>
      cases z with
      | inl _ => cases ha
      | inr e =>
        cases p with
        | @cons _ z _ hc q =>
          cases z with
          | inr _ => cases hc
          | inl c =>
            exact cons a e c ha hc q (ih q.length (by simp [← hp]) q rfl)

namespace DelaunayTriangulation

variable {D : DelaunayTriangulation S} {u v : S}

namespace SegmentOrder

variable (C : D.SegmentOrder u v n)
  (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)

theorem d_D_eq_rung (j : Fin n) :
    d_D D (C.site (.gate j upper)) (C.site (.gate j lower)) =
      (C.chain hu hv hx).weight (.rung j) := by
  rw [d_D_of_adj D _ _ (C.gate_adj j), DiskChain.weight, DiskChain.g, tag_gate, tag_gate]
  rfl

theorem d_D_le_weight (e : Edge n) :
    d_D D (C.site e.left) (C.site e.right) ≤ (C.chain hu hv hx).weight e := by
  cases e with
  | rail i s => exact C.d_D_le_rail hu hv hx i s
  | rung j => exact (C.d_D_eq_rung hu hv hx j).le

theorem d_D_le_P : d_D D u v ≤ (C.chain hu hv hx).P := by
  have h := Ladder.label_le_P _ (C.chain hu hv hx).weight_nonneg
    (fun a => d_D D u (C.site a))
    (fun e => (abs_d_D_sub_le D u _ _).trans (C.d_D_le_weight hu hv hx e))
  simpa only [DiskChain.P, site_source, site_sink, d_D_self, sub_zero] using h

end SegmentOrder

variable (D : DelaunayTriangulation S)

theorem d_D_le_of_aligned_nonadj {U : ℝ} (hU : ChainInequality U)
    (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v) :
    d_D D u v ≤ U * dist u v := by
  have huv : u ≠ v := fun he => hx.ne (congrArg (fun p : S => x p.val) he)
  obtain ⟨n, ⟨C⟩⟩ := D.segment_decomposition huv hs hn
  exact (C.d_D_le_P hu hv hx).trans (hU n (C.chain hu hv hx))

end DelaunayTriangulation
end DelaunayStretch
