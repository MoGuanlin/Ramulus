module

public import DelaunayDirect.LowerGP.CoreReflection
import Mathlib.Data.Finset.Card

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

variable {h : ℝ} {n : ℕ}

theorem Face.Walk.vertices {α : Type*} {u v : α} {fs : List (Face α)}
    (p : Face.Walk u fs v) : u :: fs.map Face.dst = fs.map Face.src ++ [v] := by
  induction p with
  | nil => rfl
  | cons F _ ih => exact congrArg (F.src :: ·) ih

namespace CoreStrip

variable (S : CoreStrip n)

theorem rightFace_sides (G : Face (Fin n)) :
    G.sides.map S.rightFace = (S.rightFace G).sides := by
  simp only [Face.sides, Multiset.map_add, Multiset.map_singleton]
  rfl

theorem leftFace_sides (G : Face (Fin n)) :
    G.sides.map S.leftFace = (S.leftFace G).sides := by
  simp only [Face.sides, Multiset.map_add, Multiset.map_singleton]
  exact add_right_comm _ _ _

theorem coreFaces_sides :
    (S.coreFaces : Multiset (Face S.Vertex)).bind Face.sides =
      ((S.faces : Multiset (Face (Fin n))).bind Face.sides).map S.rightFace +
      ((S.faces : Multiset (Face (Fin n))).bind Face.sides).map S.leftFace := by
  simp only [coreFaces, ← Multiset.coe_add, ← Multiset.map_coe, Multiset.add_bind,
    Multiset.bind_map, Multiset.map_bind, rightFace_sides, leftFace_sides]

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem core_partition :
    (S.coreFaces : Multiset (Face S.Vertex)).bind Face.sides =
      ↑S.coreBoundary + (S.coreHinges : Multiset (Hinge S.Vertex)).bind Hinge.sides := by
  have hp := V.partition
  unfold Partition at hp
  rw [S.coreFaces_sides, hp, S.boundary_eq, ← Multiset.coe_add, Multiset.coe_singleton]
  simp only [coreBoundary, leftBoundary, List.map_reverse, coreHinges, ← Multiset.coe_add,
    ← Multiset.map_coe, Multiset.coe_reverse, ← Multiset.cons_coe, Multiset.add_bind,
    Multiset.cons_bind, Multiset.bind_map, Multiset.map_bind, Hinge.sides, rightHinge,
    leftHinge, centralHinge, Multiset.map_add, Multiset.map_singleton]
  ac_rfl

theorem apex_ne_central {G : Face (Fin n)} (hG : G ∈ S.faces) :
    G.apex ≠ S.central.src ∧ G.apex ≠ S.central.dst := by
  have hn := List.nodup_finRange n
  rw [← V.creation, List.nodup_cons, List.nodup_cons] at hn
  have ha := List.mem_map_of_mem (f := Face.apex) hG
  exact ⟨fun e => hn.2.1 (e ▸ ha), fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ ha))⟩

theorem hinge_before_exit {H : Hinge (Fin n)} (hH : H ∈ S.hinges) :
    ∃ G ∈ S.faces, G.Exits H.before := by
  obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_append_left [S.active]
    (List.mem_map_of_mem (f := Hinge.before) hH))
  have hlt : i.val < S.faces.length := V.exits.length_eq.symm ▸ i.isLt
  exact ⟨_, List.get_mem _ ⟨i, hlt⟩, hi ▸ V.exits.get hlt i.isLt⟩

theorem central_sides :
    ((S.faces : Multiset (Face (Fin n))).bind Face.sides).filter
      (fun G => G.edge = S.central.edge ∨ G.edge = S.central.edge.swap) = {S.central} := by
  let p := fun G : Face (Fin n) => G.edge = S.central.edge ∨ G.edge = S.central.edge.swap
  have exits (G) (hG : G ∈ S.faces) : ¬p G.rot ∧ ¬p G.rot.rot := by
    obtain ⟨hs, hd⟩ := V.apex_ne_central hG
    simp [p, Face.edge, Face.rot, hs, hd]
  have next : (S.hinges.map Hinge.after : Multiset (Face (Fin n))).filter p = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro G hG
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hG)
    obtain ⟨F, hF, hf⟩ := V.hinge_before_exit hH
    have hn : ¬p H.before := by
      rcases hf with e | e <;> rw [← e]
      · exact (exits F hF).1
      · exact (exits F hF).2
    rw [show p H.after ↔ p H.before by
      simp only [p, (V.legal H hH).1, Prod.swap_eq_iff_eq_swap, Prod.swap_swap, or_comm]]
    exact hn
  change Multiset.filter p _ = _
  calc
    _ = (S.faces : Multiset (Face (Fin n))).filter p := by
      rw [Multiset.filter_bind, Multiset.filter_eq_bind]
      apply Multiset.bind_congr
      intro G hG
      obtain ⟨h₁, h₂⟩ := exits G (Multiset.mem_coe.mp hG)
      simp only [Face.sides, Multiset.filter_add, Multiset.filter_singleton, h₁, h₂,
        ite_false, Multiset.empty_eq_zero, add_zero]
    _ = {S.central} := by
      rw [← V.entries, ← Multiset.cons_coe,
        Multiset.filter_cons_of_pos _ (show p S.central from Or.inl rfl), next]
      rfl

theorem core_central_sides :
    ((S.coreFaces : Multiset (Face S.Vertex)).bind Face.sides).filter
      (fun G => G.edge = S.centralHinge.before.edge ∨ G.edge = S.centralHinge.after.edge) =
      S.centralHinge.sides := by
  rw [S.coreFaces_sides, Multiset.filter_add, Multiset.filter_map, Multiset.filter_map]
  change _ = {S.rightFace S.central} + {S.leftFace S.central}
  congr 1
  · rw [← Multiset.map_singleton S.rightFace S.central, ← V.central_sides]
    apply congrArg (Multiset.map _)
    apply Multiset.filter_congr
    intro G _
    simp only [Function.comp_apply, centralHinge, leftFace, rightFace, Face.edge, Face.map,
      Face.flip, leftIdx_src, leftIdx_dst, Prod.mk.injEq, S.rightIdx_injective.eq_iff,
      Prod.swap_prod_mk]
  · rw [← Multiset.map_singleton S.leftFace S.central, ← V.central_sides]
    apply congrArg (Multiset.map _)
    apply Multiset.filter_congr
    intro G _
    simp only [Function.comp_apply, centralHinge, leftFace, rightFace, Face.edge, Face.map,
      Face.flip, ← leftIdx_src, ← leftIdx_dst, Prod.mk.injEq, S.leftIdx_injective.eq_iff,
      Prod.swap_prod_mk, and_comm, or_comm]

end Valid

theorem coreBoundary_src :
    S.coreBoundary.map Face.src = (S.rightBoundary.map Face.src).map S.rightIdx ++
      (S.rightBoundary.map Face.dst).reverse.map S.leftIdx := by
  simp only [coreBoundary, leftBoundary, List.map_append, List.map_reverse, List.map_map]
  rfl

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem rightBoundary_vertices :
    (S.rightBoundary.map Face.src ++ [S.central.src]).Perm (List.finRange n) ∧
    (S.central.dst :: S.rightBoundary.map Face.dst).Perm (List.finRange n) := by
  rw [V.rightBoundary_walk.vertices, and_self]
  simpa only [S.boundary_eq, List.map_append, List.map_cons, List.map_nil] using V.vertices

theorem mem_coreBoundary_src (v : S.Vertex) : v ∈ S.coreBoundary.map Face.src := by
  rw [coreBoundary_src, List.mem_append]
  have left (i : Fin n) (hi : i ≠ S.central.dst) :
      S.leftIdx i ∈ (S.rightBoundary.map Face.dst).reverse.map S.leftIdx := by
    have hm := V.rightBoundary_vertices.2.mem_iff.mpr (List.mem_finRange i)
    exact List.mem_map_of_mem (List.mem_reverse.mpr ((List.mem_cons.mp hm).resolve_left hi))
  rcases S.vertex_cases v with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · have hm := V.rightBoundary_vertices.1.mem_iff.mpr (List.mem_finRange i)
    rcases List.mem_append.mp hm with hu | hb
    · exact Or.inl (List.mem_map_of_mem hu)
    · rw [List.mem_singleton.mp hb, ← S.leftIdx_src]
      exact Or.inr (left _ V.central_ne)
  · exact Or.inr (left _ fun e => hi (.inr e))

theorem core_counts :
    S.coreBoundary.length = 2 * (n - 1) ∧ S.coreFaces.length = 2 * (n - 2) ∧
    S.coreHinges.length = 2 * (n - 2) - 1 := by
  obtain ⟨hf, hh, hb, _⟩ := V.counts
  rw [S.boundary_eq, List.length_append, List.length_singleton] at hb
  simp only [coreBoundary, leftBoundary, coreFaces, coreHinges, List.length_append,
    List.length_map, List.length_reverse, List.length_cons]
  omega

theorem coreBoundary_length : S.coreBoundary.length = Fintype.card S.Vertex := by
  rw [V.core_counts.1, V.card_vertex]
  have := V.counts.1
  omega

theorem four_le_coreBoundary_length : 4 ≤ S.coreBoundary.length := by
  rw [V.core_counts.1]
  obtain ⟨hf, hh, _⟩ := V.counts
  omega

theorem coreBoundary_toFinset : (S.coreBoundary.map Face.src).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (V.mem_coreBoundary_src v)

theorem coreBoundary_nodup : (S.coreBoundary.map Face.src).Nodup := by
  rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, V.coreBoundary_toFinset,
    Finset.card_univ, List.length_map, V.coreBoundary_length]

end Valid

end CoreStrip

end DelaunayDirect.LowerGP
