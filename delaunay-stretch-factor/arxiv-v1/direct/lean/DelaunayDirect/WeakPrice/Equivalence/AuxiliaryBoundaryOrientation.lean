module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCellCirculations
public import DelaunayDirect.UpperDirect.TerminalCyclicSeparation
import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open SimpleGraph TerminalRefinement

variable {n : ℕ}

namespace BoundaryLists

open Set

variable (B : BoundaryLists n) {a b x y : B.Vertex}

private theorem not_oppositeArcs_boundary (z x y : B.Vertex) :
    ¬ OppositeArcs z (z + 1) x y := by
  have hsize : 1 < B.L + B.U := Nat.add_le_add B.L_pos B.U_pos
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc,
    Fin.lt_def, Fin.le_def, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hsize]
  split <;> omega

private theorem not_oppositeArcs_nested {i j : Fin n} (h : i < j) :
    ¬ OppositeArcs (B.joinLower i) (B.joinUpper i) (B.joinLower j) (B.joinUpper j) := by
  obtain ⟨hl, hm, hu, _⟩ := B.joiningSides_nested h
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact h (mem_uIcc_of_le (hl.trans hm.le) hu)
  · exact h (mem_uIcc_of_le hl (hm.le.trans hu))

theorem not_oppositeArcs_of_adj (hab : B.H.Adj a b) (hxy : B.H.Adj x y) :
    ¬ OppositeArcs a b x y := by
  intro h
  rcases (B.mem_edges_iff _).mp ((B.adj_iff _ _).mp hab) with ⟨z, hz⟩ | ⟨i, hi⟩
  · exact B.not_oppositeArcs_boundary z x y (h.of_pair hz.symm)
  rcases (B.mem_edges_iff _).mp ((B.adj_iff _ _).mp hxy) with ⟨z, hz⟩ | ⟨j, hj⟩
  · exact B.not_oppositeArcs_boundary z a b (h.cross.of_pair hz.symm)
  have ho := (h.of_pair hi.symm).cross.of_pair hj.symm
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact B.not_oppositeArcs_nested hij ho.cross
  · exact ho.distinct.1 rfl
  · exact B.not_oppositeArcs_nested hji ho

private theorem exists_dart_oppositeArcs (q : B.H.Walk x y)
    (ha : a ∉ q.support) (hb : b ∉ q.support) (ho : OppositeArcs a b x y) :
    ∃ d ∈ q.darts, OppositeArcs a b d.fst d.snd := by
  have inside {v : B.Vertex} (hv : v ∈ q.support) (h : v ∈ uIcc a b) : v ∈ uIoo a b := by
    have hva : v ≠ a := fun e => ha (e ▸ hv)
    have hvb : v ≠ b := fun e => hb (e ▸ hv)
    rcases mem_uIcc.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact mem_uIoo_of_lt (hl.lt_of_ne hva.symm) (hr.lt_of_ne hvb)
    · exact mem_uIoo_of_gt (hl.lt_of_ne hvb.symm) (hr.lt_of_ne hva)
  rcases ho with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := q.exists_boundary_dart (uIcc a b) (uIoo_subset_uIcc_self hx) hy
    exact ⟨d, hd, .inl ⟨inside (q.dart_fst_mem_support_of_mem_darts hd) h₁, h₂⟩⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := q.exists_boundary_dart (uIcc a b)ᶜ hx
      (notMem_compl_iff.mpr (uIoo_subset_uIcc_self hy))
    exact ⟨d, hd, .inr ⟨inside (q.dart_snd_mem_support_of_mem_darts hd)
      (notMem_compl_iff.mp h₂), h₁⟩⟩

theorem not_oppositeArcs_of_disjoint {p : B.H.Walk a b} {q : B.H.Walk x y}
    (hd : p.support.Disjoint q.support) : ¬ OppositeArcs a b x y := by
  intro ho
  obtain ⟨d, hdq, h⟩ := B.exists_dart_oppositeArcs q
    (hd p.start_mem_support) (hd p.end_mem_support) ho
  obtain ⟨e, _, he⟩ := B.exists_dart_oppositeArcs p
    (hd.symm (q.dart_fst_mem_support_of_mem_darts hdq))
    (hd.symm (q.dart_snd_mem_support_of_mem_darts hdq)) h.cross
  exact B.not_oppositeArcs_of_adj d.adj e.adj he

variable (P : B.H.Path B.source B.target)

private theorem not_reverse_of_order (hab : B.H.Adj a b)
    (ho : B.source ≠ a → b ≠ B.target → OppositeArcs B.source b a B.target) :
    ¬ hab.symm.toWalk.IsSubwalk P.val := by
  rintro ⟨p, q, he⟩
  have hp := P.property
  rw [he, ← Walk.append_assoc] at hp
  change (p.append (q.cons hab.symm)).IsPath at hp
  have hd := hp.disjoint_support_of_append Walk.not_nil_cons
  rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons] at hd
  have hne := List.disjoint_iff_ne.mp hd
  exact B.not_oppositeArcs_of_disjoint hd (ho
    (hne _ p.start_mem_support _ q.start_mem_support)
    (hne _ p.end_mem_support _ q.end_mem_support))

theorem lower_step_not_reverse (i : Fin B.L) :
    ¬ (B.adj_lower i).symm.toWalk.IsSubwalk P.val := by
  refine B.not_reverse_of_order P (B.adj_lower i) ?_
  intro hs ht
  have ha : B.source < B.lower i.castSucc := lt_of_le_of_ne (Fin.zero_le _) hs
  have hb : B.lower i.succ < B.target :=
    lt_of_le_of_ne (B.strictMono_lower.monotone i.succ.le_last) ht
  exact .inl ⟨mem_uIoo_of_lt ha (B.strictMono_lower i.castSucc_lt_succ),
    notMem_uIcc_of_gt B.source_lt_target hb⟩

theorem upper_step_not_reverse (i : Fin B.U) :
    ¬ (B.adj_upper i).symm.toWalk.IsSubwalk P.val := by
  refine B.not_reverse_of_order P (B.adj_upper i) ?_
  intro hs ht
  have hi : 0 < i.castSucc := lt_of_le_of_ne (Fin.zero_le _) fun h =>
    hs (B.upper_zero.symm.trans (congrArg B.upper h))
  have hj : i.succ < Fin.last _ := lt_of_le_of_ne i.succ.le_last fun h =>
    ht ((congrArg B.upper h).trans B.upper_last)
  have hb := B.upper_lt_upper i.succ_pos hj
  rw [B.upper_last] at hb
  have ha := B.upper_lt_upper hi i.castSucc_lt_succ
  exact .inr ⟨mem_uIoo_of_lt B.source_lt_target hb,
    notMem_uIcc_of_gt (B.source_lt_target.trans (hb.trans ha)) ha⟩

theorem lower_step_forward_iff (i : Fin B.L) :
    (B.adj_lower i).toWalk.IsSubwalk P.val ↔
      s(B.lower i.castSucc, B.lower i.succ) ∈ P.val.edges := by
  rw [← Walk.isSubwalk_toWalk_iff_mem_edges (B.adj_lower i),
    or_iff_left (B.lower_step_not_reverse P i)]

theorem upper_step_forward_iff (i : Fin B.U) :
    (B.adj_upper i).toWalk.IsSubwalk P.val ↔
      s(B.upper i.castSucc, B.upper i.succ) ∈ P.val.edges := by
  rw [← Walk.isSubwalk_toWalk_iff_mem_edges (B.adj_upper i),
    or_iff_left (B.upper_step_not_reverse P i)]

theorem shortest_of_sourceLabel_steps (p : B.Vertex → ℂ) {k : ℕ}
    {v : Fin (k + 1) → B.Vertex} (hv : P.val.support = List.ofFn v)
    (h : ∀ i : Fin k, B.sourceLabel p (v i.succ) - B.sourceLabel p (v i.castSucc) =
      dist (p (v i.castSucc)) (p (v i.succ))) :
    B.walkLength p P.val = B.terminalDistance p := by
  have hc : P.val.support.IsChain
      (fun a b => B.sourceLabel p b - B.sourceLabel p a = dist (p a) (p b)) := by
    rw [hv]
    exact List.isChain_ofFn.mpr fun i hi => h ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  apply (B.shortest_iff_sourceLabel_darts p P.val).mpr
  intro d hd
  have hpair := hc.infix (Walk.mem_darts_iff_fst_snd_infix_support.mp hd)
  rw [List.isChain_pair] at hpair
  exact hpair

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def OuterPathsShortest : Prop :=
  D.boundary.walkLength D.develop D.boundary.lowerPath.val =
    D.boundary.terminalDistance D.develop ∧
  D.boundary.walkLength D.develop D.boundary.upperPath.val =
    D.boundary.terminalDistance D.develop

variable (hspan : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
  D.boundary.unitFlows D.develop)

include hspan

private theorem sourceLabel_step_of_span {x y : D.boundary.Vertex}
    (hxy : D.boundary.H.Adj x y)
    (hf : ∀ P : D.boundary.H.Path D.boundary.source D.boundary.target,
      hxy.toWalk.IsSubwalk P.val ↔ s(x, y) ∈ P.val.edges) :
    D.boundary.sourceLabel D.develop y - D.boundary.sourceLabel D.develop x =
      dist (D.develop x) (D.develop y) := by
  obtain ⟨P, hP, he⟩ := D.exists_shortest_path_mem_edges_of_span hspan (e := s(x, y)) hxy
  have hd := (P.val.isSubwalk_toWalk_iff_mem_darts hxy).mp ((hf P).mpr he)
  exact D.boundary.sourceLabel_sub_of_mem_darts D.develop hP hd

theorem sourceLabel_lower_step_of_span (i : Fin D.boundary.L) :
    D.boundary.sourceLabel D.develop (D.boundary.lower i.succ) -
      D.boundary.sourceLabel D.develop (D.boundary.lower i.castSucc) =
    dist (D.develop (D.boundary.lower i.castSucc)) (D.develop (D.boundary.lower i.succ)) :=
  D.sourceLabel_step_of_span hspan (D.boundary.adj_lower i)
    (fun P => D.boundary.lower_step_forward_iff P i)

theorem sourceLabel_upper_step_of_span (i : Fin D.boundary.U) :
    D.boundary.sourceLabel D.develop (D.boundary.upper i.succ) -
      D.boundary.sourceLabel D.develop (D.boundary.upper i.castSucc) =
    dist (D.develop (D.boundary.upper i.castSucc)) (D.develop (D.boundary.upper i.succ)) :=
  D.sourceLabel_step_of_span hspan (D.boundary.adj_upper i)
    (fun P => D.boundary.upper_step_forward_iff P i)

theorem outerPathsShortest_of_span : D.OuterPathsShortest :=
  ⟨D.boundary.shortest_of_sourceLabel_steps D.boundary.lowerPath D.develop
      D.boundary.support_lowerPath (D.sourceLabel_lower_step_of_span hspan),
    D.boundary.shortest_of_sourceLabel_steps D.boundary.upperPath D.develop
      D.boundary.support_upperPath (D.sourceLabel_upper_step_of_span hspan)⟩

end AuxiliaryDevelopment

theorem AuxiliaryTest.Maximizes.outerPathsShortest [NeZero n] {M B : ℕ} {r₀ δ : ℝ}
    {T : AuxiliaryTest n} (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    T.OuterPathsShortest :=
  T.outerPathsShortest_of_span (hT.affineSpan_shortestPathVectors_eq_unitFlows hδ hd)

end DelaunayDirect.SaturatedPrice
