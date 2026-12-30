module

public import DelaunayDirect.LowerGP.BoundarySort
public import DelaunayDirect.LowerGP.RhombusStep
public import DelaunayDirect.LowerGP.TerminalLimits
public import Mathlib.Data.Fintype.Option

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology BoundarySort

variable {n k : ℕ} {h α β : ℝ} {S : CoreStrip n} {w v : List ℝ}

structure RhombusSort (S : CoreStrip n) where
  Vertex : Type
  [fintype : Fintype Vertex]
  incl : S.Vertex ↪ Vertex
  site : Vertex → Site
  faces : List (Face Vertex)
  hinges : List (Hinge Vertex)
  boundary : List (Face Vertex)

attribute [instance] RhombusSort.fintype

namespace RhombusSort

def initial (S : CoreStrip n) : RhombusSort S where
  Vertex := S.Vertex
  incl := .refl _
  site := S.coreSite
  faces := S.coreFaces
  hinges := S.coreHinges
  boundary := S.coreBoundary

def extend (D : RhombusSort S) (T : RhombusStep D.site h α β) : RhombusSort S where
  Vertex := Option D.Vertex
  incl := D.incl.trans .some
  site := T.site
  faces := T.extendFaces D.faces
  hinges := T.extendHinges D.hinges
  boundary := T.boundary

inductive Built (h : ℝ) : ℕ → RhombusSort S → Prop
  | core (hh : h ∈ Ioc 0 (1 / 2)) (valid : S.Valid h)
      (permanent : ∀ G ∈ S.coreBoundary, (G.map S.coreSite).Permanent h) :
      Built h 0 (initial S)
  | step {i : ℕ} {D : RhombusSort S} {a b : ℝ} (old : Built h i D)
      (T : RhombusStep D.site h a b) (cut : T.oldBoundary = D.boundary) :
      Built h (i + 1) (D.extend T)

def Bearings (D : RhombusSort S) (h : ℝ) (w : List ℝ) : Prop :=
  List.Forall₂ (fun G φ => (G.map D.site).HasBearing h φ) D.boundary w

def rightTerminalIdx (D : RhombusSort S) : D.Vertex := D.incl (S.rightIdx S.active.src)

def leftTerminalIdx (D : RhombusSort S) : D.Vertex := D.incl (S.leftIdx S.active.src)

namespace Built

variable {D : RhombusSort S} (H : Built h k D)
include H

theorem mesh : h ∈ Ioc 0 (1 / 2) := by
  induction H with
  | core hh _ _ => exact hh
  | step _ _ _ ih => exact ih

theorem valid : S.Valid h := by
  induction H with
  | core _ valid _ => exact valid
  | step _ _ _ ih => exact ih

theorem retain (i : S.Vertex) : D.site (D.incl i) = S.coreSite i := by
  induction H with
  | core => rfl
  | step _ _ _ ih => exact ih

theorem closed :
    Face.Walk (D.incl (S.rightIdx S.central.dst)) D.boundary
      (D.incl (S.rightIdx S.central.dst)) := by
  induction H with
  | core _ valid _ => exact valid.coreBoundary_walk
  | step _ T cut ih => exact T.closed (cut.symm ▸ ih)

theorem nodup : (D.boundary.map Face.src).Nodup := by
  induction H with
  | core _ valid _ => exact valid.coreBoundary_nodup
  | step _ T cut ih => exact (T.boundary_nodup (cut.symm ▸ ih)).2

theorem boundary_length : D.boundary.length = S.coreBoundary.length := by
  induction H with
  | core => rfl
  | step _ T cut ih => exact T.boundary_length.trans ((congrArg List.length cut).trans ih)

theorem four_le_boundary_length : 4 ≤ D.boundary.length :=
  H.valid.four_le_coreBoundary_length.trans_eq H.boundary_length.symm

theorem partition :
    (D.faces : Multiset (Face D.Vertex)).bind Face.sides =
      ↑D.boundary + (D.hinges : Multiset (Hinge D.Vertex)).bind Hinge.sides := by
  induction H with
  | core _ valid _ => exact valid.core_partition
  | step _ T cut ih => exact T.extend_partition (cut.symm ▸ ih)

theorem ok :
    (∀ G ∈ D.faces, (G.map D.site).Clockwise ∧ (G.map D.site).Bounded) ∧
    (∀ J ∈ D.hinges, J.Legal D.site) ∧
    ∀ G ∈ D.boundary, (G.map D.site).Permanent h := by
  induction H with
  | core hh valid hp => exact ⟨valid.coreFaces_ok, valid.coreHinges_legal hh, hp⟩
  | step _ T cut ih => exact T.extend_ok ih.1 ih.2.1 (cut.symm ▸ ih.2.2)

theorem faces_split :
    ∃ fs, D.faces = S.coreFaces.map (·.map D.incl) ++ fs ∧ fs.length = 2 * k := by
  induction H with
  | core =>
    dsimp only [initial]
    refine ⟨[], ?_, rfl⟩
    change S.coreFaces = S.coreFaces.map id ++ []
    simp
  | step _ T _ ih =>
    dsimp only [extend]
    obtain ⟨fs, he, hl⟩ := ih
    refine ⟨T.extendFaces fs, ?_, ?_⟩
    · simp only [RhombusStep.extendFaces, he, List.map_append, List.map_map,
        List.append_assoc]
      rfl
    · rw [RhombusStep.extendFaces, List.length_append, List.length_map, hl, Nat.mul_succ]
      rfl

theorem hinges_split :
    ∃ js, D.hinges = S.coreHinges.map (·.map D.incl) ++ js ∧ js.length = 3 * k ∧
      ∀ J ∈ js, J.Strict D.site := by
  induction H with
  | core =>
    dsimp only [initial]
    refine ⟨[], ?_, rfl, by simp⟩
    change S.coreHinges = S.coreHinges.map id ++ []
    simp
  | step old T cut ih =>
    dsimp only [extend]
    obtain ⟨js, he, hl, hs⟩ := ih
    refine ⟨T.extendHinges js, ?_, ?_, ?_⟩
    · simp only [RhombusStep.extendHinges, he, List.map_append, List.map_map,
        List.append_assoc]
      rfl
    · rw [RhombusStep.extendHinges, List.length_append, List.length_map, hl, Nat.mul_succ]
      rfl
    · simp only [RhombusStep.extendHinges, List.forall_mem_append, List.forall_mem_map]
      refine ⟨fun J hj => ?_, (T.attachment (cut.symm ▸ old.ok.2.2)).2.1⟩
      obtain ⟨hedge, hlt⟩ := hs J hj
      exact ⟨congrArg (Prod.map some some) hedge, (T.retain_angleSum J).trans_lt hlt⟩

theorem card : Fintype.card D.Vertex = Fintype.card S.Vertex + k := by
  induction H with
  | core => rfl
  | @step i D a b old T cut ih =>
    change Fintype.card (Option D.Vertex) = _
    rw [Fintype.card_option, ih, Nat.add_assoc]

theorem counts :
    Fintype.card D.Vertex = D.boundary.length + k ∧
    D.faces.length = S.coreFaces.length + 2 * k ∧
    D.hinges.length = S.coreHinges.length + 3 * k := by
  obtain ⟨fs, hf, nf⟩ := H.faces_split
  obtain ⟨js, hj, nj, _⟩ := H.hinges_split
  rw [H.card, H.boundary_length, H.valid.coreBoundary_length, hf, hj,
    List.length_append, List.length_append, List.length_map, List.length_map, nf, nj]
  exact ⟨rfl, rfl, rfl⟩

theorem vertices : ∀ i : D.Vertex, i ∈ D.boundary.map Face.src ∨ i ∈ D.faces.map Face.src := by
  induction H with
  | core _ valid _ => exact fun i => .inl (valid.mem_coreBoundary_src i)
  | step old T cut ih =>
    dsimp only [extend]
    rintro (_ | i)
    · exact .inl T.fresh_mem
    rcases ih i with hb | hf
    · by_cases hi : i = T.first.dst
      · subst i
        exact .inr (List.mem_map.mpr ⟨T.secondFace,
          List.mem_append_right _ (by simp [RhombusStep.faces]), rfl⟩)
      · exact .inl ((T.mem_boundary_iff (cut.symm ▸ old.nodup) i).mpr ⟨cut.symm ▸ hb, hi⟩)
    · obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hf
      exact .inr (List.mem_map.mpr ⟨G.map some,
        List.mem_append_left _ (List.mem_map_of_mem hg), rfl⟩)

end Built

theorem realize (hh : h ∈ Ioc 0 (1 / 2)) (valid : S.Valid h)
    (hp : ∀ G ∈ S.coreBoundary, (G.map S.coreSite).Permanent h)
    (hb : List.Forall₂ (fun G φ => (G.map S.coreSite).HasBearing h φ) S.coreBoundary w)
    (steps : Steps id k w v) :
    ∃ D : RhombusSort S, Built h k D ∧ D.Bearings h v := by
  refine steps.propagate (P := fun i u => ∃ D : RhombusSort S, Built h i D ∧ D.Bearings h u)
    ⟨initial S, .core hh valid hp, hb⟩ ?_
  rintro i l r a b ht ⟨D, H, bearings⟩
  change b - a ∈ Ioo 0 (π / 2) at ht
  obtain ⟨T, cut, hb'⟩ := RhombusStep.exists_of_bearings hh.1 ht H.closed bearings
  exact ⟨D.extend T, .step H T cut, hb'⟩

structure Sorted (D : RhombusSort S) (h : ℝ) (w v : List ℝ) : Prop where
  input : (initial S).Bearings h w
  steps : Steps id (inversions w) w v
  built : Built h (inversions w) D
  bearings : D.Bearings h v
  order : v.Pairwise (· ≥ ·)
  range : ∀ φ ∈ v, φ ∈ Ioo (-(2 * π)) 0

end RhombusSort

namespace FixedBlocks

variable {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (hr : F.last.precedingAngle < F.closingAngle)

theorem rhombus_terminals {D : RhombusSort (F.rightHalf he V hr)}
    (H : RhombusSort.Built h k D) :
    D.site D.rightTerminalIdx = F.rightTerminal ∧ D.site D.leftTerminalIdx = F.leftTerminal ∧
    D.rightTerminalIdx ≠ D.leftTerminalIdx := by
  obtain ⟨ha, hb, hn⟩ := F.core_terminals he V hr
  exact ⟨(H.retain _).trans ha, (H.retain _).trans hb, fun e => hn (D.incl.injective e)⟩

theorem ForwardDirections.rhombusSort (H : F.ForwardDirections he V) (hK : 0 < K) :
    ∃ (v : List ℝ) (D : RhombusSort (F.rightHalf he V hr)),
      D.Sorted h (F.boundaryWord he V) v := by
  obtain ⟨v, steps, perm, order⟩ := H.boundaryWord_sort hK
  have hv := F.rightHalf_valid he V hr
  have hb := List.forall₂_map_left_iff.mp (F.boundaryWord_steps he V hr)
  obtain ⟨D, built, bearings⟩ := RhombusSort.realize F.mesh hv
    (hv.coreBoundary_permanent (F.rightHalf_permanent he V hr)) hb steps
  exact ⟨v, D, hb, steps, built, bearings, order,
    fun φ hm => H.boundaryWord_mem hK φ (perm.mem_iff.mpr hm)⟩

theorem eventually_rhombusSort (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (F : FixedBlocks R h K)
      (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))
      (hr : F.last.precedingAngle < F.closingAngle)
      (v : List ℝ) (D : RhombusSort (F.rightHalf he V hr)),
      D.Sorted h (F.boundaryWord he V) v := by
  filter_upwards [eventually_forward_directions C he hK] with h hd
  obtain ⟨F, V, hr, H⟩ := hd
  exact ⟨F, V, hr, H.rhombusSort hr (two_pos.trans_le hK)⟩

end FixedBlocks

end DelaunayDirect.LowerGP
