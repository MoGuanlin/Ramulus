module

public import DelaunayDirect.LowerGP.CoreClosing
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set EuclideanGeometry

variable {h : ℝ} {n : ℕ}

namespace Face

variable {α : Type*}

theorem Exits.flip {F G : Face α} (e : F.Exits G) : F.flip.Exits G.flip := by
  rcases e with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

variable (F : Face Site)

def reflect : Face Site := F.flip.map Site.reflect

@[simp] theorem angle_reflect : F.reflect.angle = F.angle := by
  change ∠ (mirror F.dst.point) (mirror F.apex.point) (mirror F.src.point) = _
  rw [angle_mirror, angle_comm]
  rfl

theorem dist_reflect : dist F.reflect.src.point F.reflect.dst.point =
    dist F.src.point F.dst.point :=
  (mirror.dist_map F.dst.point F.src.point).trans (dist_comm ..)

theorem reflect_displacement {φ : ℝ} (hp : F.dst.point = F.src.point + displacement h φ) :
    F.reflect.dst.point = F.reflect.src.point + displacement h (-(2 * π) - φ) := by
  have hd : displacement h (-(2 * π) - φ) = -mirror (displacement h φ) := by
    rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg, displacement, cos_sub_two_pi,
      sin_sub_two_pi, cos_neg, sin_neg]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [displacement]
  change mirror F.src.point = mirror F.dst.point + _
  rw [hp, map_add, hd, add_neg_cancel_right]

variable {F}

theorem Clockwise.reflect (hc : F.Clockwise) : F.reflect.Clockwise :=
  (orient_mirror_swap F.src.point F.dst.point F.apex.point).trans_lt hc

theorem BaseBound.reflect (hb : F.BaseBound) : F.reflect.BaseBound :=
  (Site.edgeBound_reflect_iff _ _).mpr (Site.EdgeBound.symm hb)

theorem Bounded.reflect (hb : F.Bounded) : F.reflect.Bounded :=
  ⟨hb.1.reflect, hb.2.2.reflect, hb.2.1.reflect⟩

theorem Permanent.reflect (hp : F.Permanent h) : F.reflect.Permanent h := by
  rw [Permanent, dist_reflect, angle_reflect]
  exact ⟨hp.1.reflect, hp.2⟩

end Face

def Hinge.angleSum {α : Type*} (H : Hinge α) (s : α → Site) : ℝ :=
  (H.before.map s).angle + (H.after.map s).angle

namespace CoreStrip

variable (S : CoreStrip n)

abbrev Vertex := Fin n ⊕ {i : Fin n // ¬(i = S.central.src ∨ i = S.central.dst)}

def rightIdx (i : Fin n) : S.Vertex := .inl i

def leftIdx (i : Fin n) : S.Vertex :=
  if hi : i = S.central.src ∨ i = S.central.dst then S.rightIdx i else .inr ⟨i, hi⟩

@[simp] theorem leftIdx_src : S.leftIdx S.central.src = S.rightIdx S.central.src := by
  simp [leftIdx]

@[simp] theorem leftIdx_dst : S.leftIdx S.central.dst = S.rightIdx S.central.dst := by
  simp [leftIdx]

theorem rightIdx_injective : Function.Injective S.rightIdx := Sum.inl_injective

theorem leftIdx_injective : Function.Injective S.leftIdx := by
  have e : Function.LeftInverse (Sum.elim id Subtype.val) S.leftIdx := by
    intro i
    unfold leftIdx
    split <;> rfl
  exact e.injective

theorem rightIdx_eq_leftIdx_iff (i j : Fin n) :
    S.rightIdx i = S.leftIdx j ↔ i = j ∧ (j = S.central.src ∨ j = S.central.dst) := by
  by_cases hj : j = S.central.src ∨ j = S.central.dst
  · rw [leftIdx, dite_eq_left hj, S.rightIdx_injective.eq_iff, and_iff_left hj]
  · simp [leftIdx, hj, rightIdx]

theorem vertex_cases (v : S.Vertex) :
    (∃ i, v = S.rightIdx i) ∨ ∃ i, ¬(i = S.central.src ∨ i = S.central.dst) ∧ v = S.leftIdx i := by
  rcases v with i | ⟨i, hi⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, hi, by rw [leftIdx, dite_eq_right hi]⟩

def coreSite : S.Vertex → Site :=
  Sum.elim S.edge.site fun i => (S.edge.site i.val).reflect

@[simp] theorem coreSite_right (i : Fin n) : S.coreSite (S.rightIdx i) = S.edge.site i := rfl

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem central_ne : S.central.src ≠ S.central.dst := by
  have hn := List.nodup_finRange n
  rw [← V.creation] at hn
  exact fun e => (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl e.symm))

theorem central_indices : S.central.dst.val = 0 ∧ S.central.src.val = 1 := by
  rw [← List.idxOf_finRange S.central.dst, ← List.idxOf_finRange S.central.src, ← V.creation,
    List.idxOf_cons_ne _ V.central_ne.symm]
  simp

theorem rightIdx_ne_leftIdx {i : Fin n} (hi : 2 ≤ i.val) : S.rightIdx i ≠ S.leftIdx i := by
  intro he
  rcases ((S.rightIdx_eq_leftIdx_iff i i).mp he).2 with rfl | rfl
  · rw [V.central_indices.2] at hi
    exact Nat.not_succ_le_self 1 hi
  · rw [V.central_indices.1] at hi
    exact Nat.not_succ_le_zero 1 hi

theorem card_vertex : Fintype.card S.Vertex = n + (n - 2) := by
  unfold Vertex
  rw [Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne V.central_ne, Fintype.card_fin]

theorem coreSite_left (i : Fin n) : S.coreSite (S.leftIdx i) = (S.edge.site i).reflect := by
  unfold leftIdx
  split
  · rename_i hi
    rw [coreSite_right]
    rcases hi with rfl | rfl
    · have hb : S.edge.site S.central.src = ⟨Ends.initial.B, 0⟩ := congrArg Face.src V.center
      simp [hb, Site.reflect]
    · have ha : S.edge.site S.central.dst = ⟨Ends.initial.A, 0⟩ := congrArg Face.dst V.center
      simp [ha, Site.reflect]
  · rfl

end Valid

def rightFace (G : Face (Fin n)) : Face S.Vertex := G.map S.rightIdx

def leftFace (G : Face (Fin n)) : Face S.Vertex := G.flip.map S.leftIdx

def coreFaces : List (Face S.Vertex) := S.faces.map S.rightFace ++ S.faces.map S.leftFace

def rightHinge (H : Hinge (Fin n)) : Hinge S.Vertex :=
  ⟨S.rightFace H.before, S.rightFace H.after⟩

def leftHinge (H : Hinge (Fin n)) : Hinge S.Vertex :=
  ⟨S.leftFace H.before, S.leftFace H.after⟩

def centralHinge : Hinge S.Vertex := ⟨S.rightFace S.central, S.leftFace S.central⟩

def coreHinges : List (Hinge S.Vertex) :=
  S.hinges.map S.rightHinge ++ S.centralHinge :: S.hinges.map S.leftHinge

theorem centralHinge_edge : S.centralHinge.after.edge = S.centralHinge.before.edge.swap := by
  change (S.leftIdx S.central.dst, S.leftIdx S.central.src) = _
  rw [leftIdx_dst, leftIdx_src]
  rfl

@[simp] theorem rightFace_site (G : Face (Fin n)) :
    (S.rightFace G).map S.coreSite = G.map S.edge.site := rfl

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem leftFace_site (G : Face (Fin n)) :
    (S.leftFace G).map S.coreSite = (G.map S.edge.site).reflect := by
  simp only [leftFace, Face.reflect, Face.flip, Face.map, V.coreSite_left]

theorem coreFaces_ok :
    ∀ G ∈ S.coreFaces, (G.map S.coreSite).Clockwise ∧ (G.map S.coreSite).Bounded := by
  simp only [coreFaces, List.forall_mem_append, List.forall_mem_map, rightFace_site,
    V.leftFace_site]
  refine ⟨V.faces_ok, fun G hG => ?_⟩
  obtain ⟨hc, hb⟩ := V.faces_ok G hG
  exact ⟨hc.reflect, hb.reflect⟩

theorem leftHinge_sum (H : Hinge (Fin n)) :
    (S.leftHinge H).angleSum S.coreSite = H.angleSum S.edge.site := by
  simp only [Hinge.angleSum, leftHinge, V.leftFace_site, Face.angle_reflect]

theorem centralHinge_angles (hh : h ∈ Ioc 0 (1 / 2)) :
    (S.centralHinge.before.map S.coreSite).angle = π / 2 ∧
    (S.centralHinge.after.map S.coreSite).angle = π / 2 := by
  have ha : (S.central.map S.edge.site).angle = π / 2 := by
    rw [V.center, Face.angle, angle_comm]
    exact (InitialFan.central_angles hh).1
  simp only [centralHinge, rightFace_site, V.leftFace_site, Face.angle_reflect, ha, and_self]

theorem centralHinge_sum (hh : h ∈ Ioc 0 (1 / 2)) :
    S.centralHinge.angleSum S.coreSite = π := by
  obtain ⟨hr, hl⟩ := V.centralHinge_angles hh
  rw [Hinge.angleSum, hr, hl, add_halves]

theorem coreHinges_legal (hh : h ∈ Ioc 0 (1 / 2)) :
    ∀ H ∈ S.coreHinges, H.Legal S.coreSite := by
  simp only [coreHinges, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
  refine ⟨?_, ⟨S.centralHinge_edge, (V.centralHinge_sum hh).le⟩, ?_⟩
  · intro H hH
    obtain ⟨he, ha⟩ := V.legal H hH
    exact ⟨congrArg (Prod.map S.rightIdx S.rightIdx) he, ha⟩
  · intro H hH
    obtain ⟨he, ha⟩ := V.legal H hH
    exact ⟨congrArg (fun e : Fin n × Fin n => (S.leftIdx e.2, S.leftIdx e.1)) he,
      (V.leftHinge_sum H).trans_le ha⟩

end Valid

def leftBoundary : List (Face S.Vertex) := S.rightBoundary.reverse.map S.leftFace

def coreBoundary : List (Face S.Vertex) := S.rightBoundary.map S.rightFace ++ S.leftBoundary

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem leftBoundary_walk :
    Face.Walk (S.rightIdx S.central.src) S.leftBoundary (S.rightIdx S.central.dst) := by
  have p := V.rightBoundary_walk.reversePath.map S.leftIdx
  rw [leftIdx_src, leftIdx_dst, Face.reversePath, List.map_map] at p
  exact p

theorem coreBoundary_walk :
    Face.Walk (S.rightIdx S.central.dst) S.coreBoundary (S.rightIdx S.central.dst) :=
  (V.rightBoundary_walk.map S.rightIdx).append V.leftBoundary_walk

theorem coreBoundary_sites :
    let rs := S.rightBoundary.map (fun G => G.map S.edge.site)
    S.coreBoundary.map (fun G => G.map S.coreSite) = rs ++ rs.reverse.map Face.reflect := by
  simp only [coreBoundary, leftBoundary, List.map_append, ← List.map_reverse, List.map_map,
    Function.comp_def, rightFace_site, V.leftFace_site]

theorem coreBoundary_permanent
    (hp : ∀ G ∈ S.rightBoundary, (G.map S.edge.site).Permanent h) :
    ∀ G ∈ S.coreBoundary, (G.map S.coreSite).Permanent h := by
  simp only [coreBoundary, leftBoundary, List.forall_mem_append, List.forall_mem_map,
    List.mem_reverse, rightFace_site, V.leftFace_site]
  exact ⟨hp, fun G hG => (hp G hG).reflect⟩

end Valid

end CoreStrip

namespace FixedBlocks

variable {R : ODERootData} {K : ℕ} (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))
    (hr : F.last.precedingAngle < F.closingAngle)

theorem core_terminals :
    let S := F.rightHalf he V hr
    S.coreSite (S.rightIdx S.active.src) = F.rightTerminal ∧
    S.coreSite (S.leftIdx S.active.src) = F.leftTerminal ∧
    S.rightIdx S.active.src ≠ S.leftIdx S.active.src := by
  intro S
  have H : S.Valid h := F.rightHalf_valid he V hr
  have hs : S.edge.site S.active.src = F.rightTerminal := (F.rightHalf_terminal he V hr).2.2
  refine ⟨hs, ?_, H.rightIdx_ne_leftIdx ?_⟩
  · rw [H.coreSite_left, hs]
    rfl
  · have hn : 3 ≤ F.vertexCount K le_rfl :=
      (Nat.add_le_add_right (InitialFan.one_le_stop F.mesh) 2).trans
        (F.vertexCount_mono (Nat.zero_le K) le_rfl)
    rw [← F.coreStage_index_A le_rfl] at hn
    rw [(F.rightHalf_terminal he V hr).1, Fin.val_castAdd]
    exact Nat.le_of_succ_le_succ hn

end FixedBlocks

end DelaunayDirect.LowerGP
