module

public import DelaunayDirect.LowerGP.CoreGluing
public import DelaunayDirect.LowerGP.HingeMotion
import Mathlib.Data.List.Sort

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.CoreStrip

open Set

variable {n : ℕ} {h : ℝ} (S : CoreStrip n)

def coreRank : S.Vertex → ℕ
  | .inl i => i.val
  | .inr i => n + i.val.val

@[simp] theorem coreRank_right (i : Fin n) : S.coreRank (S.rightIdx i) = i.val := rfl

theorem coreRank_left {i : Fin n} (hi : ¬(i = S.central.src ∨ i = S.central.dst)) :
    S.coreRank (S.leftIdx i) = n + i.val := by
  rw [leftIdx, dite_eq_right hi]
  rfl

theorem coreRank_left_le (i : Fin n) : S.coreRank (S.leftIdx i) ≤ n + i.val := by
  unfold leftIdx
  split
  · exact Nat.le_add_left _ _
  · exact le_rfl

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem core_entries :
    S.coreFaces = S.rightFace S.central :: S.coreHinges.map Hinge.after := by
  simp only [coreFaces, ← V.entries, coreHinges, List.map_cons, List.map_append,
    List.cons_append, List.map_map]
  rfl

theorem first_mem_coreFaces : S.rightFace S.central ∈ S.coreFaces := by
  rw [V.core_entries]
  exact List.mem_cons_self

theorem after_mem_coreFaces {J : Hinge S.Vertex} (hJ : J ∈ S.coreHinges) :
    J.after ∈ S.coreFaces := by
  rw [V.core_entries]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hJ)

theorem coreRank_left_apex {F : Face (Fin n)} (hF : F ∈ S.faces) :
    S.coreRank (S.leftIdx F.apex) = n + F.apex.val :=
  S.coreRank_left (not_or.mpr (V.apex_ne_central hF))

theorem core_older {F : Face S.Vertex} (hF : F ∈ S.coreFaces) :
    S.coreRank F.src < S.coreRank F.apex ∧ S.coreRank F.dst < S.coreRank F.apex := by
  rcases List.mem_append.mp hF with hr | hl
  · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hr
    exact V.older G hG
  · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hs, hd⟩ := V.older G hG
    simp only [leftFace, Face.map, Face.flip, V.coreRank_left_apex hG]
    exact ⟨(S.coreRank_left_le _).trans_lt (Nat.add_lt_add_left hd n),
      (S.coreRank_left_le _).trans_lt (Nat.add_lt_add_left hs n)⟩

theorem coreFaces_rank :
    S.coreFaces.Pairwise (fun F G => S.coreRank F.apex < S.coreRank G.apex) := by
  have hp := (List.sortedLT_finRange n).pairwise
  rw [← V.creation] at hp
  have hf := List.pairwise_map.mp hp.of_cons.of_cons
  rw [coreFaces, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨hf, hf.imp_of_mem ?_, ?_⟩
  · intro F G hF hG hlt
    simp only [leftFace, Face.map, Face.flip, V.coreRank_left_apex hF, V.coreRank_left_apex hG]
    exact Nat.add_lt_add_left hlt n
  · intro A hA B hB
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hB
    change F.apex.val < S.coreRank (S.leftIdx G.apex)
    rw [V.coreRank_left_apex hG]
    exact F.apex.isLt.trans_le (Nat.le_add_right ..)

theorem first_rank_lt {J : Hinge S.Vertex} (hJ : J ∈ S.coreHinges) :
    S.coreRank (S.rightFace S.central).apex < S.coreRank J.after.apex := by
  have hp := V.coreFaces_rank
  rw [V.core_entries] at hp
  exact List.rel_of_pairwise_cons hp (List.mem_map_of_mem hJ)

theorem coreHinges_rank :
    S.coreHinges.Pairwise (fun I J => S.coreRank I.after.apex < S.coreRank J.after.apex) := by
  have hp := V.coreFaces_rank
  rw [V.core_entries, List.pairwise_cons, List.pairwise_map] at hp
  exact hp.2

theorem coreFace_eq_of_rank_eq {F G : Face S.Vertex} (hF : F ∈ S.coreFaces)
    (hG : G ∈ S.coreFaces) (he : S.coreRank F.apex = S.coreRank G.apex) : F = G := by
  have hd : (S.coreFaces.map fun A => S.coreRank A.apex).Nodup :=
    List.pairwise_map.mpr (V.coreFaces_rank.imp fun ht => ht.ne)
  exact List.inj_on_of_nodup_map hd hF hG he

private theorem apex_val {i : ℕ} (hi : i < S.faces.length) :
    S.faces[i].apex.val = i + 2 := by
  have hi' : i + 2 < (S.central.dst :: S.central.src :: S.faces.map Face.apex).length := by
    simpa using hi
  calc
    _ = ((S.central.dst :: S.central.src :: S.faces.map Face.apex)[i + 2]'hi').val := by
      simp only [List.getElem_cons_succ, List.getElem_map]
    _ = i + 2 := by simp [V.creation]

private theorem hinge_predecessor {J : Hinge (Fin n)} (hJ : J ∈ S.hinges) :
    ∃ F ∈ S.faces, F.Exits J.before ∧ F.apex.val + 1 = J.after.apex.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJ
  have hi' : i + 1 < S.faces.length := by rw [← V.counts.2.1]; exact Nat.succ_lt_succ hi
  have hi₀ := Nat.lt_of_succ_lt hi'
  have hm : i < (S.hinges.map Hinge.before).length := by simpa using hi
  have hex := V.exits.get hi₀ (by simp only [List.length_append]; omega)
  simp only [List.get_eq_getElem, List.getElem_append_left hm, List.getElem_map] at hex
  have ha : S.faces[i + 1] = S.hinges[i].after := by
    simp only [← V.entries, List.getElem_cons_succ, List.getElem_map]
  exact ⟨_, List.getElem_mem hi₀, hex, by rw [← ha, V.apex_val hi₀, V.apex_val hi']⟩

theorem coreHinge_cases {J : Hinge S.Vertex} (hJ : J ∈ S.coreHinges) :
    J = S.centralHinge ∨ ∃ F ∈ S.coreFaces, F.Exits J.before ∧
      S.coreRank F.apex + 1 = S.coreRank J.after.apex := by
  simp only [coreHinges, List.mem_append, List.mem_cons, List.mem_map] at hJ
  rcases hJ with ⟨I, hi, rfl⟩ | hc | ⟨I, hi, rfl⟩
  · obtain ⟨F, hf, he, hnext⟩ := V.hinge_predecessor hi
    exact Or.inr ⟨S.rightFace F, List.mem_append_left _ (List.mem_map_of_mem hf),
      he.map S.rightIdx, hnext⟩
  · exact Or.inl hc
  · obtain ⟨F, hf, he, hnext⟩ := V.hinge_predecessor hi
    have ha : I.after ∈ S.faces := by
      rw [← V.entries]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hi)
    refine Or.inr ⟨S.leftFace F, List.mem_append_right _ (List.mem_map_of_mem hf),
      he.flip.map S.leftIdx, ?_⟩
    change S.coreRank (S.leftIdx F.apex) + 1 = S.coreRank (S.leftIdx I.after.apex)
    rw [V.coreRank_left_apex hf, V.coreRank_left_apex ha, Nat.add_assoc, hnext]

private theorem core_side_ranks {F E : Face S.Vertex} (hF : F ∈ S.coreFaces) (he : E ∈ F.sides) :
    S.coreRank E.src ≤ S.coreRank F.apex ∧ S.coreRank E.dst ≤ S.coreRank F.apex ∧
    S.coreRank E.apex ≤ S.coreRank F.apex := by
  obtain ⟨hs, hd⟩ := V.core_older hF
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at he
  rcases he with (rfl | rfl) | rfl
  · exact ⟨hs.le, hd.le, le_rfl⟩
  · exact ⟨hd.le, le_rfl, hs.le⟩
  · exact ⟨le_rfl, hs.le, hd.le⟩

variable {J : Hinge S.Vertex}

theorem core_parent (hh : h ∈ Ioc 0 (1 / 2)) (hJ : J ∈ S.coreHinges) :
    ∃ F ∈ S.coreFaces, J.before ∈ F.sides ∧ S.coreRank F.apex < S.coreRank J.after.apex ∧
      ∀ G ∈ S.coreFaces, S.coreRank G.apex < S.coreRank J.after.apex →
        ∀ E ∈ G.sides, E.edge = J.before.edge ∨ E.edge = J.after.edge → G = F := by
  rcases V.coreHinge_cases hJ with rfl | ⟨F, hf, hex, hnext⟩
  · refine ⟨_, V.first_mem_coreFaces, ?_, V.first_rank_lt hJ, ?_⟩
    · simp [centralHinge, Face.sides]
    intro G hg hlt E he hedge
    have hm : E ∈ S.centralHinge.sides := by
      rw [← V.core_central_sides]
      exact Multiset.mem_filter.mpr ⟨Multiset.mem_bind.mpr ⟨G, Multiset.mem_coe.mpr hg, he⟩,
        hedge⟩
    simp only [Hinge.sides, Multiset.mem_add, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · have hg' : G ∈ S.centralHinge.before.sides := by
        rw [Face.sides_eq_of_mem_sides he]
        simp [Face.sides]
      exact V.coreFace_eq_of_rank_eq hg V.first_mem_coreFaces
        (le_antisymm (V.core_side_ranks V.first_mem_coreFaces hg').2.2
          (V.core_side_ranks hg he).2.2)
    · exact (hlt.not_ge (V.core_side_ranks hg he).2.2).elim
  · refine ⟨F, hf, ?_, Nat.lt_of_succ_le hnext.le, ?_⟩
    · rcases hex with e | e <;> simp [Face.sides, ← e]
    intro G hg hlt E he hedge
    apply V.coreFace_eq_of_rank_eq hg hf
    refine le_antisymm (Nat.le_of_lt_succ (hlt.trans_eq hnext.symm)) ?_
    obtain ⟨hu, hv, _⟩ := V.core_side_ranks hg he
    let r := fun e : S.Vertex × S.Vertex => max (S.coreRank e.1) (S.coreRank e.2)
    have hr : r E.edge = r J.before.edge := by
      rcases hedge with e | e
      · rw [e]
      · rw [e, (V.coreHinges_legal hh J hJ).1]
        exact max_comm ..
    have hm : r J.before.edge ≤ S.coreRank G.apex := hr.ge.trans (max_le hu hv)
    rcases hex with e | e <;> rw [← e] at hm
    · exact (max_le_iff.mp hm).2
    · exact (max_le_iff.mp hm).1

theorem core_parent_rank (hh : h ∈ Ioc 0 (1 / 2)) (hJ : J ∈ S.coreHinges) :
    S.coreRank J.before.src < S.coreRank J.after.apex ∧
    S.coreRank J.before.dst < S.coreRank J.after.apex ∧
    S.coreRank J.before.apex < S.coreRank J.after.apex := by
  obtain ⟨F, hf, he, hlt, _⟩ := V.core_parent hh hJ
  obtain ⟨hs, hd, ha⟩ := V.core_side_ranks hf he
  exact ⟨hs.trans_lt hlt, hd.trans_lt hlt, ha.trans_lt hlt⟩

theorem coreHinge_ok (hh : h ∈ Ioc 0 (1 / 2)) (hJ : J ∈ S.coreHinges) :
    J.Legal S.coreSite ∧ (J.before.map S.coreSite).Clockwise ∧
      (J.after.map S.coreSite).Clockwise := by
  refine ⟨V.coreHinges_legal hh J hJ, ?_, (V.coreFaces_ok _ (V.after_mem_coreFaces hJ)).1⟩
  obtain ⟨F, hf, he, _⟩ := V.core_parent hh hJ
  have hc := (V.coreFaces_ok F hf).1
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at he
  rcases he with (e | e) | e <;> rw [e]
  · exact hc
  · exact hc.rot
  · exact hc.rot.rot

variable {xs ys : List (Hinge S.Vertex)}

omit V in
private theorem map_placeApex_of_lt {F : Face S.Vertex}
    (hs : S.coreRank F.src < S.coreRank J.after.apex)
    (hd : S.coreRank F.dst < S.coreRank J.after.apex)
    (ha : S.coreRank F.apex < S.coreRank J.after.apex) (p : S.Vertex → Site) (e : ℝ) :
    F.map (J.placeApex S.coreSite p e) = F.map p := by
  have fix {i : S.Vertex} (hi : S.coreRank i < S.coreRank J.after.apex) :
      J.placeApex S.coreSite p e i = p i :=
    Hinge.placeApex_of_ne (fun he => hi.ne (congrArg S.coreRank he)) _ _ _
  simp only [Face.map, fix hs, fix hd, fix ha]

theorem face_placeApex {F : Face S.Vertex} (hf : F ∈ S.coreFaces)
    (hlt : S.coreRank F.apex < S.coreRank J.after.apex) (p : S.Vertex → Site) (e : ℝ) :
    F.map (J.placeApex S.coreSite p e) = F.map p := by
  obtain ⟨hs, hd⟩ := V.core_older hf
  exact map_placeApex_of_lt (hs.trans hlt) (hd.trans hlt) hlt p e

theorem coreHinges_placeApex (hh : h ∈ Ioc 0 (1 / 2)) :
    S.coreHinges.Pairwise fun I J => ∀ (p : S.Vertex → Site) (e : ℝ),
      I.before.map (J.placeApex S.coreSite p e) = I.before.map p ∧
      I.after.map (J.placeApex S.coreSite p e) = I.after.map p := by
  refine V.coreHinges_rank.imp_of_mem ?_
  intro I J hi _ hlt p e
  obtain ⟨hs, hd, ha⟩ := V.core_parent_rank hh hi
  exact ⟨map_placeApex_of_lt (hs.trans hlt) (hd.trans hlt) (ha.trans hlt) p e,
    V.face_placeApex (V.after_mem_coreFaces hi) hlt p e⟩

end Valid

end DelaunayDirect.LowerGP.CoreStrip
