module

public import DelaunayDirect.LowerGP.SortedSupports
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {h φ : ℝ} {v : List ℝ} {x : Point}

namespace RunWalk

variable {ι : Type*} {s : ι → Site} {o i j : ι} {fs : List (Face ι)} {G : Face ι}
    {T : DirectionRun v φ} (A : RunWalk s h o fs T)

theorem mem_run_iff_zip : G ∈ A.run ↔ (G, φ) ∈ fs.zip v := by
  rw [congrArg₂ List.zip A.split T.split, List.zip_append A.left_bearings.length_eq,
    List.zip_append A.run_bearings.length_eq, List.mem_append, List.mem_append]
  constructor
  · intro hg
    rw [← List.map_fst_zip A.run_bearings.length_eq.le] at hg
    obtain ⟨⟨F, θ⟩, hm, rfl⟩ := List.mem_map.mp hg
    have he : θ = φ := List.eq_of_mem_replicate (List.of_mem_zip hm).2
    exact .inr (.inl (he ▸ hm))
  · rintro (hl | hm | hr)
    · exact (lt_irrefl _ (T.higher φ (List.of_mem_zip hl).2)).elim
    · exact (List.of_mem_zip hm).1
    · exact (lt_irrefl _ (T.lower φ (List.of_mem_zip hr).2)).elim

theorem side_vertices (hg : G ∈ A.run) :
    ∃ l r : List ι, A.vertices = l ++ G.src :: G.dst :: r := by
  obtain ⟨l, r, e⟩ := List.append_of_mem hg
  have p := A.along
  rw [e] at p
  refine ⟨l.map Face.src, r.map Face.dst, ?_⟩
  rw [vertices, e, List.map_append, List.map_cons, List.append_assoc,
    List.cons_append, ← p.cut.2.vertices]

theorem side_endpoints (hg : G ∈ A.run) : G.src ∈ A.vertices ∧ G.dst ∈ A.vertices := by
  obtain ⟨l, r, e⟩ := A.side_vertices hg
  simp [e]

theorem return_intermediate (hg : G ∈ A.returnPath) :
    G.src ∈ A.intermediate ∨ G.dst ∈ A.intermediate := by
  have hl := A.two_le_return_length
  have p := A.back
  unfold intermediate
  cases e : A.returnPath with
  | nil => rw [e] at hg; contradiction
  | cons F r =>
    rw [e] at hl p hg
    rw [List.map_cons, List.tail_cons]
    rcases List.mem_cons.mp hg with rfl | hr
    · have q := (Face.Walk.cut (l := []) (F := G) p).2
      exact .inr (q.start_mem (List.ne_nil_of_length_pos (Nat.le_of_succ_le_succ hl)))
    · exact .inl (List.mem_map_of_mem hr)

theorem mem_run_iff_endpoints (hg : G ∈ fs) :
    G ∈ A.run ↔ G.src ∈ A.vertices ∧ G.dst ∈ A.vertices := by
  refine ⟨A.side_endpoints, fun ⟨ha, hb⟩ => ?_⟩
  rcases List.mem_append.mp (A.perm.mem_iff.mp hg) with h | h
  · exact h
  rcases A.return_intermediate h with h' | h'
  · exact ((A.strict_right h').ne (A.on_line ha)).elim
  · exact ((A.strict_right h').ne (A.on_line hb)).elim

theorem coord_injOn :
    InjOn (fun i => inner ℝ (displacement 1 φ) (s i).point) {i | i ∈ A.vertices} := by
  apply List.inj_on_of_nodup_map
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact A.ordered.imp fun hlt => hlt.ne

theorem eq_of_point_eq (hi : i ∈ A.vertices) (hj : j ∈ fs.map Face.src)
    (he : (s i).point = (s j).point) : i = j := by
  have hj' := (A.support hj).2.mp (he ▸ A.on_line hi)
  exact A.coord_injOn hi hj' (congrArg (inner ℝ (displacement 1 φ)) he)

theorem side_order (hg : G ∈ A.run) :
    let c := fun i => inner ℝ (displacement 1 φ) (s i).point
    c G.src < c G.dst ∧ ∀ i ∈ A.vertices, c i ≤ c G.src ∨ c G.dst ≤ c i := by
  obtain ⟨l, r, e⟩ := A.side_vertices hg
  have ho := A.ordered
  rw [e, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at ho
  obtain ⟨_, ⟨hlt, hr, _⟩, hl⟩ := ho
  refine ⟨hlt _ List.mem_cons_self, ?_⟩
  rw [e, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun i hi => .inl (hl i hi _ List.mem_cons_self).le, .inl le_rfl, .inr le_rfl,
    fun i hi => .inr (hr i hi).le⟩

end RunWalk

theorem orient_lineMap (a b p q : Point) (t : ℝ) :
    orient a b (AffineMap.lineMap p q t) =
      (1 - t) * orient a b p + t * orient a b q := by
  simp only [orient, det₂, AffineMap.lineMap_apply_module, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem orient_eq_zero_iff_of_mem_openSegment {a b p q : Point}
    (hp : orient a b p ≤ 0) (hq : orient a b q ≤ 0) (hx : x ∈ openSegment ℝ p q) :
    orient a b x = 0 ↔ orient a b p = 0 ∧ orient a b q = 0 := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
  have hu := sub_pos.mpr ht'
  have hl := mul_nonpos_of_nonneg_of_nonpos hu.le hp
  have hr := mul_nonpos_of_nonneg_of_nonpos ht.le hq
  rw [orient_lineMap]
  exact (add_eq_zero_iff_of_nonneg (α := ℝᵒᵈ) hl hr).trans
    (and_congr (mul_eq_zero.trans (or_iff_right hu.ne'))
      (mul_eq_zero.trans (or_iff_right ht.ne')))

private theorem inner_mem_Ioo {u p q : Point} (hlt : inner ℝ u p < inner ℝ u q)
    (hx : x ∈ openSegment ℝ p q) :
    inner ℝ u x ∈ Ioo (inner ℝ u p) (inner ℝ u q) := by
  obtain ⟨a, b, ha, hb, e, rfl⟩ := hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact openSegment_subset_Ioo (𝕜 := ℝ) hlt ⟨a, b, ha, hb, e, rfl⟩

namespace RunWalk

variable {ι : Type*} {s : ι → Site} {o i : ι} {fs : List (Face ι)} {G J : Face ι}
    {T : DirectionRun v φ} (A : RunWalk s h o fs T)

theorem run_subset : A.run ⊆ fs := (List.subset_append_left _ _).trans A.perm.symm.subset

theorem open_side_on_line_iff (hg : G ∈ fs)
    (hx : x ∈ openSegment ℝ (s G.src).point (s G.dst).point) :
    orient (s A.start).point (s A.stop).point x = 0 ↔ G ∈ A.run := by
  have p : Face.Walk o fs o := by
    rw [A.split]
    exact A.before.append (A.along.append A.after)
  have ha := A.support (List.mem_map_of_mem (f := Face.src) hg)
  have hb := A.support (p.closed_vertices.mem_iff.mp (List.mem_map_of_mem hg))
  rw [orient_eq_zero_iff_of_mem_openSegment ha.1 hb.1 hx, ha.2, hb.2,
    A.mem_run_iff_endpoints hg]

theorem notMem_openSegment (hg : G ∈ A.run) (hi : i ∈ fs.map Face.src) :
    (s i).point ∉ openSegment ℝ (s G.src).point (s G.dst).point := by
  intro hx
  have he := (A.open_side_on_line_iff (A.run_subset hg) hx).mpr hg
  have hi' := (A.support hi).2.mp he
  obtain ⟨hlt, gap⟩ := A.side_order hg
  have hb := inner_mem_Ioo hlt hx
  exact (gap i hi').elim hb.1.not_ge hb.2.not_ge

theorem eq_of_mem_openSegments (hn : (fs.map Face.src).Nodup) (hg : G ∈ A.run) (hj : J ∈ fs)
    (hx : x ∈ openSegment ℝ (s G.src).point (s G.dst).point)
    (hy : x ∈ openSegment ℝ (s J.src).point (s J.dst).point) : G = J := by
  have he := (A.open_side_on_line_iff (A.run_subset hg) hx).mpr hg
  have hj' := (A.open_side_on_line_iff hj hy).mp he
  have hs := (A.side_endpoints hg).1
  have ht := (A.side_endpoints hj').1
  obtain ⟨hglt, gapG⟩ := A.side_order hg
  obtain ⟨hjlt, gapJ⟩ := A.side_order hj'
  have bg := inner_mem_Ioo hglt hx
  have bj := inner_mem_Ioo hjlt hy
  apply List.inj_on_of_nodup_map hn (A.run_subset hg) hj
  exact A.coord_injOn hs ht (le_antisymm
    ((gapJ _ hs).resolve_right (bg.1.trans bj.2).not_ge)
    ((gapG _ ht).resolve_right (bj.1.trans bg.2).not_ge))

end RunWalk

def RhombusSort.boundaryParam {n : ℕ} {S : CoreStrip n} (D : RhombusSort S)
    (p : Fin D.boundary.length × Ico (0 : ℝ) 1) : Point :=
  let G := D.boundary[p.1.val]
  AffineMap.lineMap (D.site G.src).point (D.site G.dst).point p.2.val

theorem RhombusSort.Built.mem_range_boundaryParam_iff {n k : ℕ} {S : CoreStrip n}
    {D : RhombusSort S} (H : Built h k D) :
    x ∈ range D.boundaryParam ↔
      ∃ G ∈ D.boundary, x ∈ segment ℝ (D.site G.src).point (D.site G.dst).point := by
  constructor
  · rintro ⟨⟨m, t⟩, rfl⟩
    refine ⟨D.boundary[m.val], List.getElem_mem m.isLt, ?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨t.val, ⟨t.property.1, t.property.2.le⟩, rfl⟩
  · rintro ⟨G, hg, hx⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
    rcases ht'.eq_or_lt with rfl | hlt
    · rw [AffineMap.lineMap_apply_one]
      have hd := H.closed.closed_vertices.mem_iff.mp (List.mem_map_of_mem hg)
      obtain ⟨J, hj, e⟩ := List.mem_map.mp hd
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
      refine ⟨(⟨m, hm⟩, ⟨0, le_rfl, zero_lt_one⟩), ?_⟩
      simp [RhombusSort.boundaryParam, e]
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hg
      exact ⟨(⟨m, hm⟩, ⟨t, ht, hlt⟩), rfl⟩

namespace RhombusSort.Sorted

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) v) {G J : Face D.Vertex} {i : D.Vertex}

include H

theorem exists_side_runWalk (hg : G ∈ D.boundary) :
    ∃ (φ : ℝ) (T : DirectionRun v φ)
      (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T), G ∈ A.run := by
  rw [← List.map_fst_zip H.bearings.length_eq.le] at hg
  obtain ⟨⟨G, φ⟩, hp, rfl⟩ := List.mem_map.mp hg
  obtain ⟨T, ⟨A⟩⟩ := H.exists_runWalk (List.of_mem_zip hp).2
  exact ⟨φ, T, A, A.mem_run_iff_zip.mpr hp⟩

theorem boundary_injOn :
    InjOn (fun i => (D.site i).point) {i | i ∈ D.boundary.map Face.src} := by
  intro i hi j hj e
  obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hi
  obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
  exact A.eq_of_point_eq (A.side_endpoints ha).1 hj e

theorem boundary_notMem_openSegment (hg : G ∈ D.boundary) (hi : i ∈ D.boundary.map Face.src) :
    (D.site i).point ∉ openSegment ℝ (D.site G.src).point (D.site G.dst).point := by
  obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
  exact A.notMem_openSegment ha hi

theorem boundary_disjoint_openSegments (hg : G ∈ D.boundary) (hj : J ∈ D.boundary)
    (hne : G ≠ J) :
    Disjoint (openSegment ℝ (D.site G.src).point (D.site G.dst).point)
      (openSegment ℝ (D.site J.src).point (D.site J.dst).point) := by
  obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hne (A.eq_of_mem_openSegments H.built.nodup ha hj hx hy)

end RhombusSort.Sorted

end DelaunayDirect.LowerGP
