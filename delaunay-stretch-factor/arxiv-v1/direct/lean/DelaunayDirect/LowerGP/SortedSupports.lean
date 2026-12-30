module

public import DelaunayDirect.LowerGP.SortedVectors
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

variable {h φ : ℝ} {v w : List ℝ}

private theorem sum_neg {l : List ℝ} (hne : l ≠ []) (hn : ∀ x ∈ l, x < 0) : l.sum < 0 := by
  simpa only [List.map_id, List.sum_map_zero] using
    List.sum_lt_sum_of_ne_nil hne id (fun _ => 0) hn

namespace DirectionRun

variable (T : DirectionRun v φ)

theorem projection_prefix_neg (H : SortedVectors h v) {p q : List ℝ}
    (cut : (T.after ++ T.before).map (leftProjection h φ) = p ++ q)
    (hp : p ≠ []) (hq : q ≠ []) : p.sum < 0 := by
  obtain ⟨a, m, b, blocks, ha, _, hn, hb⟩ := T.projection_blocks H
  rcases List.append_eq_append_iff.mp (cut.symm.trans blocks) with
    ⟨t, e, _⟩ | ⟨t, e, f⟩
  · rw [e, List.forall_mem_append] at hn
    exact sum_neg hp hn.1
  rcases List.append_eq_append_iff.mp f.symm with ⟨r, g, _⟩ | ⟨r, _, g⟩
  · have ht : t.sum = 0 := List.sum_eq_zero fun _ hx =>
      List.eq_of_mem_replicate (g.symm ▸ List.mem_append_left r hx)
    rw [e, List.sum_append, ht, add_zero]
    exact sum_neg ha hn
  · rw [g, List.forall_mem_append] at hb
    have hs := T.sum_leftProjection H
    rw [cut, List.sum_append] at hs
    exact (lt_add_of_pos_right p.sum (List.sum_pos q hb.2 hq)).trans_eq hs

theorem sum_take_neg (H : SortedVectors h v) {k : ℕ}
    (hk : 0 < k) (hlt : k < (T.after ++ T.before).length) :
    (((T.after ++ T.before).take k).map (leftProjection h φ)).sum < 0 := by
  rw [List.map_take]
  apply T.projection_prefix_neg H (List.take_append_drop k _).symm
  · rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_map, min_eq_left hlt.le]
    exact hk
  · rw [← List.length_pos_iff_ne_nil, List.length_drop, List.length_map]
    exact Nat.sub_pos_of_lt hlt

end DirectionRun

variable {ι : Type*} {s : ι → Site} {o i j : ι} {fs : List (Face ι)}

namespace Face.Walk

theorem split_bearings (p : Walk i fs j)
    (hb : List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) fs (v ++ w)) :
    ∃ (u : ι) (l r : List (Face ι)), fs = l ++ r ∧ Walk i l u ∧ Walk u r j ∧
      List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) l v ∧
      List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) r w := by
  have e := List.take_append_drop v.length fs
  have q : Walk i (fs.take v.length ++ fs.drop v.length) j := e.symm ▸ p
  have mid : ∃ u, Walk i (fs.take v.length) u ∧ Walk u (fs.drop v.length) j := by
    cases hr : fs.drop v.length with
    | nil =>
      rw [hr, List.append_nil] at q
      exact ⟨j, q, .nil _⟩
    | cons F r =>
      rw [hr] at q
      exact ⟨F.src, q.cut.1, .cons F q.cut.2⟩
  obtain ⟨u, a, b⟩ := mid
  exact ⟨u, _, _, e.symm, a, b, List.forall₂_take_append _ _ _ hb,
    List.forall₂_drop_append _ _ _ hb⟩

theorem take (p : Walk i fs j) {k : ℕ} (hk : k ≤ fs.length) :
    Walk i (fs.take k) ((fs.map Face.src ++ [j])[k]'(by simpa using hk)) := by
  induction p generalizing k with
  | nil =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact .nil _
  | cons F _ ih =>
    cases k with
    | zero => exact .nil _
    | succ k => exact .cons F (ih (Nat.le_of_succ_le_succ hk))

theorem sources_eq_cons_tail (p : Walk i fs j) (hne : fs ≠ []) :
    fs.map Face.src = i :: (fs.map Face.src).tail := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons => rfl

end Face.Walk

theorem orient_eq_zero_of_mem_segment {a b x : Point} (hx : x ∈ segment ℝ a b) :
    orient a b x = 0 := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [orient, add_sub_cancel_left]
  simp only [det₂, PiLp.smul_apply, smul_eq_mul]
  ring

structure RunWalk (s : ι → Site) (h : ℝ) (o : ι) (fs : List (Face ι))
    (T : DirectionRun v φ) where
  vectors : SortedVectors h v
  left : List (Face ι)
  run : List (Face ι)
  right : List (Face ι)
  start : ι
  stop : ι
  split : fs = left ++ (run ++ right)
  before : Face.Walk o left start
  along : Face.Walk start run stop
  after : Face.Walk stop right o
  left_bearings : List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) left T.before
  run_bearings : List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) run (List.replicate T.count φ)
  right_bearings : List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) right T.after

theorem DirectionRun.exists_walk (T : DirectionRun v φ) (H : SortedVectors h v)
    (p : Face.Walk o fs o) (hb : List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) fs v) :
    Nonempty (RunWalk s h o fs T) := by
  rw [T.split] at hb
  obtain ⟨a, l, t, e, pl, pt, hl, ht⟩ := p.split_bearings hb
  obtain ⟨b, m, r, f, pm, pr, hm, hr⟩ := pt.split_bearings ht
  rw [f] at e
  exact ⟨⟨H, l, m, r, a, b, e, pl, pm, pr, hl, hm, hr⟩⟩

namespace RunWalk

variable {T : DirectionRun v φ} (A : RunWalk s h o fs T)

def vertices : List ι := A.run.map Face.src ++ [A.stop]

def returnPath : List (Face ι) := A.right ++ A.left

theorem back : Face.Walk A.stop A.returnPath A.start := A.after.append A.before

theorem return_bearings :
    List.Forall₂ (fun G θ => (G.map s).HasBearing h θ) A.returnPath (T.after ++ T.before) :=
  List.rel_append A.right_bearings A.left_bearings

theorem perm : fs.Perm (A.run ++ A.returnPath) := by
  apply (List.Perm.of_eq A.split).trans
  rw [returnPath, ← List.append_assoc A.run]
  exact List.perm_append_comm

theorem run_length : A.run.length = T.count :=
  A.run_bearings.length_eq.trans List.length_replicate

theorem vertices_length : A.vertices.length = T.count + 1 := by
  simp [vertices, A.run_length]

theorem start_mem : A.start ∈ A.vertices := by
  rw [vertices, ← A.along.vertices]
  exact List.mem_cons_self

theorem stop_mem : A.stop ∈ A.vertices := List.mem_append_right _ List.mem_cons_self

theorem two_le_return_length : 2 ≤ A.returnPath.length := by
  obtain ⟨a, m, b, e, ha, hb, _, _⟩ := T.projection_blocks A.vectors
  rw [A.return_bearings.length_eq, ← List.length_map (leftProjection h φ), e,
    List.length_append, List.length_append]
  exact Nat.add_le_add (List.length_pos_iff_ne_nil.mpr ha)
    ((List.length_pos_iff_ne_nil.mpr hb).trans_le (Nat.le_add_left _ _))

def intermediate : List ι := (A.returnPath.map Face.src).tail

theorem sources_perm : (fs.map Face.src).Perm (A.vertices ++ A.intermediate) := by
  have hne := List.ne_nil_of_length_pos (two_pos.trans_le A.two_le_return_length)
  rw [vertices, intermediate, List.append_assoc, List.singleton_append,
    ← A.back.sources_eq_cons_tail hne, ← List.map_append]
  exact A.perm.map _

theorem vertices_subset : A.vertices ⊆ fs.map Face.src :=
  (List.subset_append_left _ _).trans A.sources_perm.symm.subset

theorem end_vector :
    (s A.stop).point - (s A.start).point = (T.count : ℝ) • displacement h φ := by
  rw [← A.along.sum_displacement A.run_bearings, List.map_replicate, List.sum_replicate,
    Nat.cast_smul_eq_nsmul]

theorem vertex_vector {k : ℕ} (hk : k < A.vertices.length) :
    (s A.vertices[k]).point - (s A.start).point = (k : ℝ) • displacement h φ := by
  have hkr : k ≤ A.run.length := by simpa [vertices] using hk
  have ht := (A.along.take hkr).sum_displacement (List.forall₂_take k A.run_bearings)
  rw [List.take_replicate, min_eq_left (hkr.trans_eq A.run_length), List.map_replicate,
    List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ] at ht
  exact ht.symm

theorem ordered : A.vertices.Pairwise (fun a b =>
    inner ℝ (displacement 1 φ) (s a).point < inner ℝ (displacement 1 φ) (s b).point) := by
  have coord (k : ℕ) (hk : k < A.vertices.length) :
      inner ℝ (displacement 1 φ) (s A.vertices[k]).point =
        (k : ℝ) * h + inner ℝ (displacement 1 φ) (s A.start).point := by
    rw [← sub_eq_iff_eq_add, ← inner_sub_right, A.vertex_vector hk,
      real_inner_smul_right, inner_displacement, sub_self, Real.cos_zero, one_mul, mul_one]
  apply List.pairwise_iff_getElem.mpr
  intro k l hk hl hkl
  rw [coord k hk, coord l hl]
  exact add_lt_add_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) A.vectors.pos) _

theorem mem_segment (hi : i ∈ A.vertices) :
    (s i).point ∈ segment ℝ (s A.start).point (s A.stop).point := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
  have hpos : (0 : ℝ) < T.count := Nat.cast_pos.mpr T.pos
  have hle : k ≤ T.count := Nat.le_of_lt_succ (hk.trans_eq A.vertices_length)
  rw [segment_eq_image']
  refine ⟨(k : ℝ) / T.count, ⟨div_nonneg (Nat.cast_nonneg k) hpos.le,
    (div_le_one hpos).mpr (Nat.cast_le.mpr hle)⟩, ?_⟩
  dsimp only
  rw [A.end_vector, smul_smul, div_mul_cancel₀ _ hpos.ne', ← A.vertex_vector hk, add_sub_cancel]

theorem on_line (hi : i ∈ A.vertices) :
    orient (s A.start).point (s A.stop).point (s i).point = 0 :=
  orient_eq_zero_of_mem_segment (A.mem_segment hi)

theorem orient_eq (x : Point) :
    orient (s A.start).point (s A.stop).point x =
      (T.count : ℝ) * h * det₂ (displacement 1 φ) (x - (s A.stop).point) := by
  calc
    _ = det₂ ((s A.stop).point - (s A.start).point) (x - (s A.stop).point) := by
      simp only [orient, det₂, PiLp.sub_apply]
      ring
    _ = _ := by
      rw [A.end_vector]
      simp only [det₂, PiLp.smul_apply, smul_eq_mul, displacement, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring

theorem return_right {k : ℕ} (hk : 0 < k) (hlt : k < A.returnPath.length) :
    orient (s A.start).point (s A.stop).point (s A.returnPath[k].src).point < 0 := by
  have hn := T.sum_take_neg A.vectors hk (hlt.trans_eq A.return_bearings.length_eq)
  have ht := (A.back.take hlt.le).sum_displacement (List.forall₂_take k A.return_bearings)
  rw [sum_leftProjection_eq, ht, List.getElem_append_left (by simpa using hlt),
    List.getElem_map] at hn
  rw [A.orient_eq]
  exact mul_neg_of_pos_of_neg (mul_pos (Nat.cast_pos.mpr T.pos) A.vectors.pos) hn

theorem strict_right (hi : i ∈ A.intermediate) :
    orient (s A.start).point (s A.stop).point (s i).point < 0 := by
  unfold intermediate at hi
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
  rw [List.getElem_tail, List.getElem_map]
  rw [List.length_tail, List.length_map, Nat.lt_sub_iff_add_lt] at hk
  exact A.return_right (Nat.succ_pos _) hk

theorem support (hi : i ∈ fs.map Face.src) :
    orient (s A.start).point (s A.stop).point (s i).point ≤ 0 ∧
    (orient (s A.start).point (s A.stop).point (s i).point = 0 ↔ i ∈ A.vertices) := by
  rcases List.mem_append.mp (A.sources_perm.mem_iff.mp hi) with hv | hr
  · exact ⟨(A.on_line hv).le, iff_of_true (A.on_line hv) hv⟩
  · have hn := A.strict_right hr
    exact ⟨hn.le, iff_of_false hn.ne (fun hv => hn.ne (A.on_line hv))⟩

theorem mem_segment_iff (hi : i ∈ fs.map Face.src) :
    (s i).point ∈ segment ℝ (s A.start).point (s A.stop).point ↔ i ∈ A.vertices :=
  ⟨fun hx => (A.support hi).2.mp (orient_eq_zero_of_mem_segment hx), A.mem_segment⟩

end RunWalk

theorem RhombusSort.Sorted.exists_runWalk {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) v) (hp : φ ∈ v) :
    ∃ T : DirectionRun v φ,
      Nonempty (RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T) := by
  obtain ⟨T⟩ := H.vectors.exists_run hp
  exact ⟨T, T.exists_walk H.vectors H.built.closed H.bearings⟩

end DelaunayDirect.LowerGP
