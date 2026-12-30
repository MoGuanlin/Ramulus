module

public import DelaunayChains.ChainReduction.SegmentIntersections
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayChains
open AffineMap Set

namespace ChainReduction

private theorem right_le_left {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (h : (Icc a b ∩ Icc c d).Subsingleton) : b ≤ c := by
  rw [Icc_inter_Icc, sup_eq_right.mpr hac, subsingleton_Icc_iff, inf_le_iff] at h
  exact h.resolve_right hcd.not_ge

theorem ordered_interval_cover {α : Type*} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n + 1) (l r : α → ℝ)
    (hb : ∀ a, 0 ≤ l a ∧ l a < r a ∧ r a ≤ 1)
    (hs : ∀ a b, a ≠ b → (Icc (l a) (r a) ∩ Icc (l b) (r b)).Subsingleton)
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, ∃ a, x ∈ Icc (l a) (r a)) :
    ∃ (e : Fin (n + 1) ≃ α) (t : Fin (n + 2) → ℝ),
      t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧ StrictMono t ∧
      ∀ i, l (e i) = t i.castSucc ∧ r (e i) = t i.succ := by
  have hinj : Function.Injective l := by
    intro a b he
    by_contra hne
    have h := right_le_left he.le (hb b).2.1 (hs a b hne)
    exact (hb a).2.1.not_ge (h.trans he.ge)
  let : LinearOrder α := LinearOrder.lift' l hinj
  let e := Fintype.orderIsoFinOfCardEq α hcard
  let L := l ∘ e
  let R := r ∘ e
  have hL : StrictMono L := fun _ _ h => e.strictMono h
  have bounds (i) : 0 ≤ L i ∧ L i < R i ∧ R i ≤ 1 := hb (e i)
  have sep {i j} (h : i < j) : R i ≤ L j :=
    right_le_left (hL h).le (bounds j).2.1 (hs _ _ (e.injective.ne h.ne))
  have hR : StrictMono R := fun _ j h => (sep h).trans_lt (bounds j).2.1
  have cover (x) (hx : x ∈ Icc (0 : ℝ) 1) : ∃ i, x ∈ Icc (L i) (R i) := by
    obtain ⟨a, ha⟩ := hc x hx
    obtain ⟨i, rfl⟩ := e.surjective a
    exact ⟨i, ha⟩
  have h₀ : L 0 = 0 := by
    obtain ⟨i, hi⟩ := cover 0 (left_mem_Icc.mpr zero_le_one)
    exact ((hL.monotone (Fin.zero_le i)).trans hi.1).antisymm (bounds 0).1
  have h₁ : R (Fin.last n) = 1 := by
    obtain ⟨i, hi⟩ := cover 1 (right_mem_Icc.mpr zero_le_one)
    exact (bounds _).2.2.antisymm (hi.2.trans (hR.monotone (Fin.le_last i)))
  have join (j : Fin n) : R j.castSucc = L j.succ := by
    refine (sep j.castSucc_lt_succ).antisymm (le_of_not_gt fun hgap => ?_)
    obtain ⟨x, hx, hx'⟩ := exists_between hgap
    have lo := bounds j.castSucc
    have hi := bounds j.succ
    obtain ⟨k, hk⟩ := cover x
      ⟨lo.1.trans (lo.2.1.trans hx).le, (hx'.trans hi.2.1).le.trans hi.2.2⟩
    rcases k.succ_le_or_le_castSucc j with h | h
    · exact hx'.not_ge ((hL.monotone h).trans hk.1)
    · exact hx.not_ge (hk.2.trans (hR.monotone h))
  let t : Fin (n + 2) → ℝ := Fin.snoc L 1
  have left (i : Fin (n + 1)) : t i.castSucc = L i := Fin.snoc_castSucc ..
  have right (i : Fin (n + 1)) : t i.succ = R i := by
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, h₁]; exact Fin.snoc_last ..
    | cast j => rw [← Fin.castSucc_succ, left, join]
  refine ⟨e.toEquiv, t, (left 0).trans h₀, Fin.snoc_last .., ?_, fun i =>
    ⟨(left i).symm, (right i).symm⟩⟩
  exact Fin.strictMono_iff_lt_succ.mpr fun i => by rw [left, right]; exact (bounds i).2.1

end ChainReduction

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) (u v : S)

structure SegmentOrder (n : ℕ) where
  ne : u ≠ v
  clear : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)
  nonadj : ¬D.graph.Adj u v
  enum : Fin (n + 1) ≃ ↥(D.crossedDisks u v)
  t : Fin (n + 2) → ℝ
  start : t 0 = 0
  finish : t (Fin.last (n + 1)) = 1
  increasing : StrictMono t
  endpoints : ∀ i, sInf ((enum i).val.faceParams u v) = t i.castSucc ∧
    sSup ((enum i).val.faceParams u v) = t i.succ

variable {u v}

theorem segment_decomposition (huv : u ≠ v)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v) :
    ∃ n, Nonempty (D.SegmentOrder u v n) := by
  obtain ⟨n, hcard⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Finset.card_pos.mpr (D.crossedDisks_nonempty huv)).ne'
  have hc : Fintype.card ↥(D.crossedDisks u v) = n + 1 := (Fintype.card_coe _).trans hcard
  let l (O : D.crossedDisks u v) := sInf (O.val.faceParams u v)
  let r (O : D.crossedDisks u v) := sSup (O.val.faceParams u v)
  have interval (O : D.crossedDisks u v) : O.val.faceParams u v = Icc (l O) (r O) :=
    O.val.faceParams_eq_Icc u v (D.faceParams_nontrivial O.property).nonempty
  have hsep (O O' : D.crossedDisks u v) (hne : O ≠ O') :
      (Icc (l O) (r O) ∩ Icc (l O') (r O')).Subsingleton := by
    rw [← interval, ← interval]
    exact D.pairwise_faceParams huv hs hn O.property O'.property (Subtype.coe_ne_coe.mpr hne)
  have cover (x) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ O : D.crossedDisks u v, x ∈ Icc (l O) (r O) := by
    rw [← D.iUnion_faceParams huv] at hx
    obtain ⟨O, hO, hx⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨O, hO⟩, by rw [← interval]; exact hx⟩
  obtain ⟨e, t, h₀, h₁, ht, he⟩ := ChainReduction.ordered_interval_cover hc l r
    (fun O => D.faceParams_bounds O.property) hsep cover
  exact ⟨n, ⟨⟨huv, hs, hn, e, t, h₀, h₁, ht, he⟩⟩⟩

namespace SegmentOrder

variable {D} {n : ℕ} (C : D.SegmentOrder u v n)

def disk (i : Fin (n + 1)) : Disk := (C.enum i).val

def point (k : Fin (n + 2)) : Pt := lineMap u.val v.val (C.t k)

def edge (j : Fin n) : Set Pt := (C.disk j.castSucc).face S ∩ (C.disk j.succ).face S

theorem disk_mem_crossedDisks (i) : C.disk i ∈ D.crossedDisks u v := (C.enum i).property

theorem range_disk : range C.disk = (D.crossedDisks u v : Set Disk) := by
  refine Set.Subset.antisymm (range_subset_iff.mpr C.disk_mem_crossedDisks) ?_
  intro O hO
  obtain ⟨i, hi⟩ := C.enum.surjective ⟨O, hO⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem disk_mem (i) : C.disk i ∈ D.circumdisks :=
  (D.mem_crossedDisks.mp (C.disk_mem_crossedDisks i)).1

theorem disk_injective : Function.Injective C.disk :=
  fun _ _ h => C.enum.injective (Subtype.ext h)

theorem face_injective : Function.Injective (fun i => (C.disk i).face S) :=
  fun i j h => C.disk_injective ((D.face_eq_face_iff (C.disk_mem i) (C.disk_mem j)).mp h)

theorem point_injective : Function.Injective C.point :=
  (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr C.ne)).comp C.increasing.injective

@[simp] theorem point_zero : C.point 0 = u.val := by rw [point, C.start, lineMap_apply_zero]

@[simp] theorem point_last : C.point (Fin.last (n + 1)) = v.val := by
  rw [point, C.finish, lineMap_apply_one]

theorem t_mem (k) : C.t k ∈ Icc (0 : ℝ) 1 :=
  ⟨C.start.ge.trans (C.increasing.monotone (Fin.zero_le k)),
    (C.increasing.monotone (Fin.le_last k)).trans C.finish.le⟩

theorem point_mem_segment (k) : C.point k ∈ segment ℝ u.val v.val :=
  lineMap_mem_segment ℝ _ _ (C.t_mem k)

theorem point_mem_line (k) : C.point k ∈ line[ℝ, u.val, v.val] :=
  lineMap_mem_affineSpan_pair _ _ _

theorem point_between {i j k} (hij : i < j) (hjk : j < k) :
    C.point j ∈ openSegment ℝ (C.point i) (C.point k) := by
  unfold point
  rw [← image_openSegment, openSegment_eq_Ioo (C.increasing (hij.trans hjk))]
  exact mem_image_of_mem _ ⟨C.increasing hij, C.increasing hjk⟩

theorem internal_mem_openSegment (j : Fin n) :
    C.point j.castSucc.succ ∈ openSegment ℝ u.val v.val := by
  have h : j.castSucc.succ < Fin.last (n + 1) := by
    rw [← Fin.castSucc_succ]
    exact Fin.castSucc_lt_last _
  simpa only [C.point_zero, C.point_last] using C.point_between (Fin.succ_pos _) h

theorem internal_notMem_site (j : Fin n) : C.point j.castSucc.succ ∉ S :=
  fun h => Set.disjoint_left.mp C.clear (C.internal_mem_openSegment j) h

theorem strictMono_left : StrictMono (fun i => sInf ((C.disk i).faceParams u v)) := by
  intro i j hij
  simp only [disk, (C.endpoints i).1, (C.endpoints j).1]
  exact C.increasing (Fin.strictMono_castSucc hij)

theorem successive_endpoints (j : Fin n) :
    sSup ((C.disk j.castSucc).faceParams u v) = sInf ((C.disk j.succ).faceParams u v) := by
  unfold disk
  rw [(C.endpoints _).2, (C.endpoints _).1, Fin.castSucc_succ]

theorem faceParams_eq (i) :
    (C.disk i).faceParams u v = Icc (C.t i.castSucc) (C.t i.succ) := by
  have h := D.faceParams_nontrivial (C.disk_mem_crossedDisks i)
  rw [(C.disk i).faceParams_eq_Icc u v h.nonempty, ← (C.endpoints i).1, ← (C.endpoints i).2]
  rfl

theorem segment_inter_face (i) :
    segment ℝ u.val v.val ∩ (C.disk i).face S =
      segment ℝ (C.point i.castSucc) (C.point i.succ) := by
  rw [← Disk.image_faceParams, C.faceParams_eq, point, point, ← image_segment,
    segment_eq_Icc (C.increasing i.castSucc_lt_succ).le]

theorem point_mem_face_iff (k i) :
    C.point k ∈ (C.disk i).face S ↔ i.castSucc ≤ k ∧ k ≤ i.succ := by
  have h : C.t k ∈ (C.disk i).faceParams u v ↔ C.point k ∈ (C.disk i).face S :=
    and_iff_right (C.t_mem k)
  rw [← h, C.faceParams_eq, mem_Icc, C.increasing.le_iff_le, C.increasing.le_iff_le]

theorem left_mem_face (i : Fin (n + 1)) : C.point i.castSucc ∈ (C.disk i).face S :=
  (C.point_mem_face_iff _ _).mpr ⟨le_rfl, i.castSucc_le_succ⟩

theorem right_mem_face (i : Fin (n + 1)) : C.point i.succ ∈ (C.disk i).face S :=
  (C.point_mem_face_iff _ _).mpr ⟨i.castSucc_le_succ, le_rfl⟩

theorem first_vertex : u.val ∈ (C.disk 0).boundarySites S := by
  refine ⟨u.property, (D.mem_face_iff_of_mem_site (C.disk_mem 0) u.property).mp ?_⟩
  simpa only [Fin.castSucc_zero, C.point_zero] using C.left_mem_face 0

theorem last_vertex : v.val ∈ (C.disk (Fin.last n)).boundarySites S := by
  refine ⟨v.property, (D.mem_face_iff_of_mem_site (C.disk_mem _) v.property).mp ?_⟩
  simpa only [Fin.succ_last, C.point_last] using C.right_mem_face (Fin.last n)

theorem point_mem_edge (j : Fin n) : C.point j.castSucc.succ ∈ C.edge j :=
  ⟨C.right_mem_face _, by rw [← Fin.castSucc_succ]; exact C.left_mem_face _⟩

theorem common_edge (j : Fin n) :
    ∃ a b, (C.disk j.castSucc).IsFaceEdge S a b ∧ (C.disk j.succ).IsFaceEdge S a b ∧
      C.edge j = segment ℝ a b ∧ C.point j.castSucc.succ ∈ openSegment ℝ a b :=
  D.common_faceEdge_of_notMem_site (C.disk_mem _) (C.disk_mem _)
    (C.disk_injective.ne j.castSucc_lt_succ.ne) (C.point_mem_edge j) (C.internal_notMem_site j)

theorem segment_inter_edge (j : Fin n) :
    segment ℝ u.val v.val ∩ C.edge j = {C.point j.castSucc.succ} := by
  refine Set.Subsingleton.eq_singleton_of_mem ?_ ⟨C.point_mem_segment _, C.point_mem_edge j⟩
  obtain ⟨a, b, he, _, h, _⟩ := C.common_edge j
  rw [h]
  exact D.segment_inter_faceEdge_subsingleton C.ne C.clear C.nonadj (C.disk_mem _) he

theorem edge_injective : Function.Injective C.edge := by
  intro i j h
  have he : {C.point i.castSucc.succ} = ({C.point j.castSucc.succ} : Set Pt) := by
    rw [← C.segment_inter_edge, ← C.segment_inter_edge, h]
  exact Fin.castSucc_inj.mp (Fin.succ_inj.mp (C.point_injective (singleton_injective he)))

theorem consecutive_edges_ne {m : ℕ} (A : D.SegmentOrder u v (m + 1)) (i : Fin m) :
    A.edge i.castSucc ≠ A.edge i.succ :=
  A.edge_injective.ne i.castSucc_lt_succ.ne

theorem power_lt_left (j : Fin n) :
    (C.disk j.castSucc).power (C.point j.castSucc.castSucc) <
      (C.disk j.succ).power (C.point j.castSucc.castSucc) := by
  have hl := C.left_mem_face j.castSucc
  refine lt_of_le_of_ne (D.power_le_on_face (C.disk_mem _) hl) fun heq => ?_
  have h : C.point j.castSucc.castSucc ∈ C.edge j := by
    rw [edge, D.face_inter_face_eq_power_eq (C.disk_mem _) (C.disk_mem _)]
    exact ⟨hl, heq⟩
  exact (Fin.strictMono_castSucc j.castSucc_lt_succ).not_ge ((C.point_mem_face_iff _ _).mp h.2).1

theorem power_eq_at_cut (j : Fin n) :
    (C.disk j.castSucc).power (C.point j.castSucc.succ) =
      (C.disk j.succ).power (C.point j.castSucc.succ) :=
  D.power_eq_of_mem_faces (C.disk_mem _) (C.disk_mem _)
    (C.point_mem_edge j).1 (C.point_mem_edge j).2

theorem power_eq_iff_on_line (j : Fin n) {p : Pt} (hp : p ∈ line[ℝ, u.val, v.val]) :
    (C.disk j.castSucc).power p = (C.disk j.succ).power p ↔ p = C.point j.castSucc.succ := by
  refine ⟨fun heq => ?_, by rintro rfl; exact C.power_eq_at_cut j⟩
  by_contra hne
  have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne hp (C.point_mem_line _) hne
  have hm := C.point_mem_line j.castSucc.castSucc
  rw [← hl] at hm
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  apply (C.power_lt_left j).ne
  rw [← sub_eq_zero, ← Disk.powerDiff_apply, ← hs, apply_lineMap, Disk.powerDiff_apply,
    Disk.powerDiff_apply, heq, C.power_eq_at_cut, sub_self, sub_self, lineMap_same_apply]

theorem line_inter_edge (j : Fin n) :
    (line[ℝ, u.val, v.val] : Set Pt) ∩ C.edge j = {C.point j.castSucc.succ} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨C.point_mem_line _, C.point_mem_edge j⟩)
  rintro p ⟨hp, h₁, h₂⟩
  exact (C.power_eq_iff_on_line j hp).mp
    (D.power_eq_of_mem_faces (C.disk_mem _) (C.disk_mem _) h₁ h₂)

theorem edge_site_notMem_line (j : Fin n) {p : Pt} (hp : p ∈ C.edge j) (hs : p ∈ S) :
    p ∉ line[ℝ, u.val, v.val] := by
  intro h
  have he : p = C.point j.castSucc.succ := by
    rw [← mem_singleton_iff, ← C.line_inter_edge]
    exact ⟨h, hp⟩
  exact C.internal_notMem_site j (he ▸ hs)

theorem edge_not_subset_line (j : Fin n) : ¬C.edge j ⊆ (line[ℝ, u.val, v.val] : Set Pt) := by
  obtain ⟨a, b, he, _, hab, _⟩ := C.common_edge j
  have ha : a ∈ C.edge j := by rw [hab]; exact left_mem_segment ..
  exact fun h => C.edge_site_notMem_line j ha he.left_mem.1 (h ha)

end SegmentOrder

end DelaunayTriangulation
end DelaunayChains
