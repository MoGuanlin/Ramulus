module

public import DelaunayChains.ChainReduction.SegmentOrder
public import DelaunayChains.DiskChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains
open AffineMap Ladder Side

theorem Disk.powerDiff_sub_of_y_eq (O O' : Disk) {p q : Pt} (hy : y p = y q) :
    O.powerDiff O' p - O.powerDiff O' q =
      2 * (x O'.center - x O.center) * (x p - x q) := by
  rw [Disk.powerDiff_apply, Disk.powerDiff_apply, Disk.power_sub, Disk.power_sub]
  unfold y at hy
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, PiLp.sub_apply, hy, x]
  ring

theorem Disk.abs_sub_x_le (O : Disk) {p q : Pt} (hp : p ∈ O.closedDisk) (hq : q ∈ O.circle)
    (hy : y p = y q) : |x p - x O.center| ≤ |x q - x O.center| := by
  have hd := ((O.mem_closedDisk p).mp hp).trans_eq ((O.mem_circle q).mp hq).symm
  rwa [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_coordinates, dist_sq_coordinates,
    hy, add_le_add_iff_right, sq_le_sq] at hd

theorem ChainReduction.line_eq_axis {a b : Pt} (ha : y a = 0) (hb : y b = 0)
    (hx : x a < x b) : (line[ℝ, a, b] : Set Pt) = {p | y p = 0} := by
  ext p
  change p ∈ line[ℝ, a, b] ↔ y p = 0
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lineMap_apply_module']
    change t * (y b - y a) + y a = 0
    simp [ha, hb]
  · intro hp
    let t := (x p - x a) / (x b - x a)
    refine ⟨t, ?_⟩
    rw [lineMap_apply_module']
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change t * (x b - x a) + x a = x p
      rw [show t * (x b - x a) = x p - x a from div_mul_cancel₀ _ (sub_pos.mpr hx).ne',
        sub_add_cancel]
    · change t * (y b - y a) + y a = y p
      simp [ha, hb, hp]

namespace DelaunayTriangulation.SegmentOrder

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S} {n : ℕ}
  (C : D.SegmentOrder u v n)

theorem point_x (k) : x (C.point k) = C.t k * (x v.val - x u.val) + x u.val := by
  rw [point, lineMap_apply_module']
  rfl

theorem axis (hu : y u.val = 0) (hv : y v.val = 0) (k) : y (C.point k) = 0 := by
  rw [point, lineMap_apply_module]
  change (1 - C.t k) * y u.val + C.t k * y v.val = 0
  simp [hu, hv]

theorem contacts (hx : x u.val < x v.val) : StrictMono fun k => x (C.point k) := by
  intro k l h
  simp only [C.point_x]
  exact add_lt_add_left (mul_lt_mul_of_pos_right (C.increasing h) (sub_pos.mpr hx)) _

theorem axis_inter_edge (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (j : Fin n) : {p | y p = 0} ∩ C.edge j = {C.point j.castSucc.succ} := by
  rw [← ChainReduction.line_eq_axis hu hv hx, C.line_inter_edge]

structure IsGate (j : Fin n) (a b : Pt) : Prop where
  height : y b ≤ y a
  left : (C.disk j.castSucc).IsFaceEdge S a b
  right : (C.disk j.succ).IsFaceEdge S a b
  edge_eq : C.edge j = segment ℝ a b
  contact_mem : C.point j.castSucc.succ ∈ openSegment ℝ a b

theorem exists_gate (j : Fin n) : ∃ f : Side → Pt, C.IsGate j (f upper) (f lower) := by
  obtain ⟨a, b, hl, hr, he, hc⟩ := C.common_edge j
  rcases le_total (y b) (y a) with h | h
  · exact ⟨(fun | upper => a | lower => b), h, hl, hr, he, hc⟩
  · exact ⟨(fun | upper => b | lower => a), h, hl.symm, hr.symm,
      he.trans (segment_symm ..), by rwa [openSegment_symm]⟩

def pos : Tag n → Pt
  | .source => u.val
  | .gate j s => (C.exists_gate j).choose s
  | .sink => v.val

@[simp] theorem pos_source : C.pos .source = u.val := rfl
@[simp] theorem pos_sink : C.pos .sink = v.val := rfl

theorem gate (j : Fin n) : C.IsGate j (C.pos (.gate j upper)) (C.pos (.gate j lower)) :=
  (C.exists_gate j).choose_spec

theorem gate_vertex (j : Fin n) (s : Side) :
    C.pos (.gate j s) ∈ (C.disk j.castSucc).boundarySites S ∩ (C.disk j.succ).boundarySites S := by
  have h := C.gate j
  cases s
  · exact ⟨h.left.left_mem, h.right.left_mem⟩
  · exact ⟨h.left.right_mem, h.right.right_mem⟩

theorem crossing (j : Fin n) :
    (C.disk j.castSucc).circle ∩ (C.disk j.succ).circle =
      {C.pos (.gate j upper), C.pos (.gate j lower)} := by
  have h := C.gate j
  exact Disk.circle_inter_circle_of_two (C.disk_injective.ne j.castSucc_lt_succ.ne) h.left.ne
    ⟨h.left.left_mem.2, h.right.left_mem.2⟩ ⟨h.left.right_mem.2, h.right.right_mem.2⟩

theorem contact_interior (j : Fin n) :
    C.point j.castSucc.succ ∈ (C.disk j.castSucc).openDisk ∩ (C.disk j.succ).openDisk := by
  have h := C.gate j
  exact ⟨h.left.openSegment_subset_openDisk h.contact_mem,
    h.right.openSegment_subset_openDisk h.contact_mem⟩

theorem straddle (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (j : Fin n) : 0 < y (C.pos (.gate j upper)) ∧ y (C.pos (.gate j lower)) < 0 := by
  have g := C.gate j
  have h : (0 : ℝ) ∈ openSegment ℝ (y (C.pos (.gate j lower))) (y (C.pos (.gate j upper))) := by
    rw [openSegment_symm]
    obtain ⟨a, b, ha, hb, hab, he⟩ := g.contact_mem
    exact ⟨a, b, ha, hb, hab, (congrArg y he).trans (C.axis hu hv _)⟩
  rcases g.height.eq_or_lt with heq | hlt
  · rw [heq, openSegment_same, Set.mem_singleton_iff] at h
    have he : C.pos (.gate j upper) = C.point j.castSucc.succ := by
      rw [← Set.mem_singleton_iff, ← C.axis_inter_edge hu hv hx, g.edge_eq]
      exact ⟨h.symm, left_mem_segment ..⟩
    exact (C.internal_notMem_site j (he ▸ g.left.left_mem.1)).elim
  · rw [openSegment_eq_Ioo hlt] at h
    exact ⟨h.2, h.1⟩

theorem power_sub_on_axis (hu : y u.val = 0) (hv : y v.val = 0) (j : Fin n)
    {p : Pt} (hp : y p = 0) :
    (C.disk j.castSucc).power p - (C.disk j.succ).power p =
      2 * (x (C.disk j.succ).center - x (C.disk j.castSucc).center) *
        (x p - x (C.point j.castSucc.succ)) := by
  have h := (C.disk j.castSucc).powerDiff_sub_of_y_eq (C.disk j.succ)
    (hp.trans (C.axis hu hv j.castSucc.succ).symm)
  rwa [Disk.powerDiff_apply, Disk.powerDiff_apply, C.power_eq_at_cut, sub_self, sub_zero] at h

theorem centers (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val) :
    StrictMono fun i => x (C.disk i).center := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  have h := sub_neg.mpr (C.power_lt_left j)
  rw [C.power_sub_on_axis hu hv j (C.axis hu hv _)] at h
  have hd := sub_neg.mpr (C.contacts hx j.castSucc.castSucc_lt_succ)
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_neg_left h hd.le) zero_le_two)

theorem power_lt_iff_on_axis (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (j : Fin n) {p : Pt} (hp : y p = 0) :
    ((C.disk j.castSucc).power p < (C.disk j.succ).power p ↔ x p < x (C.point j.castSucc.succ)) ∧
    ((C.disk j.succ).power p < (C.disk j.castSucc).power p ↔ x (C.point j.castSucc.succ) < x p) := by
  have hs := mul_pos zero_lt_two (sub_pos.mpr (C.centers hu hv hx j.castSucc_lt_succ))
  constructor
  · rw [← sub_neg, C.power_sub_on_axis hu hv j hp]
    exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hs.le),
      fun h => mul_neg_of_pos_of_neg hs (sub_neg.mpr h)⟩
  · rw [← sub_pos, C.power_sub_on_axis hu hv j hp, mul_pos_iff_of_pos_left hs, sub_pos]

theorem openSegment_subset_openDisk (i : Fin (n + 1)) :
    openSegment ℝ (C.point i.castSucc) (C.point i.succ) ⊆ (C.disk i).openDisk :=
  openSegment_subset_ball_of_ne ((C.disk i).face_subset_closedDisk S (C.left_mem_face i))
    ((C.disk i).face_subset_closedDisk S (C.right_mem_face i))
    (C.point_injective.ne i.castSucc_lt_succ.ne)

theorem abs_y_center_lt_radius (hu : y u.val = 0) (hv : y v.val = 0) (i : Fin (n + 1)) :
    |y (C.disk i).center| < (C.disk i).radius := by
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (C.point i.castSucc) (C.point i.succ)
  have hd := ((C.disk i).mem_openDisk _).mp (C.openSegment_subset_openDisk i hm)
  have hy : y (midpoint ℝ (C.point i.castSucc) (C.point i.succ)) = 0 := by
    obtain ⟨a, b, _, _, _, he⟩ := hm
    rw [← he]
    change a * y (C.point i.castSucc) + b * y (C.point i.succ) = 0
    simp [C.axis hu hv]
  rw [← sq_lt_sq₀ dist_nonneg (C.disk i).radius_pos.le, dist_sq_coordinates,
    hy, zero_sub, neg_sq] at hd
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd)
    (C.disk i).radius_pos.le

theorem source_lt_center (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val) :
    x u.val < x (C.disk 0).center := by
  have h := (C.disk 0).abs_sub_x_le ((C.disk 0).face_subset_closedDisk S (C.right_mem_face 0))
    C.first_vertex.2 ((C.axis hu hv _).trans hu.symm)
  have ht : x u.val < x (C.point (0 : Fin (n + 1)).succ) := by
    rw [← C.point_zero]
    exact C.contacts hx (Fin.succ_pos _)
  by_contra! he
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
  linarith only [ht, (le_abs_self _).trans h]

theorem center_lt_sink (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val) :
    x (C.disk (Fin.last n)).center < x v.val := by
  have h := (C.disk (Fin.last n)).abs_sub_x_le
    ((C.disk _).face_subset_closedDisk S (C.left_mem_face (Fin.last n))) C.last_vertex.2
    ((C.axis hu hv _).trans hv.symm)
  have ht : x (C.point (Fin.last n).castSucc) < x v.val := by
    rw [← C.point_last]
    exact C.contacts hx (Fin.castSucc_lt_last _)
  by_contra! he
  rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
  linarith only [ht, (neg_le_abs _).trans h]

theorem entrance_vertex (i : Fin (n + 1)) (s : Side) :
    C.pos (tag i.castSucc s) ∈ (C.disk i).boundarySites S := by
  cases i using Fin.cases with
  | zero => exact C.first_vertex
  | succ j => rw [Fin.castSucc_succ, tag_gate]; exact (C.gate_vertex j s).2

theorem exit_vertex (i : Fin (n + 1)) (s : Side) :
    C.pos (tag i.succ s) ∈ (C.disk i).boundarySites S := by
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last]; exact C.last_vertex
  | cast j => rw [tag_gate]; exact (C.gate_vertex j s).1

theorem pos_mem_site (a : Tag n) : C.pos a ∈ S := by
  cases a with
  | source => exact u.property
  | sink => exact v.property
  | gate j s => exact (C.gate_vertex j s).1.1

def site (a : Tag n) : S := ⟨C.pos a, C.pos_mem_site a⟩

@[simp] theorem site_source : C.site .source = u := rfl
@[simp] theorem site_sink : C.site .sink = v := rfl

theorem gate_adj (j : Fin n) :
    D.graph.Adj (C.site (.gate j upper)) (C.site (.gate j lower)) :=
  D.adj_of_faceEdge (C.disk_mem _) (C.gate j).left

end DelaunayTriangulation.SegmentOrder
end DelaunayChains
