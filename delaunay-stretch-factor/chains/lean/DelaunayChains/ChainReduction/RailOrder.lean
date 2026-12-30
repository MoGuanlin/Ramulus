module

public import DelaunayChains.ChainReduction.AlignedCrossings
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains
open Ladder Side Set
open scoped Real

def Side.height (s : Side) (p : Pt) : ℝ :=
  match s with
  | upper => y p
  | lower => -y p

theorem Side.height_eq_zero_iff (s : Side) (p : Pt) : s.height p = 0 ↔ y p = 0 := by
  cases s <;> simp [height]

namespace Disk

variable (O : Disk) (s : Side)

def arcPoint (θ : ℝ) : Pt :=
  !₂[x O.center + O.radius * Real.sin θ,
    match s with
    | upper => y O.center + O.radius * Real.cos θ
    | lower => y O.center - O.radius * Real.cos θ]

theorem x_arcPoint (θ : ℝ) : x (O.arcPoint s θ) = x O.center + O.radius * Real.sin θ := rfl

theorem height_arcPoint (θ : ℝ) :
    s.height (O.arcPoint s θ) = s.height O.center + O.radius * Real.cos θ := by
  cases s
  · rfl
  · change -(y O.center - O.radius * Real.cos θ) = -y O.center + O.radius * Real.cos θ
    rw [neg_sub, sub_eq_neg_add]

theorem continuous_arcPoint : Continuous (O.arcPoint s) := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · exact continuous_const.add (continuous_const.mul Real.continuous_sin)
  · cases s
    · exact continuous_const.add (continuous_const.mul Real.continuous_cos)
    · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)

theorem radial_arcPoint (θ : ℝ) :
    O.radial s (O.arcPoint s θ) =
      O.radius * (Complex.cos θ + Complex.sin θ * Complex.I) := by
  cases s <;> apply Complex.ext <;>
    simp [radial, arcPoint, x, y, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem arcPoint_mem_circle (θ : ℝ) : O.arcPoint s θ ∈ O.circle := by
  have hz : O.radial s O.center = 0 := by
    cases s <;> apply Complex.ext <;> simp [radial]
  rw [mem_circle, ← O.norm_radial_sub s, hz, sub_zero, radial_arcPoint, norm_mul,
    Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_of_nonneg O.radius_pos.le]

theorem arcPoint_arcPos {p : Pt} (hp : p ∈ O.circle) : O.arcPoint s (O.arcPos s p) = p := by
  rw [← dist_eq_zero, ← O.norm_radial_sub s, radial_arcPoint, arcPos,
    ← O.norm_radial s p hp, Complex.norm_mul_cos_add_sin_mul_I, sub_self, norm_zero]

theorem arcPos_arcPoint {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    O.arcPos s (O.arcPoint s θ) = θ := by
  rw [arcPos, radial_arcPoint, Complex.arg_mul_cos_add_sin_mul_I O.radius_pos hθ]

theorem arcPos_injOn : InjOn (O.arcPos s) O.circle :=
  (show LeftInvOn (O.arcPoint s) (O.arcPos s) O.circle from
    fun _ hp => O.arcPoint_arcPos s hp).injOn

def arcHalfAngle : ℝ := Real.arccos (-s.height O.center / O.radius)

theorem arcHalfAngle_spec (h : |y O.center| < O.radius) :
    O.arcHalfAngle s ∈ Ioo 0 π ∧
      O.radius * Real.cos (O.arcHalfAngle s) = -s.height O.center := by
  have ha : |-s.height O.center / O.radius| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
    cases s <;> simpa [height] using h
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  refine ⟨⟨Real.arccos_pos.mpr hr, Real.arccos_lt_pi.mpr hl⟩, ?_⟩
  rw [arcHalfAngle, Real.cos_arccos hl.le hr.le, mul_div_cancel₀ _ O.radius_pos.ne']

theorem height_arcPoint_nonneg_iff (h : |y O.center| < O.radius) {θ : ℝ} (hθ : |θ| ≤ π) :
    0 ≤ s.height (O.arcPoint s θ) ↔ θ ∈ Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s) := by
  obtain ⟨ha, hc⟩ := O.arcHalfAngle_spec s h
  rw [height_arcPoint, ← neg_le_iff_add_nonneg', ← hc, mul_le_mul_iff_right₀ O.radius_pos,
    ← Real.cos_abs θ, Real.strictAntiOn_cos.le_iff_ge (Ioo_subset_Icc_self ha)
      ⟨abs_nonneg _, hθ⟩, abs_le, mem_Icc]

theorem arcPos_mem_iff (h : |y O.center| < O.radius) {p : Pt} (hp : p ∈ O.circle) :
    O.arcPos s p ∈ Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s) ↔ 0 ≤ s.height p := by
  rw [← O.height_arcPoint_nonneg_iff s h (θ := O.arcPos s p) (Complex.abs_arg_le_pi _),
    O.arcPoint_arcPos s hp]

theorem arcPos_left {p : Pt} (hp : p ∈ O.circle) (hy : y p = 0) (hx : x p < x O.center) :
    O.arcPos s p = -(O.arcHalfAngle s) := by
  rw [arcPos, Complex.arg_of_im_neg (show (O.radial s p).im < 0 from sub_neg.mpr hx),
    O.norm_radial s p hp]
  cases s <;> simp [radial, arcHalfAngle, height, hy]

theorem arcPos_right {p : Pt} (hp : p ∈ O.circle) (hy : y p = 0) (hx : x O.center < x p) :
    O.arcPos s p = O.arcHalfAngle s := by
  rw [arcPos, Complex.arg_of_im_pos (show 0 < (O.radial s p).im from sub_pos.mpr hx),
    O.norm_radial s p hp]
  cases s <;> simp [radial, arcHalfAngle, height, hy]

theorem axis_ends (h : |y O.center| < O.radius) {c : Pt} (hy : y c = 0) (hc : c ∈ O.openDisk) :
    (y (O.arcPoint s (-(O.arcHalfAngle s))) = 0 ∧ x (O.arcPoint s (-(O.arcHalfAngle s))) < x c) ∧
    (y (O.arcPoint s (O.arcHalfAngle s)) = 0 ∧ x c < x (O.arcPoint s (O.arcHalfAngle s))) := by
  obtain ⟨ha, hcos⟩ := O.arcHalfAngle_spec s h
  have hr : y (O.arcPoint s (O.arcHalfAngle s)) = 0 := by
    rw [← s.height_eq_zero_iff, height_arcPoint, hcos, add_neg_cancel]
  have hd := ((O.mem_openDisk c).mp hc).trans_eq
    ((O.mem_circle _).mp (O.arcPoint_mem_circle s (O.arcHalfAngle s))).symm
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_coordinates, dist_sq_coordinates,
    hy, hr, add_lt_add_iff_right, sq_lt_sq, x_arcPoint, add_sub_cancel_left,
    abs_of_pos (mul_pos O.radius_pos (Real.sin_pos_of_mem_Ioo ha))] at hd
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  refine ⟨⟨?_, ?_⟩, hr, ?_⟩
  · rw [← s.height_eq_zero_iff, height_arcPoint, Real.cos_neg, hcos, add_neg_cancel]
  · rw [x_arcPoint, Real.sin_neg, mul_neg]
    linarith only [hl]
  · rw [x_arcPoint]
    linarith only [hu]

theorem arcPos_mem_of_power (h : |y O.center| < O.radius) {Q : Disk} {a p : Pt}
    (ha : ∀ q ∈ O.circle ∩ Q.circle, 0 ≤ s.height q → q = a)
    {θ : ℝ} (hθ : θ ∈ Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s))
    (hQ : Q.power (O.arcPoint s θ) ≤ 0)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) (hpQ : 0 ≤ Q.power p) :
    O.arcPos s a ∈ uIcc θ (O.arcPos s p) := by
  have hcont : Continuous fun t => Q.power (O.arcPoint s t) :=
    (((O.continuous_arcPoint s).dist continuous_const).pow 2).sub continuous_const
  have hp' : 0 ≤ Q.power (O.arcPoint s (O.arcPos s p)) := by rwa [O.arcPoint_arcPos s hp]
  obtain ⟨t, ht, htQ⟩ := intermediate_value_uIcc (a := θ) (b := O.arcPos s p)
    hcont.continuousOn (mem_uIcc_of_le hQ hp')
  have ht' := uIcc_subset_Icc hθ ((O.arcPos_mem_iff s h hp).mpr hs) ht
  have htπ := (abs_le.mpr ht').trans_lt (O.arcHalfAngle_spec s h).1.2
  have he := ha _ ⟨O.arcPoint_mem_circle s t, (Q.power_eq_zero_iff _).mp htQ⟩
    ((O.height_arcPoint_nonneg_iff s h htπ.le).mpr ht')
  rw [← he, O.arcPos_arcPoint s (Ioo_subset_Ioc_self (abs_lt.mp htπ))]
  exact ht

end Disk

theorem DiskChain.rail_eq_zero_iff {n : ℕ} (A : DiskChain n) (i : Fin (n + 1)) (s : Side) :
    A.rail i s = 0 ↔ A.pos (tag i.castSucc s) = A.pos (tag i.succ s) := by
  rw [rail, mul_eq_zero, or_iff_right (A.disk i).radius_pos.ne', sub_eq_zero, eq_comm]
  exact ((A.disk i).arcPos_injOn s).eq_iff (A.entrance_on i s) (A.exit_on i s)

namespace DelaunayTriangulation.SegmentOrder

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S} {n : ℕ}
  (C : D.SegmentOrder u v n)

theorem tag_height_nonneg (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (k : Fin (n + 2)) (s : Side) : 0 ≤ s.height (C.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => exact ((s.height_eq_zero_iff _).mpr hu).ge
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, pos_sink]
      exact ((s.height_eq_zero_iff _).mpr hv).ge
    | cast j =>
      rw [tag_gate]
      cases s
      · exact (C.straddle hu hv hx j).1.le
      · exact neg_nonneg.mpr (C.straddle hu hv hx j).2.le

theorem eq_gate_of_height (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (j : Fin n) (s : Side) (q : Pt)
    (hq : q ∈ (C.disk j.castSucc).circle ∩ (C.disk j.succ).circle)
    (hs : 0 ≤ s.height q) : q = C.pos (.gate j s) := by
  rw [C.crossing, mem_insert_iff, mem_singleton_iff] at hq
  obtain ⟨ha, hb⟩ := C.straddle hu hv hx j
  cases s
  · exact hq.resolve_right fun he => hb.not_ge (he ▸ hs : 0 ≤ y (C.pos (.gate j lower)))
  · exact hq.resolve_left fun he => ha.not_ge (he ▸ neg_nonneg.mp hs)

theorem entrance_first (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (i : Fin (n + 1)) (s : Side) {p : Pt} (hp : p ∈ (C.disk i).boundarySites S)
    (hs : 0 ≤ s.height p) :
    (C.disk i).arcPos s (C.pos (tag i.castSucc s)) ≤ (C.disk i).arcPos s p := by
  have h := C.abs_y_center_lt_radius hu hv i
  have ht := ((C.disk i).arcPos_mem_iff s h hp.2).mpr hs
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, tag_zero, pos_source,
      (C.disk 0).arcPos_left s C.first_vertex.2 hu (C.source_lt_center hu hv hx)]
    exact ht.1
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate]
    obtain ⟨hy, hl⟩ := ((C.disk j.succ).axis_ends s h
      (C.axis hu hv j.castSucc.succ) (C.contact_interior j).2).1
    have hneg := ((C.power_lt_iff_on_axis hu hv hx j hy).1.mpr hl).trans_eq
      (((C.disk j.succ).power_eq_zero_iff _).mpr ((C.disk j.succ).arcPoint_mem_circle s _))
    have hm := (C.disk j.succ).arcPos_mem_of_power s h (Q := C.disk j.castSucc)
      (fun q hq => C.eq_gate_of_height hu hv hx j s q ⟨hq.2, hq.1⟩)
      (left_mem_Icc.mpr (ht.1.trans ht.2)) hneg.le hp.2 hs
      (D.power_nonneg_of_mem_circumdisks (C.disk_mem _) hp.1)
    rw [uIcc_of_le ht.1] at hm
    exact hm.2

theorem exit_last (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (i : Fin (n + 1)) (s : Side) {p : Pt} (hp : p ∈ (C.disk i).boundarySites S)
    (hs : 0 ≤ s.height p) :
    (C.disk i).arcPos s p ≤ (C.disk i).arcPos s (C.pos (tag i.succ s)) := by
  have h := C.abs_y_center_lt_radius hu hv i
  have ht := ((C.disk i).arcPos_mem_iff s h hp.2).mpr hs
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, tag_last, pos_sink,
      (C.disk (Fin.last n)).arcPos_right s C.last_vertex.2 hv (C.center_lt_sink hu hv hx)]
    exact ht.2
  | cast j =>
    rw [tag_gate]
    obtain ⟨hy, hr⟩ := ((C.disk j.castSucc).axis_ends s h
      (C.axis hu hv j.castSucc.succ) (C.contact_interior j).1).2
    have hneg := ((C.power_lt_iff_on_axis hu hv hx j hy).2.mpr hr).trans_eq
      (((C.disk j.castSucc).power_eq_zero_iff _).mpr ((C.disk j.castSucc).arcPoint_mem_circle s _))
    have hm := (C.disk j.castSucc).arcPos_mem_of_power s h (Q := C.disk j.succ)
      (C.eq_gate_of_height hu hv hx j s)
      (right_mem_Icc.mpr (ht.1.trans ht.2)) hneg.le hp.2 hs
      (D.power_nonneg_of_mem_circumdisks (C.disk_mem _) hp.1)
    rw [uIcc_of_ge ht.2] at hm
    exact hm.1

theorem arcPos_mem_rail_iff (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (i : Fin (n + 1)) (s : Side) {p : Pt} (hp : p ∈ (C.disk i).boundarySites S) :
    (C.disk i).arcPos s p ∈ Icc ((C.disk i).arcPos s (C.pos (tag i.castSucc s)))
      ((C.disk i).arcPos s (C.pos (tag i.succ s))) ↔ 0 ≤ s.height p := by
  refine ⟨fun h => ?_, fun hs =>
    ⟨C.entrance_first hu hv hx i s hp hs, C.exit_last hu hv hx i s hp hs⟩⟩
  have hc := C.abs_y_center_lt_radius hu hv i
  have hl := ((C.disk i).arcPos_mem_iff s hc (C.entrance_vertex i s).2).mpr
    (C.tag_height_nonneg hu hv hx _ s)
  have hr := ((C.disk i).arcPos_mem_iff s hc (C.exit_vertex i s).2).mpr
    (C.tag_height_nonneg hu hv hx _ s)
  exact ((C.disk i).arcPos_mem_iff s hc hp.2).mp ⟨hl.1.trans h.1, h.2.trans hr.2⟩

theorem rail_order (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (i : Fin (n + 1)) (s : Side) :
    (C.disk i).arcPos s (C.pos (tag i.castSucc s)) ≤
      (C.disk i).arcPos s (C.pos (tag i.succ s)) :=
  C.entrance_first hu hv hx i s (C.exit_vertex i s) (C.tag_height_nonneg hu hv hx _ s)

def chain (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val) : DiskChain n where
  disk := C.disk
  pos := C.pos
  contact := C.point
  start := C.point_zero
  finish := C.point_last
  axis := C.axis hu hv
  source_on := C.first_vertex.2
  sink_on := C.last_vertex.2
  crossing := C.crossing
  straddle := C.straddle hu hv hx
  contact_mem j := (C.gate j).contact_mem
  centers := C.centers hu hv hx
  contacts := C.contacts hx
  ordered := C.rail_order hu hv hx

variable (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)

@[simp] theorem chain_disk : (C.chain hu hv hx).disk = C.disk := rfl
@[simp] theorem chain_pos : (C.chain hu hv hx).pos = C.pos := rfl
@[simp] theorem chain_contact : (C.chain hu hv hx).contact = C.point := rfl
@[simp] theorem chain_L : (C.chain hu hv hx).L = dist u.val v.val := rfl

@[simp] theorem chain_G (j : Fin n) : (C.chain hu hv hx).G j.castSucc.succ = C.edge j := by
  rw [DiskChain.G, tag_gate, tag_gate, chain_pos, (C.gate j).edge_eq]

theorem chain_rail_vertices (i : Fin (n + 1)) (s : Side) :
    (C.chain hu hv hx).pos (tag i.castSucc s) ∈ ((C.disk i).face S).extremePoints ℝ ∧
    (C.chain hu hv hx).pos (tag i.succ s) ∈ ((C.disk i).face S).extremePoints ℝ := by
  rw [Disk.extremePoints_face]
  exact ⟨C.entrance_vertex i s, C.exit_vertex i s⟩

end DelaunayTriangulation.SegmentOrder
end DelaunayChains
