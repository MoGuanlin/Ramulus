module

public import DelaunayStretch.Criticality.LadderSymmetry

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side Set
open scoped ComplexConjugate

variable {n : ℕ} (C : DiskChain n) (σ : Symmetry)

def symmetryMap : Pt ≃ᵃⁱ[ℝ] Pt :=
  match σ with
  | .reflect =>
    let b := Complex.orthonormalBasisOneI.repr
    ((b.symm.trans Complex.conjLIE).trans b).toAffineIsometryEquiv
  | .reverse => AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ (C.pos .source) (C.pos .sink))

theorem symmetryMap_reflect_apply (p : Pt) :
    C.symmetryMap .reflect p = !₂[x p, -y p] := by
  change Complex.orthonormalBasisOneI.repr
    (conj (Complex.orthonormalBasisOneI.repr.symm p)) = _
  apply PiLp.ext
  intro i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  simp [x, y]

theorem symmetryMap_reverse_apply (p : Pt) :
    C.symmetryMap .reverse p = C.pos .source + C.pos .sink - p := by
  rw [symmetryMap, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
    sub_add_eq_add_sub, midpoint_add_self]

@[simp] theorem x_symmetryMap_reflect (p : Pt) : x (C.symmetryMap .reflect p) = x p := by
  rw [C.symmetryMap_reflect_apply]
  rfl

@[simp] theorem x_symmetryMap_reverse (p : Pt) :
    x (C.symmetryMap .reverse p) = x (C.pos .source) + x (C.pos .sink) - x p := by
  rw [C.symmetryMap_reverse_apply]
  rfl

@[simp] theorem y_symmetryMap (p : Pt) : y (C.symmetryMap σ p) = -y p := by
  cases σ with
  | reflect => rw [C.symmetryMap_reflect_apply]; rfl
  | reverse =>
    rw [C.symmetryMap_reverse_apply]
    change y (C.pos .source) + y (C.pos .sink) - y p = _
    rw [C.source_axis, C.sink_axis, zero_add, zero_sub]

theorem symmetryMap_reflect_of_axis {p : Pt} (hp : y p = 0) : C.symmetryMap .reflect p = p := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨C.x_symmetryMap_reflect p, ?_⟩)
  change y (C.symmetryMap .reflect p) = y p
  rw [C.y_symmetryMap, hp, neg_zero]

@[simp] theorem symmetryMap_symmetryMap (p : Pt) : C.symmetryMap σ (C.symmetryMap σ p) = p := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (C.symmetryMap σ (C.symmetryMap σ p)) = x p
    cases σ <;> simp
  · change y (C.symmetryMap σ (C.symmetryMap σ p)) = y p
    simp

theorem strictMono_x_symmetryMap {m : ℕ} {f : Fin m → Pt} (hf : StrictMono fun i => x (f i)) :
    StrictMono fun i => x (C.symmetryMap σ (f (σ.index i))) := by
  intro i j hij
  cases σ with
  | reflect => simpa only [x_symmetryMap_reflect, Symmetry.reflect_index] using hf hij
  | reverse =>
    simp only [x_symmetryMap_reverse, Symmetry.reverse_index, sub_lt_sub_iff_left]
    exact hf (Fin.rev_lt_rev.mpr hij)

theorem radial_symmetryMap_reflect (O : Disk) (s : Side) (p : Pt) :
    (O.map (C.symmetryMap .reflect)).radial s (C.symmetryMap .reflect p) =
      O.radial s.opposite p := by
  cases s <;> simp [Disk.radial, Disk.map, neg_add_eq_sub]

theorem radial_symmetryMap_reverse (O : Disk) (s : Side) (p : Pt) :
    (O.map (C.symmetryMap .reverse)).radial s (C.symmetryMap .reverse p) =
      conj (O.radial s.opposite p) := by
  cases s <;> apply Complex.ext <;>
    simp [Disk.radial, Disk.map, neg_add_eq_sub, sub_sub_sub_cancel_left, neg_sub]

theorem arcPos_symmetryMap_reflect (O : Disk) (s : Side) (p : Pt) :
    (O.map (C.symmetryMap .reflect)).arcPos s (C.symmetryMap .reflect p) =
      O.arcPos s.opposite p := by
  rw [Disk.arcPos, C.radial_symmetryMap_reflect, Disk.arcPos]

theorem arcPos_symmetryMap_reverse (O : Disk) (s : Side) (h : |y O.center| < O.radius)
    {p : Pt} (hp : p ∈ O.circle) (hs : 0 ≤ s.opposite.height p) :
    (O.map (C.symmetryMap .reverse)).arcPos s (C.symmetryMap .reverse p) =
      -O.arcPos s.opposite p := by
  have ha := (Complex.mem_slitPlane_iff_arg.mp (O.radial_mem_slitPlane s.opposite h hp hs)).1
  rw [Disk.arcPos, C.radial_symmetryMap_reverse, Complex.arg_conj, ite_eq_right ha, Disk.arcPos]

theorem formalRail_symmetry (i : Fin (n + 1)) (s : Side) :
    formalRail (fun j => (C.disk (σ.index j)).map (C.symmetryMap σ))
      (fun a => C.symmetryMap σ (C.pos (σ.tagPerm a))) i s =
        C.rail (σ.index i) s.opposite := by
  simp only [formalRail, rail, Symmetry.tagPerm_tag]
  cases σ with
  | reflect =>
    rw [C.arcPos_symmetryMap_reflect, C.arcPos_symmetryMap_reflect]
    rfl
  | reverse =>
    simp only [Symmetry.reverse_index, Fin.rev_succ, Fin.rev_castSucc]
    rw [C.arcPos_symmetryMap_reverse _ s (C.abs_y_center_lt_radius _) (C.entrance_on _ _)
      (C.tag_height_nonneg _ _), C.arcPos_symmetryMap_reverse _ s (C.abs_y_center_lt_radius _)
      (C.exit_on _ _) (C.tag_height_nonneg _ _), neg_sub_neg]
    rfl

def symmetry : DiskChain n where
  disk i := (C.disk (σ.index i)).map (C.symmetryMap σ)
  pos a := C.symmetryMap σ (C.pos (σ.tagPerm a))
  contact k := C.symmetryMap σ (C.contact (σ.index k))
  start := by cases σ <;> simp [C.start, C.finish]
  finish := by cases σ <;> simp [C.start, C.finish]
  axis k := by rw [C.y_symmetryMap, C.axis, neg_zero]
  source_on := by
    rw [Disk.mem_circle_map]
    cases σ <;> simp [C.source_on, C.sink_on]
  sink_on := by
    rw [Disk.mem_circle_map]
    cases σ <;> simp [C.source_on, C.sink_on]
  crossing j := by
    have hi : (C.disk (σ.index j.castSucc)).circle ∩ (C.disk (σ.index j.succ)).circle =
        {C.pos (.gate (σ.index j) upper), C.pos (.gate (σ.index j) lower)} := by
      cases σ with
      | reflect => exact C.crossing j
      | reverse =>
        simp only [Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_succ]
        rw [inter_comm, C.crossing]
    rw [Disk.circle_map, Disk.circle_map, ← image_inter (C.symmetryMap σ).injective,
      hi, image_pair, Set.pair_comm]
    rfl
  straddle j := by
    rw [C.y_symmetryMap, C.y_symmetryMap]
    exact ⟨neg_pos.mpr (C.straddle (σ.index j)).2, neg_neg_of_pos (C.straddle (σ.index j)).1⟩
  contact_mem j := by
    let e := C.symmetryMap σ
    have hseg (a b : Pt) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
      image_openSegment ℝ e.toAffineEquiv.toAffineMap a b
    rw [σ.index_gate, ← hseg, openSegment_symm]
    exact mem_image_of_mem e (C.contact_mem (σ.index j))
  centers := C.strictMono_x_symmetryMap σ (f := fun i => (C.disk i).center) C.centers
  contacts := C.strictMono_x_symmetryMap σ (f := C.contact) C.contacts
  ordered i s := by
    have h := C.rail_nonneg (σ.index i) s.opposite
    rw [← C.formalRail_symmetry σ i s, formalRail,
      mul_nonneg_iff_of_pos_left (Disk.radius_pos _), sub_nonneg] at h
    exact h

theorem symmetry_disk (i : Fin (n + 1)) :
    (C.symmetry σ).disk i = (C.disk (σ.index i)).map (C.symmetryMap σ) := rfl

theorem symmetry_pos (a : Tag n) :
    (C.symmetry σ).pos a = C.symmetryMap σ (C.pos (σ.tagPerm a)) := rfl

theorem symmetry_contact (k : Fin (n + 2)) :
    (C.symmetry σ).contact k = C.symmetryMap σ (C.contact (σ.index k)) := rfl

@[simp] theorem symmetry_source : (C.symmetry σ).pos .source = C.pos .source := by
  rw [C.symmetry_pos]
  cases σ with
  | reflect => exact C.symmetryMap_reflect_of_axis C.source_axis
  | reverse => exact AffineIsometryEquiv.pointReflection_midpoint_right _ _

@[simp] theorem symmetry_sink : (C.symmetry σ).pos .sink = C.pos .sink := by
  rw [C.symmetry_pos]
  cases σ with
  | reflect => exact C.symmetryMap_reflect_of_axis C.sink_axis
  | reverse => exact AffineIsometryEquiv.pointReflection_midpoint_left _ _

@[simp] theorem symmetryMap_symmetry : (C.symmetry σ).symmetryMap σ = C.symmetryMap σ := by
  cases σ <;> simp [symmetryMap]

@[simp] theorem symmetry_symmetry : (C.symmetry σ).symmetry σ = C := by
  apply eq_of_disk_pos_eq
  · funext i
    simp only [symmetry_disk, Symmetry.index_index, symmetryMap_symmetry, Disk.map,
      symmetryMap_symmetryMap]
  · funext a
    simp only [symmetry_pos, Symmetry.tagPerm_tagPerm, symmetryMap_symmetry, symmetryMap_symmetryMap]

theorem symmetry_g (k : Fin (n + 2)) : (C.symmetry σ).g k = C.g (σ.index k) := by
  rw [g, C.symmetry_pos, C.symmetry_pos, σ.tagPerm_tag, σ.tagPerm_tag, AffineIsometryEquiv.dist_map]
  exact C.dist_opposite _ upper

theorem symmetry_h (k : Fin (n + 2)) : (C.symmetry σ).h k = C.h (σ.index k) := by
  rw [h, C.symmetry_g, h]

theorem symmetry_radius (i : Fin (n + 1)) :
    ((C.symmetry σ).disk i).radius = (C.disk (σ.index i)).radius := rfl

theorem symmetry_rail (i : Fin (n + 1)) (s : Side) :
    (C.symmetry σ).rail i s = C.rail (σ.index i) s.opposite :=
  C.formalRail_symmetry σ i s

theorem symmetry_rail_index (i : Fin (n + 1)) (s : Side) :
    (C.symmetry σ).rail (σ.index i) s.opposite = C.rail i s := by
  rw [C.symmetry_rail, σ.index_index, opposite_opposite]

theorem isWedge_symmetry_iff (i : Fin (n + 1)) :
    (C.symmetry σ).IsWedge (σ.index i) ↔ C.IsWedge i := by
  constructor
  · rintro ⟨s, hs⟩
    rw [C.symmetry_rail, σ.index_index] at hs
    exact ⟨s.opposite, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s.opposite, (C.symmetry_rail_index σ i s).trans hs⟩

theorem symmetry_meanRailAngle (i : Fin (n + 1)) :
    (C.symmetry σ).meanRailAngle i = C.meanRailAngle (σ.index i) := by
  apply mul_left_cancel₀ ((C.symmetry σ).disk i).radius_pos.ne'
  rw [← mean_rail_eq, C.symmetry_rail, C.symmetry_rail, C.symmetry_radius, ← C.mean_rail_eq,
    opposite_upper, opposite_lower, add_comm]

theorem symmetry_weight (e : Edge n) : (C.symmetry σ).weight (σ.edgePerm e) = C.weight e := by
  cases e with
  | rail i s => exact C.symmetry_rail_index σ i s
  | rung j =>
    rw [σ.edgePerm_rung, weight, C.symmetry_g, σ.index_gate, σ.index_index, weight]

@[simp] theorem symmetry_L : (C.symmetry σ).L = C.L := by
  rw [L, C.symmetry_source, C.symmetry_sink, L]

@[simp] theorem symmetry_P : (C.symmetry σ).P = C.P := σ.P_eq (C.symmetry_weight σ)

theorem symmetry_ratio : (C.symmetry σ).P / (C.symmetry σ).L = C.P / C.L := by
  rw [C.symmetry_P, C.symmetry_L]

theorem critical_symmetry_iff (e : Edge n) :
    Critical (C.symmetry σ).weight (σ.edgePerm e) ↔ Critical C.weight e :=
  σ.critical_iff (C.symmetry_weight σ) e

theorem critical_symmetry_rail_iff (i : Fin (n + 1)) (s : Side) :
    Critical (C.symmetry σ).weight (.rail (σ.index i) s.opposite) ↔ Critical C.weight (.rail i s) :=
  C.critical_symmetry_iff σ (.rail i s)

theorem critical_symmetry_rung_iff (j : Fin n) :
    Critical (C.symmetry σ).weight (.rung (σ.index j)) ↔ Critical C.weight (.rung j) :=
  C.critical_symmetry_iff σ (.rung j)

end DelaunayStretch.DiskChain
