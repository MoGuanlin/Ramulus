module

public import DelaunayStretch.Criticality.SlideGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Set Side
open scoped ContDiff Real Topology

namespace Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {a : ℝ} {b w : E → ℝ}

theorem contDiffAt_center_comp (T : Pt) (φ a : ℝ)
    (hb : ContDiffAt ℝ ∞ b p) (hw : ContDiffAt ℝ ∞ w p) (hu : w p ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (fun q => center T φ a (b q) (w q)) p := by
  have hd : ContDiffAt ℝ ∞ (fun q => (b q - a * Real.cos (w q)) / (2 * Real.sin (w q))) p :=
    (hb.sub (contDiffAt_const.mul hw.cos)).div (contDiffAt_const.mul hw.sin)
      (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hu)).ne'
  exact contDiffAt_const.add (contDiffAt_const.add (hd.smul_const _))

theorem contDiffAt_radius_comp (hb : ContDiffAt ℝ ∞ b p) (hw : ContDiffAt ℝ ∞ w p)
    (ha : 0 < a) (hv : 0 < b p) (hu : w p ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (fun q => radius a (b q) (w q)) p := by
  have hc : ContDiffAt ℝ ∞ (fun q => chordSq a (b q) (w q)) p :=
    (contDiffAt_const.add (hb.pow 2)).sub ((contDiffAt_const.mul hb).mul hw.cos)
  exact (hc.sqrt (chordSq_pos ha hv hu).ne').div (contDiffAt_const.mul hw.sin)
    (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hu)).ne'

theorem contDiffAt_f_comp (hb : ContDiffAt ℝ ∞ b p) (hw : ContDiffAt ℝ ∞ w p)
    (ha : 0 < a) (hv : 0 < b p) (hu : w p ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (fun q => f a (b q) (w q)) p := by
  simp only [f_eq_two_mul_radius]
  exact (contDiffAt_const.mul (contDiffAt_radius_comp hb hw ha hv hu)).mul hw

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def slideGate (s : ℝ) : Side → Pt
  | upper => C.pos (.gate j upper)
  | lower => C.slidePoint j s

@[simp] theorem slideGate_upper (s : ℝ) : C.slideGate j s upper = C.pos (.gate j upper) := rfl

@[simp] theorem slideGate_lower (s : ℝ) : C.slideGate j s lower = C.slidePoint j s := rfl

@[simp] theorem slideGate_zero (d : Side) : C.slideGate j 0 d = C.pos (.gate j d) := by
  cases d <;> simp

theorem contDiff_slideGate (d : Side) : ContDiff ℝ ∞ (fun s => C.slideGate j s d) := by
  cases d
  · exact contDiff_const
  · exact C.contDiff_slidePoint j

theorem slideGate_on_right (s : ℝ) (d : Side) :
    C.slideGate j s d ∈ (C.disk j.succ).circle := by
  cases d
  · exact (C.gate_on j upper).2
  · exact C.slidePoint_mem_circle j s

def slideDomain : Set ℝ :=
  (fun s => C.chordAngle j j.succ + s) ⁻¹' Ioo 0 π ∩
  (fun s => C.meanRailAngle j.castSucc + s) ⁻¹' Ioo 0 π

theorem isOpen_slideDomain : IsOpen (C.slideDomain j) :=
  (isOpen_Ioo.preimage (continuous_const.add continuous_id)).inter
    (isOpen_Ioo.preimage (continuous_const.add continuous_id))

variable (hz : C.rail j.castSucc upper = 0) {s : ℝ}
include hz

theorem zero_mem_slideDomain : 0 ∈ C.slideDomain j :=
  ⟨(C.eventually_slide_angles j).self_of_nhds.1,
    (C.eventually_wedge_angle j.castSucc hz).self_of_nhds⟩

theorem eventually_slideDomain : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ C.slideDomain j :=
  (C.isOpen_slideDomain j).eventually_mem (C.zero_mem_slideDomain j hz)

theorem slideGate_tip (s : ℝ) :
    C.pos (tag j.castSucc.castSucc upper) = C.slideGate j s upper := by
  rw [(C.zero_rail_tip j.castSucc upper hz).1, tag_gate, slideGate_upper]

theorem slide_tip_dists (s : ℝ) :
    let A := C.pos (tag j.castSucc.castSucc upper)
    dist (C.pos (tag j.castSucc.castSucc lower)) A = C.g j.castSucc.castSucc ∧
    dist (C.slidePoint j s) A = C.slideLength j s := by
  refine ⟨C.dist_opposite _ upper, ?_⟩
  rw [C.slideGate_tip j hz s, dist_comm]
  rfl

theorem slide_not_collinear (hs : s ∈ C.slideDomain j) :
    ¬ Collinear ℝ ({C.pos (tag j.castSucc.castSucc lower), C.pos (tag j.castSucc.castSucc upper),
      C.slidePoint j s} : Set Pt) := by
  have hW : C.IsWedge j.castSucc := ⟨upper, hz⟩
  obtain ⟨ha, hb⟩ := C.slide_tip_dists j hz s
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, C.slide_wedge_angle j hz hs.1 hs.2,
    or_iff_right (dist_pos.mp (hW.chords_pos.1.trans_eq ha.symm)),
    or_iff_right (dist_pos.mp ((C.slideLength_pos j hs.1).trans_eq hb.symm)),
    or_iff_right hs.2.1.ne']
  exact hs.2.2.ne

open Classical in
def slideDisk (s : ℝ) : Disk :=
  if hs : s ∈ C.slideDomain j then
    let hW : C.IsWedge j.castSucc := ⟨upper, hz⟩
    let a := C.g j.castSucc.castSucc
    let b := C.slideLength j s
    let w := C.meanRailAngle j.castSucc + s
    ⟨Wedge.center (C.pos (tag j.castSucc.castSucc upper)) (C.phiIn j.castSucc) a b w,
      Wedge.radius a b w, Wedge.radius_pos hW.chords_pos.1 (C.slideLength_pos j hs.1) hs.2⟩
  else C.disk j.castSucc

theorem slideDisk_center (hs : s ∈ C.slideDomain j) :
    (C.slideDisk j hz s).center = Wedge.center (C.pos (tag j.castSucc.castSucc upper))
      (C.phiIn j.castSucc) (C.g j.castSucc.castSucc) (C.slideLength j s)
      (C.meanRailAngle j.castSucc + s) := by
  rw [slideDisk, dite_eq_left hs]

theorem slideDisk_radius (hs : s ∈ C.slideDomain j) :
    (C.slideDisk j hz s).radius =
      Wedge.radius (C.g j.castSucc.castSucc) (C.slideLength j s) (C.meanRailAngle j.castSucc + s) := by
  rw [slideDisk, dite_eq_left hs]

theorem slideDisk_marks (hs : s ∈ C.slideDomain j) :
    let S := (C.slideDisk j hz s).circle
    C.pos (tag j.castSucc.castSucc lower) ∈ S ∧ C.pos (tag j.castSucc.castSucc upper) ∈ S ∧
      C.slidePoint j s ∈ S := by
  have hW : C.IsWedge j.castSucc := ⟨upper, hz⟩
  simp only [Disk.mem_circle, C.slideDisk_center j hz hs, C.slideDisk_radius j hz hs]
  exact Wedge.center_dists _ _ hW.chords_pos.1 (C.slideLength_pos j hs.1) hs.2
    (C.entrance_chord j.castSucc upper) (C.slide_exit_chord j hz hs.1)

theorem slideDisk_on (hs : s ∈ C.slideDomain j) (d : Side) :
    C.pos (tag j.castSucc.castSucc d) ∈ (C.slideDisk j hz s).circle ∧
      C.slideGate j s d ∈ (C.slideDisk j hz s).circle := by
  obtain ⟨hf, ha, hb⟩ := C.slideDisk_marks j hz hs
  cases d with
  | upper => rw [← C.slideGate_tip j hz s]; exact ⟨ha, ha⟩
  | lower => exact ⟨hf, hb⟩

theorem slideDisk_unique (hs : s ∈ C.slideDomain j) {O : Disk}
    (hf : C.pos (tag j.castSucc.castSucc lower) ∈ O.circle)
    (ha : C.pos (tag j.castSucc.castSucc upper) ∈ O.circle)
    (hb : C.slidePoint j s ∈ O.circle) : C.slideDisk j hz s = O := by
  obtain ⟨hf', ha', hb'⟩ := C.slideDisk_marks j hz hs
  have hn := C.slide_not_collinear j hz hs
  by_contra hne
  exact (Disk.eq_or_eq_of_mem_circles hne (ne₁₂_of_not_collinear hn)
    ⟨hf', hf⟩ ⟨ha', ha⟩ ⟨hb', hb⟩).elim (ne₁₃_of_not_collinear hn).symm
      (ne₂₃_of_not_collinear hn).symm

@[simp] theorem slideDisk_zero : C.slideDisk j hz 0 = C.disk j.castSucc := by
  apply C.slideDisk_unique j hz (C.zero_mem_slideDomain j hz)
    (C.entrance_on j.castSucc lower) (C.entrance_on j.castSucc upper)
  rw [slidePoint_zero]
  exact (C.gate_on j lower).1

theorem slideDisk_ne_right (hs : s ∈ C.slideDomain j) : C.slideDisk j hz s ≠ C.disk j.succ := by
  intro he
  obtain ⟨hf, ha, _⟩ := C.slideDisk_marks j hz hs
  rw [he] at hf ha
  have h := C.slideDisk_unique j hz (C.zero_mem_slideDomain j hz) hf ha
    (C.slidePoint_mem_circle j 0)
  rw [slideDisk_zero] at h
  exact (dist_pos.mp (C.center_dist_pos j)).symm (congrArg Disk.center h)

theorem slideDisk_inter_right (hs : s ∈ C.slideDomain j) :
    (C.slideDisk j hz s).circle ∩ (C.disk j.succ).circle =
      {C.pos (.gate j upper), C.slidePoint j s} :=
  Disk.circle_inter_circle_of_two (C.slideDisk_ne_right j hz hs)
    (dist_pos.mp (C.slideLength_pos j hs.1))
    ⟨(C.slideDisk_on j hz hs upper).2, C.slideGate_on_right j s upper⟩
    ⟨(C.slideDisk_on j hz hs lower).2, C.slideGate_on_right j s lower⟩

theorem contDiffAt_slideDisk (hs : s ∈ C.slideDomain j) :
    ContDiffAt ℝ ∞ (fun t => (C.slideDisk j hz t).center) s ∧
    ContDiffAt ℝ ∞ (fun t => (C.slideDisk j hz t).radius) s := by
  have hW : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hb := C.contDiffAt_slideLength j hs.1
  have hw : ContDiffAt ℝ ∞ (fun t => C.meanRailAngle j.castSucc + t) s :=
    contDiffAt_const.add contDiffAt_id
  have hc := Wedge.contDiffAt_center_comp (C.pos (tag j.castSucc.castSucc upper))
    (C.phiIn j.castSucc) (C.g j.castSucc.castSucc) hb hw hs.2
  have hr := Wedge.contDiffAt_radius_comp hb hw hW.chords_pos.1 (C.slideLength_pos j hs.1) hs.2
  have he := (C.isOpen_slideDomain j).eventually_mem hs
  exact ⟨hc.congr_of_eventuallyEq (he.mono fun _ ht => C.slideDisk_center j hz ht),
    hr.congr_of_eventuallyEq (he.mono fun _ ht => C.slideDisk_radius j hz ht)⟩

theorem slideRedraw :
    ContDiffAt ℝ ∞ (fun s => (C.slideDisk j hz s).center) 0 ∧
    ContDiffAt ℝ ∞ (fun s => (C.slideDisk j hz s).radius) 0 ∧
    C.slideDisk j hz 0 = C.disk j.castSucc ∧
    ∀ᶠ s in 𝓝 (0 : ℝ),
      let F := C.pos (tag j.castSucc.castSucc lower)
      let A := C.pos (tag j.castSucc.castSucc upper)
      let B := C.slidePoint j s
      let O := C.slideDisk j hz s
      dist F A = C.g j.castSucc.castSucc ∧ dist B A = C.slideLength j s ∧
      ∠ F A B = C.meanRailAngle j.castSucc + s ∧ ¬ Collinear ℝ ({F, A, B} : Set Pt) ∧
      (∀ D : Disk, ({F, A, B} : Set Pt) ⊆ D.circle ↔ D = O) ∧
      O.circle ∩ (C.disk j.succ).circle = {A, B} := by
  obtain ⟨hc, hr⟩ := C.contDiffAt_slideDisk j hz (C.zero_mem_slideDomain j hz)
  refine ⟨hc, hr, C.slideDisk_zero j hz, (C.eventually_slideDomain j hz).mono fun s hs => ?_⟩
  obtain ⟨hf, hb⟩ := C.slide_tip_dists j hz s
  refine ⟨hf, hb, C.slide_wedge_angle j hz hs.1 hs.2, C.slide_not_collinear j hz hs, ?_, ?_⟩
  · intro D
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨fun h => (C.slideDisk_unique j hz hs h.1 h.2.1 h.2.2).symm,
      fun h => h.symm ▸ C.slideDisk_marks j hz hs⟩
  · rw [C.slideGate_tip j hz s, slideGate_upper, C.slideDisk_inter_right j hz hs]

end DiskChain
end DelaunayStretch
