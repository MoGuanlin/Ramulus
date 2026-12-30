module

public import DelaunayStretch.Criticality.SlideDisk

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Set Side
open scoped Real Topology

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (hz : C.rail j.castSucc upper = 0)

def slideMotion : C.Motion ℝ where
  pos s := Function.update C.pos (.gate j lower) (C.slideGate j s lower)
  disk s := Function.update C.disk j.castSucc (C.slideDisk j hz s)
  pos_zero _ := by simp only [slideGate_zero, Function.update_eq_self]
  disk_zero _ := by simp only [slideDisk_zero, Function.update_eq_self]
  continuousAt_pos a := by
    by_cases ha : a = .gate j lower
    · subst a
      simp only [Function.update_self]
      exact (C.contDiff_slideGate j lower).continuous.continuousAt
    · simp only [Function.update_of_ne ha]
      exact continuousAt_const
  continuousAt_center i := by
    by_cases hi : i = j.castSucc
    · subst i
      simp only [Function.update_self]
      exact (C.slideRedraw j hz).1.continuousAt
    · simp only [Function.update_of_ne hi]
      exact continuousAt_const

theorem slideMotion_pos_of_ne (s : ℝ) {a : Tag n} (ha : a ≠ .gate j lower) :
    (C.slideMotion j hz).pos s a = C.pos a :=
  Function.update_of_ne ha _ _

@[simp] theorem slideMotion_gate (s : ℝ) (d : Side) :
    (C.slideMotion j hz).pos s (.gate j d) = C.slideGate j s d := by
  cases d
  · exact C.slideMotion_pos_of_ne j hz s (by simp)
  · exact Function.update_self _ _ _

@[simp] theorem slideMotion_disk_left (s : ℝ) :
    (C.slideMotion j hz).disk s j.castSucc = C.slideDisk j hz s :=
  Function.update_self _ _ _

theorem slideMotion_disk_of_ne (s : ℝ) {i : Fin (n + 1)} (hi : i ≠ j.castSucc) :
    (C.slideMotion j hz).disk s i = C.disk i :=
  Function.update_of_ne hi _ _

@[simp] theorem slideMotion_disk_right (s : ℝ) :
    (C.slideMotion j hz).disk s j.succ = C.disk j.succ :=
  C.slideMotion_disk_of_ne j hz s j.castSucc_lt_succ.ne'

@[simp] theorem slideMotion_source (s : ℝ) :
    (C.slideMotion j hz).pos s .source = C.pos .source :=
  C.slideMotion_pos_of_ne j hz s (by simp)

@[simp] theorem slideMotion_sink (s : ℝ) :
    (C.slideMotion j hz).pos s .sink = C.pos .sink :=
  C.slideMotion_pos_of_ne j hz s (by simp)

@[simp] theorem slideMotion_span (s : ℝ) : (C.slideMotion j hz).span s = C.L := by
  rw [Motion.span, slideMotion_source, slideMotion_sink, L]

@[simp] theorem slideMotion_axis (s : ℝ) :
    (C.slideMotion j hz).axis s = AffineIsometryEquiv.refl ℝ Pt := by
  rw [Motion.axis, slideMotion_source, slideMotion_sink, C.motionAxis_self]

theorem slideMotion_alignedPos (s : ℝ) :
    (C.slideMotion j hz).alignedPos s = (C.slideMotion j hz).pos s := by
  funext a
  rw [Motion.alignedPos, slideMotion_axis]
  rfl

theorem slideMotion_alignedDisk (s : ℝ) :
    (C.slideMotion j hz).alignedDisk s = (C.slideMotion j hz).disk s := by
  funext i
  rw [Motion.alignedDisk, slideMotion_axis]
  rfl

theorem slideMotion_fixed_gate (s : ℝ) {k : Fin (n + 2)} (hk : k ≠ j.castSucc.succ) :
    (C.slideMotion j hz).MovesGate s k (AffineIsometryEquiv.refl ℝ Pt) := by
  intro d
  apply C.slideMotion_pos_of_ne j hz s
  exact fun he => hk ((gate_eq_tag_iff j lower k d).mp he.symm).1

theorem slideMotion_entrance (s : ℝ) (d : Side) :
    (C.slideMotion j hz).pos s (tag j.castSucc.castSucc d) =
      C.pos (tag j.castSucc.castSucc d) :=
  C.slideMotion_fixed_gate j hz s j.castSucc.castSucc_lt_succ.ne d

theorem slideMotion_exit (s : ℝ) (d : Side) :
    (C.slideMotion j hz).pos s (tag j.succ.succ d) = C.pos (tag j.succ.succ d) :=
  C.slideMotion_fixed_gate j hz s (Fin.succ_lt_succ_iff.mpr j.castSucc_lt_succ).ne' d

theorem slideMotion_rigid (s : ℝ) (i : Fin (n + 1)) (hi : i ≠ j.castSucc) (hj : i ≠ j.succ) :
    (C.slideMotion j hz).RigidAt s i (AffineIsometryEquiv.refl ℝ Pt) := by
  refine ⟨LinearEquiv.det_refl, C.slideMotion_disk_of_ne j hz s hi,
    C.slideMotion_fixed_gate j hz s ?_, C.slideMotion_fixed_gate j hz s ?_⟩
  · rwa [← Fin.castSucc_succ, Ne, Fin.castSucc_inj]
  · rwa [Ne, Fin.succ_inj]

theorem slideMotion_tie (s : ℝ) :
    (C.slideMotion j hz).pos s (tag j.castSucc.castSucc upper) =
      (C.slideMotion j hz).pos s (tag j.castSucc.succ upper) := by
  rw [slideMotion_entrance, tag_gate, slideMotion_gate, C.slideGate_tip j hz s]

variable {s : ℝ}

theorem slideMotion_incident (hs : s ∈ C.slideDomain j) :
    (C.slideMotion j hz).Incident s := by
  intro i d
  by_cases hi : i = j.castSucc
  · subst i
    rw [slideMotion_disk_left, slideMotion_entrance, tag_gate, slideMotion_gate]
    exact C.slideDisk_on j hz hs d
  by_cases hj : i = j.succ
  · subst i
    rw [slideMotion_disk_right, Fin.castSucc_succ, tag_gate, slideMotion_gate, slideMotion_exit]
    exact ⟨C.slideGate_on_right j s d, C.exit_on j.succ d⟩
  exact (C.slideMotion_rigid j hz s i hi hj).incident d

theorem slideMotion_weight_rail (s : ℝ) (i : Fin (n + 1)) (d : Side) :
    let M := C.slideMotion j hz
    let O := M.disk s i
    M.weight s (.rail i d) = O.radius * (O.arcPos d (M.pos s (tag i.succ d)) -
      O.arcPos d (M.pos s (tag i.castSucc d))) := by
  simp only [Motion.weight, Motion.exitArcPos, Motion.entranceArcPos,
    slideMotion_alignedDisk, slideMotion_alignedPos]

theorem slideMotion_agreeOffGate (s : ℝ) :
    AgreeOffGate C.weight ((C.slideMotion j hz).weight s) j where
  rail i hi hj d := by
    have h := C.slideMotion_rigid j hz s i hi hj
    rw [C.slideMotion_weight_rail, C.slideMotion_disk_of_ne j hz s hi, h.exit d, h.entrance d]
    rfl
  rung k hk := (C.slideMotion_fixed_gate j hz s (k := k.castSucc.succ) (by simp [hk])).weight_rung

theorem slideMotion_weight_upper (s : ℝ) (i : Fin (n + 1)) :
    (C.slideMotion j hz).weight s (.rail i upper) = C.rail i upper := by
  rw [C.slideMotion_weight_rail]
  by_cases hi : i = j.castSucc
  · subst i
    rw [C.slideMotion_tie j hz s, sub_self, mul_zero, hz]
  have hu (k : Fin (n + 2)) :
      (C.slideMotion j hz).pos s (tag k upper) = C.pos (tag k upper) := by
    apply C.slideMotion_pos_of_ne
    exact fun he => absurd ((gate_eq_tag_iff j lower k upper).mp he.symm).2 (by simp)
  rw [C.slideMotion_disk_of_ne j hz s hi, hu, hu, rail]

theorem slideMotion_weight_right_lower (hξ : C.chordAngle j j.succ + s ∈ Ioo 0 π)
    (hφ : |C.normalAngle j + s| < π / 2) :
    (C.slideMotion j hz).weight s (.rail j.succ lower) =
      C.rail j.succ lower - 2 * (C.disk j.succ).radius * s := by
  rw [C.slideMotion_weight_rail, slideMotion_disk_right, slideMotion_exit,
    Fin.castSucc_succ, tag_gate, slideMotion_gate, slideGate_lower]
  exact C.slide_right_lower j hξ hφ

theorem eventually_slideMotion_right_lower :
    ∀ᶠ s in 𝓝 0, (C.slideMotion j hz).weight s (.rail j.succ lower) =
      C.rail j.succ lower - 2 * (C.disk j.succ).radius * s :=
  (C.eventually_slide_angles j).mono fun _ h => C.slideMotion_weight_right_lower j hz h.1 h.2

theorem Motion.weight_rail_nonneg_iff {T : Type*} [TopologicalSpace T] [Zero T]
    {C : DiskChain n} (M : C.Motion T) (t : T) (i : Fin (n + 1)) (d : Side) :
    0 ≤ M.weight t (.rail i d) ↔ M.entranceArcPos t i d ≤ M.exitArcPos t i d := by
  rw [Motion.weight, mul_nonneg_iff_of_pos_left (M.disk t i).radius_pos, sub_nonneg]

theorem eventually_admissible_slideMotion_iff :
    ∀ᶠ s in 𝓝 0, (C.slideMotion j hz).Admissible s ↔
      2 * (C.disk j.succ).radius * s ≤ C.rail j.succ lower := by
  let M := C.slideMotion j hz
  filter_upwards [M.eventually_crossings, C.eventually_slideDomain j hz,
    M.eventually_strict_order, C.eventually_slideMotion_right_lower j hz] with s hc hs ho hw
  rw [← sub_nonneg, ← hw]
  refine ⟨fun ha => M.weight_nonneg ha _, fun hr => ⟨hc (C.slideMotion_incident j hz hs), ?_⟩⟩
  intro i d
  cases d with
  | upper =>
    apply (M.weight_rail_nonneg_iff s i upper).mp
    exact (C.rail_nonneg i upper).trans_eq (C.slideMotion_weight_upper j hz s i).symm
  | lower =>
    by_cases hi : i = j.castSucc
    · subst i
      exact (ho _ lower (C.rail_opposite_pos _ hz)).le
    apply (M.weight_rail_nonneg_iff s i lower).mp
    by_cases hj : i = j.succ
    · subst i
      exact hr
    exact (C.rail_nonneg i lower).trans_eq
      ((C.slideMotion_agreeOffGate j hz s).rail i hi hj lower).symm

theorem eventually_admissible_slideMotion_of_pos (hp : 0 < C.rail j.succ lower) :
    ∀ᶠ s in 𝓝 0, (C.slideMotion j hz).Admissible s := by
  have h : ContinuousAt (fun s : ℝ => 2 * (C.disk j.succ).radius * s) 0 :=
    continuousAt_const.mul continuousAt_id
  filter_upwards [C.eventually_admissible_slideMotion_iff j hz,
    h.eventually_lt continuousAt_const (by simpa using hp)] with s ha hs
  exact ha.mpr hs.le

theorem eventually_admissible_slideMotion_left :
    ∀ᶠ s in 𝓝[≤] 0, (C.slideMotion j hz).Admissible s := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [C.eventually_admissible_slideMotion_iff j hz] with s ha (hs : s ≤ 0)
  exact ha.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (mul_pos zero_lt_two (C.disk j.succ).radius_pos).le hs).trans (C.rail_nonneg j.succ lower))

end DelaunayStretch.DiskChain
