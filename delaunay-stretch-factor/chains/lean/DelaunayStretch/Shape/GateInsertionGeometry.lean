module

public import DelaunayStretch.Shape.GateInsertionLadder

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain.GateInsertion
open Ladder Side SignedCircleCosts
open scoped InnerProductSpace Topology

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (ℓ : ℝ)

def insertedDisk : Disk where
  center := C.gateMidpoint j + (ℓ / 2) • C.normal j.castSucc.succ
  radius := √(C.h j.castSucc.succ ^ 2 + (ℓ / 2) ^ 2)
  radius_pos := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (show 0 < C.h j.castSucc.succ from half_pos (C.g_pos j))) (sq_nonneg _))

theorem insertedDisk_center :
    (insertedDisk C j ℓ).center = C.gateMidpoint j + (ℓ / 2) • C.normal j.castSucc.succ := rfl

@[simp] theorem insertedDisk_center_zero :
    (insertedDisk C j 0).center = C.gateMidpoint j := by simp [insertedDisk_center]

theorem insertedDisk_on (s : Side) :
    C.pos (.gate j s) ∈ (insertedDisk C j ℓ).circle ∧
    C.pos (.gate j s) + ℓ • C.normal j.castSucc.succ ∈ (insertedDisk C j ℓ).circle :=
  C.parallel_chords_on j ℓ _ s rfl rfl

def frame (k : Fin (n + 3)) : Pt ≃ᵃⁱ[ℝ] Pt :=
  AffineIsometryEquiv.vaddConst ℝ
    (if j.castSucc.succ.castSucc < k then ℓ • C.normal j.castSucc.succ else 0)

theorem frame_apply (k : Fin (n + 3)) (p : Pt) :
    frame C j ℓ k p = p + if j.castSucc.succ.castSucc < k then ℓ • C.normal j.castSucc.succ
      else 0 := rfl

@[simp] theorem frame_zero (k : Fin (n + 3)) :
    frame C j 0 k = AffineIsometryEquiv.refl ℝ Pt := by
  ext p : 1
  simp [frame_apply]

theorem frame_exit (i : Fin (n + 1)) :
    frame C j ℓ (j.castSucc.succ.succAbove i).succ =
      frame C j ℓ (j.castSucc.succ.succAbove i).castSucc := by
  simp only [frame, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
    le_iff_lt_or_eq, Fin.ne_succAbove, or_false]

def pos (a : Tag (n + 1)) : Pt :=
  frame C j ℓ a.level (C.pos (collapseGate j a))

def disk : Fin (n + 2) → Disk :=
  j.castSucc.succ.insertNth (α := fun _ => Disk) (insertedDisk C j ℓ)
    fun i => (C.disk i).map (frame C j ℓ (j.castSucc.succ.succAbove i).castSucc)

@[simp] theorem disk_new : disk C j ℓ j.castSucc.succ = insertedDisk C j ℓ :=
  Fin.insertNth_apply_same (α := fun _ => Disk) _ _ _

@[simp] theorem disk_old (i : Fin (n + 1)) :
    disk C j ℓ (j.castSucc.succ.succAbove i) =
      (C.disk i).map (frame C j ℓ (j.castSucc.succ.succAbove i).castSucc) :=
  Fin.insertNth_apply_succAbove (α := fun _ => Disk) _ _ _ _

theorem pos_tag (k : Fin (n + 3)) (s : Side) :
    pos C j ℓ (tag k s) = frame C j ℓ k (C.pos (tag (collapseLevel j k) s)) := by
  rw [pos, level_tag, collapseGate_tag]

theorem pos_left (s : Side) :
    pos C j ℓ (tag j.castSucc.succ.castSucc s) = C.pos (.gate j s) := by
  rw [pos_tag, collapseLevel_left, tag_gate, frame_apply, ite_eq_right (lt_irrefl _), add_zero]

theorem pos_right (s : Side) :
    pos C j ℓ (tag j.castSucc.succ.succ s) =
      C.pos (.gate j s) + ℓ • C.normal j.castSucc.succ := by
  rw [pos_tag, collapseLevel_right, tag_gate, frame_apply, ite_eq_left Fin.castSucc_lt_succ]

theorem pos_entrance (i : Fin (n + 1)) (s : Side) :
    pos C j ℓ (tag (j.castSucc.succ.succAbove i).castSucc s) =
      frame C j ℓ (j.castSucc.succ.succAbove i).castSucc (C.pos (tag i.castSucc s)) := by
  rw [pos_tag, collapseLevel_entrance]

theorem pos_exit (i : Fin (n + 1)) (s : Side) :
    pos C j ℓ (tag (j.castSucc.succ.succAbove i).succ s) =
      frame C j ℓ (j.castSucc.succ.succAbove i).castSucc (C.pos (tag i.succ s)) := by
  rw [pos_tag, collapseLevel_exit, frame_exit]

theorem incident (i : Fin (n + 2)) (s : Side) :
    pos C j ℓ (tag i.castSucc s) ∈ (disk C j ℓ i).circle ∧
    pos C j ℓ (tag i.succ s) ∈ (disk C j ℓ i).circle := by
  induction i using j.castSucc.succ.succAboveCases
  · rw [disk_new, pos_left, pos_right]
    exact insertedDisk_on C j ℓ s
  · rw [disk_old, pos_entrance, pos_exit, Disk.mem_circle_map, Disk.mem_circle_map]
    exact ⟨C.entrance_on _ s, C.exit_on _ s⟩

@[simp] theorem pos_zero (a : Tag (n + 1)) : pos C j 0 a = C.pos (collapseGate j a) := by
  simp [pos]

@[simp] theorem disk_zero_old (i : Fin (n + 1)) :
    disk C j 0 (j.castSucc.succ.succAbove i) = C.disk i := by
  rw [disk_old, frame_zero]
  rfl

theorem continuous_frame (k : Fin (n + 3)) (p : Pt) :
    Continuous (fun t => frame C j t k p) := by
  simp only [frame_apply]
  by_cases hk : j.castSucc.succ.castSucc < k
  · simp only [ite_eq_left hk]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · simp only [ite_eq_right hk]
    exact continuous_const

theorem continuous_pos (a : Tag (n + 1)) : Continuous (fun t => pos C j t a) :=
  continuous_frame C j _ _

theorem continuous_center (i : Fin (n + 2)) :
    Continuous (fun t => (disk C j t i).center) := by
  induction i using j.castSucc.succ.succAboveCases
  · simp only [disk_new, insertedDisk_center]
    exact continuous_const.add ((continuous_id.div_const _).smul continuous_const)
  · simp only [disk_old, Disk.map]
    exact continuous_frame C j _ _

theorem pos_source : pos C j ℓ .source = C.pos .source := by
  simp [pos, Tag.level, frame_apply]

theorem pos_sink : pos C j ℓ .sink = C.pos .sink + ℓ • C.normal j.castSucc.succ := by
  simp [pos, Tag.level, frame_apply]

theorem displacement :
    pos C j ℓ .sink - pos C j ℓ .source =
      (!₂[C.L, 0] : Pt) + ℓ • C.normal j.castSucc.succ := by
  rw [pos_sink, pos_source, add_sub_right_comm]
  congr 1
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨C.L_eq.symm, ?_⟩)
  change y (C.pos .sink) - y (C.pos .source) = 0
  rw [C.sink_axis, C.source_axis, sub_zero]

theorem span :
    dist (pos C j ℓ .source) (pos C j ℓ .sink) = insertionLength C.L (C.normalAngle j) ℓ := by
  rw [dist_eq_norm', displacement, C.normal_eq_angle]
  rfl

def axis : Pt ≃ᵃⁱ[ℝ] Pt := C.motionAxis (pos C j ℓ .source) (pos C j ℓ .sink)

def alignedPos (a : Tag (n + 1)) : Pt := axis C j ℓ (pos C j ℓ a)

def alignedDisk (i : Fin (n + 2)) : Disk := (disk C j ℓ i).map (axis C j ℓ)

def alignedContact : Fin (n + 3) → Pt := formalContact (alignedPos C j ℓ)

theorem det_axis : LinearEquiv.det (axis C j ℓ).linear = 1 := C.det_motionAxis _ _

@[simp] theorem axis_zero : axis C j 0 = AffineIsometryEquiv.refl ℝ Pt := by
  simp [axis]

@[simp] theorem alignedPos_zero (a : Tag (n + 1)) :
    alignedPos C j 0 a = C.pos (collapseGate j a) := by simp [alignedPos]

@[simp] theorem alignedDisk_zero (i : Fin (n + 2)) :
    alignedDisk C j 0 i = disk C j 0 i := by
  rw [alignedDisk, axis_zero]
  rfl

@[simp] theorem alignedContact_zero (k : Fin (n + 3)) :
    alignedContact C j 0 k = C.contact (collapseLevel j k) := by
  rw [alignedContact, ← C.formalContact_eq_contact, formalContact, formalContact,
    alignedPos_zero, alignedPos_zero, collapseGate_tag, collapseGate_tag]

@[simp] theorem aligned_source : alignedPos C j ℓ .source = C.pos .source :=
  C.motionAxis_source _ _

theorem aligned_sink :
    alignedPos C j ℓ .sink = !₂[insertionLength C.L (C.normalAngle j) ℓ, 0] + C.pos .source := by
  rw [← span]
  exact C.motionAxis_sink _ _

@[simp] theorem aligned_sink_axis : y (alignedPos C j ℓ .sink) = 0 := by
  rw [aligned_sink]
  change 0 + y (C.pos .source) = 0
  rw [C.source_axis, add_zero]

theorem aligned_span :
    dist (alignedPos C j ℓ .source) (alignedPos C j ℓ .sink) =
      insertionLength C.L (C.normalAngle j) ℓ :=
  ((axis C j ℓ).dist_map _ _).trans (span C j ℓ)

theorem aligned_incident (i : Fin (n + 2)) (s : Side) :
    alignedPos C j ℓ (tag i.castSucc s) ∈ (alignedDisk C j ℓ i).circle ∧
    alignedPos C j ℓ (tag i.succ s) ∈ (alignedDisk C j ℓ i).circle := by
  simpa only [alignedPos, alignedDisk, Disk.mem_circle_map] using incident C j ℓ i s

theorem gate_on (k : Fin (n + 1)) (s : Side) :
    alignedPos C j ℓ (.gate k s) ∈
      (alignedDisk C j ℓ k.castSucc).circle ∩ (alignedDisk C j ℓ k.succ).circle := by
  constructor
  · simpa only [tag_gate] using (aligned_incident C j ℓ k.castSucc s).2
  · simpa only [Fin.castSucc_succ, tag_gate] using (aligned_incident C j ℓ k.succ s).1

theorem continuousAt_axis {p : ℝ → Pt} (hp : ContinuousAt p 0) :
    ContinuousAt (fun t => axis C j t (p t)) 0 :=
  C.continuousAt_motionAxis (continuous_pos C j .source).continuousAt
    (continuous_pos C j .sink).continuousAt (by simpa using dist_pos.mp C.L_pos) hp

theorem continuousAt_alignedPos (a : Tag (n + 1)) :
    ContinuousAt (fun t => alignedPos C j t a) 0 :=
  continuousAt_axis C j (continuous_pos C j a).continuousAt

theorem continuousAt_alignedCenter (i : Fin (n + 2)) :
    ContinuousAt (fun t => (alignedDisk C j t i).center) 0 :=
  continuousAt_axis C j (continuous_center C j i).continuousAt

theorem continuousAt_alignedContact (k : Fin (n + 3)) :
    ContinuousAt (fun t => alignedContact C j t k) 0 := by
  cases k using Fin.cases with
  | zero =>
    simp only [alignedContact, formalContact, tag_zero, axialContact_self]
    exact continuousAt_alignedPos C j .source
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, alignedContact, formalContact, tag_last, axialContact_self]
      exact continuousAt_alignedPos C j .sink
    | cast k =>
      simp only [alignedContact, formalContact, tag_gate]
      apply continuousAt_axialContact (continuousAt_alignedPos C j _) (continuousAt_alignedPos C j _)
      obtain ⟨hu, hl⟩ := C.straddle (j.predAbove k)
      simpa using (hl.trans hu).ne'

theorem formalChord_pos (k : Fin (n + 3)) :
    formalChord (pos C j ℓ) k = formalChord C.pos (collapseLevel j k) := by
  rw [formalChord, pos_tag, pos_tag, frame_apply, frame_apply, add_sub_add_right_eq_sub]
  rfl

theorem aligned_chord (k : Fin (n + 3)) :
    formalChord (alignedPos C j ℓ) k =
      (axis C j ℓ).linearIsometryEquiv (formalChord C.pos (collapseLevel j k)) := by
  rw [← formalChord_pos C j ℓ k]
  exact ((axis C j ℓ).map_vsub (pos C j ℓ (tag k upper)) (pos C j ℓ (tag k lower))).symm

theorem tip_displacement (s : Side) :
    pos C j ℓ (tag j.castSucc.succ.succ s) - pos C j ℓ (tag j.castSucc.succ.castSucc s) =
      ℓ • C.normal j.castSucc.succ := by
  rw [pos_right, pos_left, add_sub_cancel_left]

def alignedNormal : Pt :=
  (axis C j ℓ).linearIsometryEquiv (C.normal j.castSucc.succ)

@[simp] theorem alignedNormal_zero : alignedNormal C j 0 = C.normal j.castSucc.succ := by
  rw [alignedNormal, axis_zero]
  rfl

@[simp] theorem norm_alignedNormal : ‖alignedNormal C j ℓ‖ = 1 := by
  rw [alignedNormal, LinearIsometryEquiv.norm_map, C.norm_normal]

theorem continuousAt_alignedNormal : ContinuousAt (alignedNormal C j) 0 := by
  have he (t : ℝ) : alignedNormal C j t =
      axis C j t (C.normal j.castSucc.succ) - axis C j t 0 := by
    simpa only [alignedNormal, vsub_eq_sub, sub_zero] using
      (axis C j t).map_vsub (C.normal j.castSucc.succ) 0
  rw [funext he]
  exact (continuousAt_axis C j continuousAt_const).sub (continuousAt_axis C j continuousAt_const)

theorem aligned_tip_displacement (s : Side) :
    alignedPos C j ℓ (tag j.castSucc.succ.succ s) -
      alignedPos C j ℓ (tag j.castSucc.succ.castSucc s) =
      ℓ • alignedNormal C j ℓ := by
  rw [alignedNormal, ← map_smul, ← tip_displacement C j ℓ s]
  exact ((axis C j ℓ).map_vsub _ _).symm

theorem dist_tips (s : Side) :
    dist (alignedPos C j ℓ (tag j.castSucc.succ.castSucc s))
      (alignedPos C j ℓ (tag j.castSucc.succ.succ s)) = |ℓ| := by
  rw [dist_eq_norm', aligned_tip_displacement, norm_smul, norm_alignedNormal, mul_one,
    Real.norm_eq_abs]

theorem contact_projection :
    ⟪alignedNormal C j ℓ, alignedContact C j ℓ j.castSucc.succ.succ -
      alignedContact C j ℓ j.castSucc.succ.castSucc⟫_ℝ = ℓ := by
  have h (k : Fin (n + 3)) (hk : collapseLevel j k = j.castSucc.succ) :
      ⟪alignedNormal C j ℓ, alignedContact C j ℓ k⟫_ℝ =
        ⟪alignedNormal C j ℓ, alignedPos C j ℓ (tag k upper)⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_right, alignedContact, formalContact, axialContact,
      AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_right]
    apply mul_eq_zero_of_right
    rw [← neg_sub, inner_neg_right, neg_eq_zero]
    change ⟪alignedNormal C j ℓ, formalChord (alignedPos C j ℓ) k⟫_ℝ = 0
    rw [aligned_chord, hk, alignedNormal, LinearIsometryEquiv.inner_map_map,
      C.formalChord_eq_smul, real_inner_smul_right, inner_quarterTurn_self,
      mul_zero]
  rw [inner_sub_right, h _ (collapseLevel_right j), h _ (collapseLevel_left j),
    ← inner_sub_right, aligned_tip_displacement, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_alignedNormal, one_pow, mul_one]

theorem contact_advance (hy : ∀ k, y (alignedContact C j ℓ k) = 0)
    (hx : x (alignedNormal C j ℓ) ≠ 0) :
    x (alignedContact C j ℓ j.castSucc.succ.succ) -
      x (alignedContact C j ℓ j.castSucc.succ.castSucc) = ℓ / x (alignedNormal C j ℓ) := by
  have h := contact_projection C j ℓ
  rw [eq_div_iff hx, mul_comm]
  rw [inner_coordinates] at h
  simp only [x, y, PiLp.sub_apply] at hy h ⊢
  rwa [hy, hy, sub_zero, mul_zero, add_zero] at h

theorem aligned_old_rigid (i : Fin (n + 1)) :
    ∃ e : Pt ≃ᵃⁱ[ℝ] Pt, LinearEquiv.det e.linear = 1 ∧
      alignedDisk C j ℓ (j.castSucc.succ.succAbove i) = (C.disk i).map e ∧
      ∀ s, alignedPos C j ℓ (tag (j.castSucc.succ.succAbove i).castSucc s) =
          e (C.pos (tag i.castSucc s)) ∧
        alignedPos C j ℓ (tag (j.castSucc.succ.succAbove i).succ s) =
          e (C.pos (tag i.succ s)) := by
  let f := frame C j ℓ (j.castSucc.succ.succAbove i).castSucc
  refine ⟨f.trans (axis C j ℓ), ?_, ?_, fun s => ?_⟩
  · change LinearEquiv.det (f.linear.trans (axis C j ℓ).linear) = 1
    rw [LinearEquiv.det_trans, det_axis, one_mul]
    exact LinearEquiv.det_refl
  · rw [alignedDisk, disk_old]
    rfl
  · rw [alignedPos, alignedPos, pos_entrance, pos_exit]
    exact ⟨rfl, rfl⟩

theorem aligned_old_tie_iff (i : Fin (n + 1)) (s : Side) :
    alignedPos C j ℓ (tag (j.castSucc.succ.succAbove i).castSucc s) =
      alignedPos C j ℓ (tag (j.castSucc.succ.succAbove i).succ s) ↔ C.rail i s = 0 := by
  obtain ⟨e, _, _, h⟩ := aligned_old_rigid C j ℓ i
  rw [(h s).1, (h s).2, e.injective.eq_iff, C.rail_eq_zero_iff]

theorem realization {D : DiskChain (n + 1)} (hℓ : 0 ≤ ℓ)
    (hd : D.disk = alignedDisk C j ℓ) (hp : D.pos = alignedPos C j ℓ) :
    D.L = insertionLength C.L (C.normalAngle j) ℓ ∧
    C.InsertedChords D j (axis C j ℓ).linearIsometryEquiv ∧
    C.GateInsertionLadder D j (parallelRail (C.h j.castSucc.succ) ℓ) := by
  have hc : C.InsertedChords D j (axis C j ℓ).linearIsometryEquiv := by
    intro k
    rw [hp]
    exact aligned_chord C j ℓ k
  refine ⟨by rw [L, hp, aligned_span], hc, hc.ladder ?_ ?_⟩
  · intro i s
    obtain ⟨e, he, ho, ht⟩ := aligned_old_rigid C j ℓ i
    apply C.rail_eq_of_rigid D i _ s he
    · rw [hd, ho]
    · rw [hp, (ht s).1]
    · rw [hp, (ht s).2]
  · rw [hp, dist_tips, abs_of_nonneg hℓ]

end DelaunayStretch.DiskChain.GateInsertion
