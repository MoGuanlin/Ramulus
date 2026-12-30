module

public import DelaunayStretch.Shape.OutwardAdmissibility

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Real Side
open scoped Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))}
  {i j : Fin (n + 1)} {k : Fin (n + 2)}

structure OutwardRedraw (C : DiskChain n) (i : Fin (n + 1)) where
  base : ℝ
  similarity : ℝ → DirectSimilarity
  incident : ℝ → Disk
  point_base : ∀ p, (similarity base).point p = p
  disk_base : ∀ O, (similarity base).disk O = O
  incident_base : incident base = C.disk i
  continuousAt_point : ∀ p, ContinuousAt (fun t => (similarity t).point p) base
  continuousAt_incident : ContinuousAt (fun t => (incident t).center) base

namespace OutwardRedraw

variable (R : C.OutwardRedraw i)

theorem tendsto_parameter : Tendsto (fun δ => R.base + δ) (𝓝 0) (𝓝 R.base) := by
  have h : Tendsto (fun δ => R.base + δ) (𝓝 0) (𝓝 (R.base + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rwa [add_zero] at h

def motion : C.Motion ℝ where
  pos δ a := if a.level ≤ i.castSucc then C.pos a
    else (R.similarity (R.base + δ)).point (C.pos a)
  disk δ j := if j = i then R.incident (R.base + δ) else
    if j < i then C.disk j else (R.similarity (R.base + δ)).disk (C.disk j)
  pos_zero a := by simp [R.point_base]
  disk_zero j := by
    by_cases hj : j = i
    · subst j
      simp [R.incident_base]
    · simp [hj, R.disk_base]
  continuousAt_pos a := by
    by_cases ha : a.level ≤ i.castSucc
    · simp only [ite_eq_left ha]
      exact continuousAt_const
    · simp only [ite_eq_right ha]
      exact (R.continuousAt_point (C.pos a)).comp_of_eq
        (continuousAt_const.add continuousAt_id) (add_zero _)
  continuousAt_center j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp only [ite_eq_right hj.ne, ite_eq_left hj]
      exact continuousAt_const
    · simp only [ite_true]
      exact R.continuousAt_incident.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero _)
    · simp only [ite_eq_right hj.ne', ite_eq_right hj.not_gt, DirectSimilarity.disk_center]
      exact (R.continuousAt_point (C.disk j).center).comp_of_eq
        (continuousAt_const.add continuousAt_id) (add_zero _)

variable (δ : ℝ)

theorem pos_before {a : Tag n} (ha : a.level ≤ i.castSucc) :
    R.motion.pos δ a = C.pos a := ite_eq_left ha

theorem pos_after {a : Tag n} (ha : i.castSucc < a.level) :
    R.motion.pos δ a = (R.similarity (R.base + δ)).point (C.pos a) :=
  ite_eq_right ha.not_ge

theorem fixed_gate (hk : k ≤ i.castSucc) :
    R.motion.MovesGate δ k (AffineIsometryEquiv.refl ℝ Pt) :=
  fun _ => R.pos_before δ (by rwa [level_tag])

theorem disk_self : R.motion.disk δ i = R.incident (R.base + δ) := ite_eq_left rfl

theorem carriesExterior :
    R.motion.CarriesExterior δ i.succ (R.similarity (R.base + δ)) := by
  refine ⟨fun k hk s => R.pos_after δ ?_, fun j hj => ?_⟩
  · rw [level_tag]
    exact i.castSucc_lt_succ.trans_le hk
  · have h := Fin.succ_lt_succ_iff.mp hj
    simp only [motion, ite_eq_right h.ne', ite_eq_right h.not_gt]

end OutwardRedraw

def stumpRedraw (C : DiskChain n) (hi : i ≠ 0) : C.OutwardRedraw i where
  base := C.thetaIn i
  similarity := C.stumpSimilarity i
  incident a := (C.stumpSimilarity i a).disk (C.disk i)
  point_base := C.stumpSimilarity_point_base hi
  disk_base := C.stumpSimilarity_disk_base hi
  incident_base := C.stumpSimilarity_disk_base hi _
  continuousAt_point p := (C.contDiffAt_stumpSimilarity_point hi p).continuousAt
  continuousAt_incident := (C.contDiffAt_stumpSimilarity_point hi (C.disk i).center).continuousAt

theorem stumpRedraw_exterior (C : DiskChain n) (hi : i ≠ 0) (δ : ℝ) :
    (C.stumpRedraw hi).motion.CarriesExterior δ i.succ (C.stumpSimilarity i (C.thetaIn i + δ)) :=
  (C.stumpRedraw hi).carriesExterior δ

theorem IsStump.outwardStump_realizedBy (hp : C.IsStump i) (hi : i ≠ 0)
    (hb : C.Admissible m marks) (ho : i ∉ marks) (hc : C.HasPureLabels) :
    (C.outwardStump hi).RealizedBy (C.stumpRedraw hi).motion marks := by
  let R := C.stumpRedraw hi
  unfold OutwardVariation.RealizedBy
  filter_upwards [R.tendsto_parameter.eventually (hp.eventually_stumpDomain hi)] with δ ha
  have hf := R.fixed_gate δ le_rfl
  have hd := R.disk_self δ
  have hs := C.stumpRedraw_exterior hi δ
  exact ⟨hs.stump_outwardConditions hb hi ho hp hf hd ha.1,
    fun _ _ h => (h.outwardStumpRedraw hf hd hs).realizes hi ha hc⟩

namespace WedgeOpening

variable (W : C.WedgeOpening i)

def outwardRedraw : C.OutwardRedraw i where
  base := C.wedgeLogRatio i
  similarity := W.similarity
  incident := W.redraw
  point_base := W.similarity_point_base
  disk_base := W.similarity_disk_base
  incident_base := W.redraw_base
  continuousAt_point p := (W.contDiffAt_similarity_point p).continuousAt
  continuousAt_incident := W.contDiffAt_redraw.1.continuousAt

theorem outwardRedraw_exterior (δ : ℝ) :
    W.outwardRedraw.motion.CarriesExterior δ i.succ (W.similarity (C.wedgeLogRatio i + δ)) :=
  W.outwardRedraw.carriesExterior δ

theorem outwardWedge_realizedBy (hb : C.Admissible m marks) :
    W.outwardWedge.RealizedBy W.outwardRedraw.motion marks := by
  let R := W.outwardRedraw
  unfold OutwardVariation.RealizedBy
  filter_upwards [R.tendsto_parameter.eventually W.eventually_angle,
    R.tendsto_parameter.eventually W.eventually_realizes_outwardWedge] with δ ha hr
  have hf := R.fixed_gate δ le_rfl
  have hd := R.disk_self δ
  have hs := W.outwardRedraw_exterior δ
  exact ⟨hs.wedge_outwardConditions hb hf hd ha,
    fun _ _ h => hr _ _ (h.outwardWedgeRedraw hf hd hs)⟩

end WedgeOpening

theorem WedgeOpening.unreflect_realizedBy (W : (C.symmetry .reflect).WedgeOpening i)
    (hb : C.Admissible m marks) :
    W.outwardWedge.unreflect.RealizedBy
      (C.motionFromView .reflect W.outwardRedraw.motion) marks := by
  have hb' : (C.symmetry .reflect).Admissible m marks := by
    simpa only [Symmetry.reflect_mapMarks] using hb.symmetry .reflect
  apply (W.outwardWedge_realizedBy hb').unreflect
  simpa only [symmetry_symmetry] using W.labels.symmetry .reflect

end DelaunayStretch.DiskChain
