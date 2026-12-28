module

public import DelaunayStretch.Criticality.OppositeWedges
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Set Side
open scoped Real Topology

theorem Side.chordDir_add_pi (φ : ℝ) :
    upper.chordDir (φ + π) = lower.chordDir φ := by
  simp [chordDir, Real.sin_add_pi, Real.cos_add_pi]

namespace Wedge

def redraw (T : Pt) (φ a b w : ℝ) : Disk where
  center := center T (φ - w) a b w
  radius := if 0 < radius a b w then radius a b w else 1
  radius_pos := by split <;> first | assumption | exact zero_lt_one

theorem redraw_marks {F T B : Pt} {φ a b w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hf : F - T = a • upper.chordDir (φ - w)) (hm : B - T = b • upper.chordDir φ) :
    let S := (redraw T φ a b w).circle
    F ∈ S ∧ T ∈ S ∧ B ∈ S ∧ ∠ F T B = w := by
  have hd := center_dists T (φ - w) ha hb hw hf
    (show B - T = b • upper.chordDir (φ - w + w) by rwa [sub_add_cancel])
  simp only [Disk.mem_circle, redraw, ite_eq_left (radius_pos ha hb hw)]
  refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hf, hm,
    InnerProductGeometry.angle_smul_left_of_pos _ _ ha,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hb,
    upper.angle_chordDir (by rw [sub_sub_cancel, abs_of_pos hw.1]; exact hw.2.le),
    sub_sub_cancel, abs_of_pos hw.1]

theorem continuousAt_redraw_center {E : Type*} [TopologicalSpace E] {p : E}
    {T : E → Pt} {b w : E → ℝ} (φ a : ℝ) (ht : ContinuousAt T p)
    (hb : ContinuousAt b p) (hw : ContinuousAt w p) (hu : w p ∈ Ioo 0 π) :
    ContinuousAt (fun q => (redraw (T q) φ a (b q) (w q)).center) p := by
  have hd : ContinuousAt (fun q => upper.chordDir (φ - w q)) p := by
    apply continuousAt_pt_iff.mpr
    have hφ := (continuousAt_const (y := φ)).sub hw
    exact ⟨Real.continuous_sin.continuousAt.comp hφ,
      (Real.continuous_cos.continuousAt.comp hφ).neg⟩
  have hk : ContinuousAt (fun q => (b q - a * Real.cos (w q)) / (2 * Real.sin (w q))) p :=
    (hb.sub (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp hw))).div
      (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hw))
      (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hu)).ne'
  simp only [redraw, center]
  exact ht.add (((continuousAt_const (y := a / 2)).smul hd).add
    (hk.smul (continuous_quarterTurn.continuousAt.comp hd)))

theorem f_comm (a b w : ℝ) : f a b w = f b a w := by
  rw [f, f, chordSq, chordSq, add_comm (a ^ 2), mul_right_comm 2 a b]

end Wedge

theorem rotateVector_smul (θ r : ℝ) (v : Pt) :
    rotateVector θ (r • v) = r • rotateVector θ v := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [rotateVector, quarterTurn, x, y] <;> ring

namespace DiskChain

abbrev OppositeParams := EuclideanSpace ℝ (Fin 3)

private theorem continuousAt_coord (k : Fin 3) :
    ContinuousAt (fun t : OppositeParams => t k) 0 := (PiLp.continuous_apply 2 _ k).continuousAt

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (q : OppositeParams)

def oppositeFrame : Side → Pt ≃ᵃⁱ[ℝ] Pt
  | upper => rotateAbout (C.pos (.gate j upper)) (-(q 0))
  | lower => (rotateAbout (C.pos (.gate j lower)) (-(q 1))).trans
      (AffineIsometryEquiv.vaddConst ℝ (q 2 • (C.pos (.gate j lower) - C.pos (.gate j upper))))

@[simp] theorem oppositeFrame_zero (d : Side) (P : Pt) : C.oppositeFrame j 0 d P = P := by
  cases d <;> simp [oppositeFrame]

theorem det_oppositeFrame (d : Side) : LinearEquiv.det (C.oppositeFrame j q d).linear = 1 := by
  cases d <;> exact det_rotateAbout _ _

theorem continuousAt_oppositeFrame (d : Side) (P : Pt) :
    ContinuousAt (fun t => C.oppositeFrame j t d P) 0 := by
  cases d
  · exact continuousAt_rotateAbout _ (continuousAt_coord 0).neg continuousAt_const
  · exact (continuousAt_rotateAbout _ (continuousAt_coord 1).neg continuousAt_const).add
      ((continuousAt_coord 2).smul continuousAt_const)

def oppositePos (a : Tag n) : Pt :=
  C.oppositeFrame j q (if a.level < j.castSucc.succ ∨ a = .gate j upper then upper else lower)
    (C.pos a)

@[simp] theorem oppositePos_zero (a : Tag n) : C.oppositePos j 0 a = C.pos a := by
  simp only [oppositePos, oppositeFrame_zero]

theorem continuousAt_oppositePos (a : Tag n) : ContinuousAt (fun t => C.oppositePos j t a) 0 :=
  C.continuousAt_oppositeFrame j _ _

theorem oppositePos_gate (d : Side) :
    C.oppositePos j q (.gate j d) = C.oppositeFrame j q d (C.pos (.gate j d)) := by
  cases d <;> simp [oppositePos, Tag.level]

theorem oppositePos_before {a : Tag n} (ha : a.level < j.castSucc.succ) :
    C.oppositePos j q a = C.oppositeFrame j q upper (C.pos a) := by
  rw [oppositePos, ite_eq_left (Or.inl ha)]

theorem oppositePos_after {a : Tag n} (ha : j.castSucc.succ < a.level) :
    C.oppositePos j q a = C.oppositeFrame j q lower (C.pos a) := by
  rw [oppositePos, ite_eq_right (not_or.mpr ⟨ha.not_gt, fun he => ha.ne' (congrArg Tag.level he)⟩)]

def oppositeLength : ℝ := (1 + q 2) * C.g j.castSucc.succ

theorem continuousAt_oppositeLength : ContinuousAt (C.oppositeLength j) 0 :=
  (continuousAt_const.add (continuousAt_coord 2)).mul continuousAt_const

theorem oppositePos_chord :
    C.oppositePos j q (.gate j lower) - C.oppositePos j q (.gate j upper) =
      C.oppositeLength j q • upper.chordDir (C.normalAngle j) := by
  rw [C.oppositePos_gate, C.oppositePos_gate]
  simp only [oppositeFrame, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    rotateAbout_self, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add]
  rw [add_sub_right_comm, oppositeLength, mul_smul, ← C.gate_chord j upper, opposite_upper,
    add_smul, one_smul]

def oppositeVector : Pt :=
  rotateVector (-(q 0)) (C.tipVector j) + (1 + q 2) • upper.chordDir (C.normalAngle j) +
    rotateVector (-(q 1)) ((C.symmetry .reverse).tipVector j.rev)

def oppositeCost (s δ : ℝ) : ℝ :=
  Wedge.f (C.g j.castSucc.castSucc) ((1 + δ) * C.g j.castSucc.succ) (C.meanRailAngle j.castSucc + s)

def oppositeDisk (i : Fin (n + 1)) : Disk :=
  if i = j.castSucc then
    Wedge.redraw (C.oppositePos j q (.gate j upper)) (C.normalAngle j)
      (C.g j.castSucc.castSucc) (C.oppositeLength j q) (C.meanRailAngle i + q 0)
  else if i = j.succ then
    Wedge.redraw (C.oppositePos j q (.gate j lower)) (C.normalAngle j + π)
      (C.g j.succ.succ) (C.oppositeLength j q) (C.meanRailAngle i + q 1)
  else (C.disk i).map (C.oppositeFrame j q (if i < j.castSucc then upper else lower))

theorem eq_disk_of_wedge_marks {i : Fin (n + 1)} {s : Side} (hz : C.rail i s = 0)
    {O : Disk} (ho : ∀ d, C.pos (tag i.castSucc d) ∈ O.circle ∧ C.pos (tag i.succ d) ∈ O.circle) :
    O = C.disk i := by
  have hn := C.wedge_not_collinear i hz
  by_contra hne
  exact (Disk.eq_or_eq_of_mem_circles hne (ne₁₂_of_not_collinear hn)
    ⟨(ho _).1, C.entrance_on i _⟩ ⟨(ho _).1, C.entrance_on i _⟩
    ⟨(ho _).2, C.exit_on i s.opposite⟩).elim (ne₁₃_of_not_collinear hn).symm
      (ne₂₃_of_not_collinear hn).symm

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem moving_tips :
    let P := C.oppositePos j q
    P (tag j.castSucc.castSucc upper) = P (.gate j upper) ∧
    P (tag j.succ.succ lower) = P (.gate j lower) := by
  dsimp only
  rw [C.oppositePos_before j q (by simp),
    C.oppositePos_after j q (a := tag j.succ.succ lower) (by simp),
    h.tips.1, h.tips.2, C.oppositePos_gate, C.oppositePos_gate]
  exact ⟨rfl, rfl⟩

variable {q}

theorem left_marks (hb : 0 < C.oppositeLength j q)
    (hw : C.meanRailAngle j.castSucc + q 0 ∈ Ioo 0 π) :
    let P := C.oppositePos j q
    let S := (C.oppositeDisk j q j.castSucc).circle
    (∀ d, P (tag j.castSucc.castSucc d) ∈ S ∧ P (tag j.castSucc.succ d) ∈ S) ∧
    ∠ (P (tag j.castSucc.castSucc lower)) (P (.gate j upper)) (P (.gate j lower)) =
      C.meanRailAngle j.castSucc + q 0 := by
  have hl : C.IsWedge j.castSucc := ⟨upper, h.left⟩
  have hf := C.entrance_chord j.castSucc upper
  rw [opposite_upper, h.tips.1, h.exterior_directions.1] at hf
  have he : C.oppositePos j q (tag j.castSucc.castSucc lower) - C.oppositePos j q (.gate j upper) =
      C.g j.castSucc.castSucc • upper.chordDir
        (C.normalAngle j - (C.meanRailAngle j.castSucc + q 0)) := by
    rw [C.oppositePos_before j q (by simp),
      C.oppositePos_gate, oppositeFrame, rotateAbout_self, rotateAbout_chordDir hf,
      sub_add_eq_sub_sub, sub_eq_add_neg _ (q 0)]
  obtain ⟨hf', ht, hm, ha⟩ := Wedge.redraw_marks hl.chords_pos.1 hb hw he (C.oppositePos_chord j q)
  simp only [oppositeDisk, ↓reduceIte, tag_gate]
  refine ⟨?_, ha⟩
  rintro (_ | _)
  · rw [(h.moving_tips q).1]; exact ⟨ht, ht⟩
  · exact ⟨hf', hm⟩

theorem right_marks (hb : 0 < C.oppositeLength j q)
    (hw : C.meanRailAngle j.succ + q 1 ∈ Ioo 0 π) :
    let P := C.oppositePos j q
    let S := (C.oppositeDisk j q j.succ).circle
    (∀ d, P (tag j.succ.castSucc d) ∈ S ∧ P (tag j.succ.succ d) ∈ S) ∧
    ∠ (P (.gate j upper)) (P (.gate j lower)) (P (tag j.succ.succ upper)) =
      C.meanRailAngle j.succ + q 1 := by
  have hr : C.IsWedge j.succ := ⟨lower, h.right⟩
  have hf := C.exit_chord j.succ lower
  rw [opposite_lower, h.tips.2, h.exterior_directions.2] at hf
  have he : C.oppositePos j q (tag j.succ.succ upper) - C.oppositePos j q (.gate j lower) =
      C.g j.succ.succ • upper.chordDir
        (C.normalAngle j + π - (C.meanRailAngle j.succ + q 1)) := by
    rw [C.oppositePos_after j q (by simp), C.oppositePos_gate]
    simp only [oppositeFrame, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, add_sub_add_right_eq_sub]
    rw [rotateAbout_self, rotateAbout_chordDir hf,
      show C.normalAngle j + π - (C.meanRailAngle j.succ + q 1) =
        C.normalAngle j - C.meanRailAngle j.succ + -(q 1) + π by ring, chordDir_add_pi]
  have hm : C.oppositePos j q (.gate j upper) - C.oppositePos j q (.gate j lower) =
      C.oppositeLength j q • upper.chordDir (C.normalAngle j + π) := by
    rw [← neg_sub, C.oppositePos_chord, ← smul_neg, chordDir_add_pi]
    congr 1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  obtain ⟨hf', ht, hm', ha⟩ := Wedge.redraw_marks hr.chords_pos.2 hb hw he hm
  simp only [oppositeDisk, ite_eq_right j.castSucc_lt_succ.ne', ↓reduceIte, Fin.castSucc_succ,
    tag_gate]
  refine ⟨?_, (angle_comm _ _ _).trans ha⟩
  rintro (_ | _)
  · exact ⟨hm', hf'⟩
  · rw [(h.moving_tips q).2]; exact ⟨ht, ht⟩

theorem eventually_parameters :
    ∀ᶠ t : OppositeParams in 𝓝 0, 0 < C.oppositeLength j t ∧
      C.meanRailAngle j.castSucc + t 0 ∈ Ioo 0 π ∧ C.meanRailAngle j.succ + t 1 ∈ Ioo 0 π := by
  have hl : C.IsWedge j.castSucc := ⟨upper, h.left⟩
  have hr : C.IsWedge j.succ := ⟨lower, h.right⟩
  have hb : 0 < C.oppositeLength j 0 := by simpa [oppositeLength] using C.g_pos j
  exact ((C.continuousAt_oppositeLength j).eventually_mem (Ioi_mem_nhds hb)).and
    (((continuousAt_const.add (continuousAt_coord 0)).eventually_mem (isOpen_Ioo.mem_nhds
      (by simpa using hl.angle_mem))).and
      ((continuousAt_const.add (continuousAt_coord 1)).eventually_mem (isOpen_Ioo.mem_nhds
        (by simpa using hr.angle_mem))))

theorem disk_zero (i : Fin (n + 1)) : C.oppositeDisk j 0 i = C.disk i := by
  obtain ⟨hb, hl, hr⟩ := h.eventually_parameters.self_of_nhds
  by_cases hi : i = j.castSucc
  · subst i
    apply C.eq_disk_of_wedge_marks h.left
    simpa only [oppositePos_zero] using (h.left_marks hb hl).1
  by_cases hj : i = j.succ
  · subst i
    apply C.eq_disk_of_wedge_marks h.right
    simpa only [oppositePos_zero] using (h.right_marks hb hr).1
  simp only [oppositeDisk, ite_eq_right hi, ite_eq_right hj, Disk.map, oppositeFrame_zero]

theorem continuousAt_center (i : Fin (n + 1)) :
    ContinuousAt (fun t => (C.oppositeDisk j t i).center) 0 := by
  obtain ⟨_, hl, hr⟩ := h.eventually_parameters.self_of_nhds
  by_cases hi : i = j.castSucc
  · subst i
    simp only [oppositeDisk, ↓reduceIte]
    exact Wedge.continuousAt_redraw_center _ _ (C.continuousAt_oppositePos j _)
      (C.continuousAt_oppositeLength j) (continuousAt_const.add (continuousAt_coord 0)) hl
  by_cases hj : i = j.succ
  · subst i
    simp only [oppositeDisk, ite_eq_right hi, ↓reduceIte]
    exact Wedge.continuousAt_redraw_center _ _ (C.continuousAt_oppositePos j _)
      (C.continuousAt_oppositeLength j) (continuousAt_const.add (continuousAt_coord 1)) hr
  simp only [oppositeDisk, ite_eq_right hi, ite_eq_right hj, Disk.map]
  exact C.continuousAt_oppositeFrame j _ _

def variation : C.Motion OppositeParams where
  pos := C.oppositePos j
  disk := C.oppositeDisk j
  pos_zero := C.oppositePos_zero j
  disk_zero := h.disk_zero
  continuousAt_pos := C.continuousAt_oppositePos j
  continuousAt_center := h.continuousAt_center

theorem rigid (q : OppositeParams) (i : Fin (n + 1)) (hi : i ≠ j.castSucc) (hj : i ≠ j.succ) :
    ∃ e, h.variation.RigidAt q i e := by
  rcases Fin.succ_le_or_le_castSucc i j with hgt | hle
  · have hk : j.castSucc.succ < i.castSucc := by
      rw [← Fin.castSucc_succ, Fin.castSucc_lt_castSucc_iff]
      exact lt_of_le_of_ne hgt hj.symm
    refine ⟨_, C.det_oppositeFrame j q lower, ?_, fun d => C.oppositePos_after j q ?_,
      fun d => C.oppositePos_after j q ?_⟩
    · simp only [variation, oppositeDisk, ite_eq_right hi, ite_eq_right hj,
        ite_eq_right (j.castSucc_lt_succ.le.trans hgt).not_gt]
    · rwa [level_tag]
    · rw [level_tag]; exact hk.trans i.castSucc_lt_succ
  · have hlt := lt_of_le_of_ne hle hi
    have hk := Fin.succ_lt_succ_iff.mpr hlt
    refine ⟨_, C.det_oppositeFrame j q upper, ?_, fun d => C.oppositePos_before j q ?_,
      fun d => C.oppositePos_before j q ?_⟩
    · simp only [variation, oppositeDisk, ite_eq_right hi, ite_eq_right hj, ite_eq_left hlt]
    · rw [level_tag]; exact i.castSucc_lt_succ.trans hk
    · rwa [level_tag]

theorem preserves_ties (q : OppositeParams) (i : Fin (n + 1)) (d : Side) (hz : C.rail i d = 0) :
    h.variation.pos q (tag i.castSucc d) = h.variation.pos q (tag i.succ d) := by
  by_cases hi : i = j.castSucc
  · subst i
    cases d
    · rw [tag_gate]; exact (h.moving_tips q).1
    · exact ((C.rail_opposite_pos _ h.left).ne' hz).elim
  by_cases hj : i = j.succ
  · subst i
    cases d
    · exact ((C.rail_opposite_pos _ h.right).ne' hz).elim
    · rw [Fin.castSucc_succ, tag_gate]; exact (h.moving_tips q).2.symm
  obtain ⟨_, he⟩ := h.rigid q i hi hj
  exact he.preserves_tie d hz

theorem eventually_admissible : ∀ᶠ q in 𝓝 0, h.variation.Admissible q := by
  filter_upwards [h.variation.eventually_admissible, h.eventually_parameters] with q ha ht
  refine ha (fun i d => ?_) (fun i d hz => Or.inl (h.preserves_ties q i d hz))
  by_cases hi : i = j.castSucc
  · subst i; exact (h.left_marks ht.1 ht.2.1).1 d
  by_cases hj : i = j.succ
  · subst i; exact (h.right_marks ht.1 ht.2.2).1 d
  obtain ⟨_, he⟩ := h.rigid q i hi hj
  exact he.incident d

theorem variation_ties (ha : h.variation.Admissible q) :
    (h.variation.chain ha).OppositeTies j :=
  ⟨(h.variation.chain_rail_eq_zero_iff ha _ _).mpr (h.preserves_ties q _ _ h.left),
    (h.variation.chain_rail_eq_zero_iff ha _ _).mpr (h.preserves_ties q _ _ h.right)⟩

theorem agreeOffGate (ha : h.variation.Admissible q) :
    AgreeOffGate C.weight (h.variation.weight q) j :=
  h.variation.agreeOffGate_of_rigid ha (h.rigid q)

theorem displacement (q : OppositeParams) :
    (C.g j.castSucc.succ)⁻¹ • (h.variation.pos q .sink - h.variation.pos q .source) =
      C.oppositeVector j q := by
  have he (u v A B : Pt) : v - u = A - u + (B - A) + (v - B) := by
    rw [sub_add_sub_cancel', sub_add_sub_cancel']
  have hk : j.castSucc.succ < (Tag.sink (n := n)).level := by
    rw [← Fin.castSucc_succ]; exact Fin.castSucc_lt_last _
  change _ • (C.oppositePos j q .sink - C.oppositePos j q .source) = _
  rw [he _ _ (C.oppositePos j q (.gate j upper)) (C.oppositePos j q (.gate j lower)),
    C.oppositePos_chord, smul_add, smul_add, oppositeLength, mul_comm (1 + q 2), mul_smul,
    inv_smul_smul₀ (C.g_pos j).ne', C.oppositePos_gate, C.oppositePos_gate,
    C.oppositePos_before j q (a := .source) (Fin.succ_pos _), C.oppositePos_after j q hk,
    oppositeVector, C.reverse_tipVector, tipVector]
  simp only [oppositeFrame, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, add_sub_add_right_eq_sub,
    rotateAbout_sub_rotateAbout, rotateVector_smul]

theorem span (q : OppositeParams) :
    h.variation.span q / C.g j.castSucc.succ = ‖C.oppositeVector j q‖ := by
  rw [← h.displacement, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (C.g_pos j)).le,
    Motion.span, dist_eq_norm', div_eq_inv_mul]

theorem eventually_chain :
    ∀ᶠ q in 𝓝 0, ∃ ha : h.variation.Admissible q,
      let D := h.variation.chain ha
      D.OppositeTies j ∧ AgreeOffGate C.weight D.weight j ∧
      D.g j.castSucc.succ = C.oppositeLength j q ∧
      D.meanRailAngle j.castSucc = C.meanRailAngle j.castSucc + q 0 ∧
      D.meanRailAngle j.succ = C.meanRailAngle j.succ + q 1 := by
  filter_upwards [h.eventually_admissible, h.eventually_parameters] with q ha ht
  have hz := h.variation_ties ha
  refine ⟨ha, hz, ?_, ?_, ?_, ?_⟩
  · rw [Motion.chain_weight]; exact h.agreeOffGate ha
  · rw [Motion.chain_g, tag_gate, tag_gate, dist_eq_norm']
    change ‖C.oppositePos j q _ - C.oppositePos j q _‖ = _
    rw [C.oppositePos_chord, norm_smul, norm_chordDir, mul_one, Real.norm_of_nonneg ht.1.le]
  · rw [h.variation.chain_wedge_angle ha _ hz.left, opposite_upper, tag_gate]
    change ∠ (C.oppositePos j q _) (C.oppositePos j q _) (C.oppositePos j q _) = _
    rw [(h.moving_tips q).1]
    exact (h.left_marks ht.1 ht.2.1).2
  · rw [h.variation.chain_wedge_angle ha _ hz.right, opposite_lower, Fin.castSucc_succ,
      tag_gate, tag_gate]
    exact (h.right_marks ht.1 ht.2.2).2

theorem eventually_throughLength :
    ∀ᶠ q in 𝓝 0,
      throughLength (h.variation.weight q) j lower = C.oppositeCost j (q 0) (q 2) ∧
      throughLength (h.variation.weight q) j upper =
        (C.symmetry .reverse).oppositeCost j.rev (q 1) (q 2) := by
  filter_upwards [h.eventually_chain] with q hq
  obtain ⟨ha, hz, _, hb, hl, hr⟩ := hq
  have he : h.variation.MovesGate q j.castSucc.castSucc (C.oppositeFrame j q upper) :=
    fun d => C.oppositePos_before j q (by simp)
  have hx : h.variation.MovesGate q j.succ.succ (C.oppositeFrame j q lower) :=
    fun d => C.oppositePos_after j q (by simp)
  rw [← Motion.chain_weight _ ha, throughLength_eq, throughLength_eq, hz.right, hz.left,
    add_zero, zero_add, ← opposite_upper, (h.variation.chain ha).rail_opposite_eq_f _ hz.left,
    ← opposite_lower, (h.variation.chain ha).rail_opposite_eq_f _ hz.right, Fin.castSucc_succ,
    hb, hl, hr, he.g_eq ha, hx.g_eq ha, oppositeCost, oppositeCost, C.reverse_opening,
    C.reverse_gate_length, C.reverse_exterior_length, Wedge.f_comm (C.oppositeLength j q)]
  exact ⟨rfl, rfl⟩

end OppositeTies
end DiskChain
end DelaunayStretch
