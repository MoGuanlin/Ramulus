module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ChordTransits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core.BoundaryArc.Transits

open Real Set EuclideanGeometry

variable {b n m : ℕ} {C : Core b n} {x y : Vertex n} {B : C.BoundaryArc x y (m + 1)}
  {D : ℝ} (T : B.Transits D) {k l : Fin n}

def P (k : Fin n) : Point := C.fromHeld k (T.z k.castSucc) • (C.face k).old

def Q (k : Fin n) : Point := C.fromHeld k (T.z k.succ) • (C.face k).fresh

def α (k : Fin n) : ℝ := ∠ (0 : Point) (T.P k) (T.Q k)

def β (k : Fin n) : ℝ := ∠ (0 : Point) (T.Q k) (T.P k)

theorem noncollinear (hk : k ∈ B.chordFaces) :
    ¬ Collinear ℝ ({T.P k, 0, T.Q k} : Set Point) :=
  (C.face k).radial_noncollinear (T.fromHeld_pos hk).1 (T.fromHeld_pos hk).2

theorem held_angle (hk : k ∈ B.chordFaces) :
    ∠ (T.P k) (0 : Point) (T.Q k) = (C.face k).δ :=
  (C.face k).radial_angle (T.fromHeld_pos hk).1 (T.fromHeld_pos hk).2

theorem α_mem (hk : k ∈ B.chordFaces) : T.α k ∈ Ioo 0 π := by
  have h := T.noncollinear hk
  rw [Set.insert_comm] at h
  exact ⟨angle_pos_of_not_collinear h, angle_lt_pi_of_not_collinear h⟩

theorem β_mem (hk : k ∈ B.chordFaces) : T.β k ∈ Ioo 0 π := by
  have h := T.noncollinear hk
  rw [Set.insert_comm, Set.pair_comm] at h
  exact ⟨angle_pos_of_not_collinear h, angle_lt_pi_of_not_collinear h⟩

theorem angle_sum (hk : k ∈ B.chordFaces) :
    T.α k + T.β k + (C.face k).δ = π := by
  have h := angle_add_angle_add_angle_eq_pi (T.Q k) (ne₁₂_of_not_collinear (T.noncollinear hk))
  rw [angle_comm (T.P k) (T.Q k), angle_comm (T.Q k) 0, T.held_angle hk] at h
  exact h

private theorem sbtw_radial {X : Point} {w : unitInterval} (k : Fin n)
    (hw : (w : ℝ) ∈ Ioo (0 : ℝ) 1) (hX : 0 ≠ X) :
    Sbtw ℝ 0 (C.fromHeld k w • X) X := by
  have hu : C.fromHeld k w ∈ Ioo 0 1 := by
    refine ⟨C.fromHeld_pos k hw, ?_⟩
    unfold Core.fromHeld
    split
    · exact hw.2
    · exact sub_lt_self _ hw.1
  simpa only [AffineMap.lineMap_apply_module, smul_zero, zero_add] using
    (sbtw_lineMap_iff.mpr ⟨hX, hu⟩)

theorem P_sbtw (hr : k.castSucc ∈ B.hinges) : Sbtw ℝ 0 (T.P k) (C.face k).old :=
  sbtw_radial k (T.interior hr) (ne₁₂_of_not_collinear (C.face k).noncollinear).symm

theorem Q_sbtw (hr : k.succ ∈ B.hinges) : Sbtw ℝ 0 (T.Q k) (C.face k).fresh :=
  sbtw_radial k (T.interior hr) (ne₂₃_of_not_collinear (C.face k).noncollinear)

private theorem hasDerivAt_radial_dist {g : ℝ → ℝ} {u g' : ℝ} {X Y : Point}
    (dg : HasDerivAt g g' u) (hu : 0 < g u) (hne : g u • X ≠ Y) :
    HasDerivAt (fun w => dist (g w • X) Y)
      (g' * cos (∠ (0 : Point) (g u • X) Y) * ‖X‖) u := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := ((dg.smul_const X).sub_const Y).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [sqrt_sq (norm_nonneg _)] at hd
  simp_rw [dist_eq_norm]
  refine hd.congr_deriv ?_
  rw [real_inner_smul_right, real_inner_comm, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, zero_sub, ← neg_sub (g u • X) Y,
    InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    div_eq_iff (mul_ne_zero two_ne_zero hn)]
  ring

private def radial (a : Bool) (w : ℝ) : ℝ := if a then w else 1 - w

private theorem hasDerivAt_radial (a : Bool) (u : ℝ) :
    HasDerivAt (radial a) (if a then 1 else -1) u := by
  cases a
  · exact (hasDerivAt_id' u).const_sub 1
  · exact hasDerivAt_id' u

theorem hinge_cos (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) :
    (if C.move k then 1 else -1) * cos (T.β k) +
      (if C.move l then 1 else -1) * cos (T.α l) = 0 := by
  let f (w : ℝ) := dist (radial (C.move k) w • (C.face k).fresh) (T.P k)
  let g (w : ℝ) := dist (radial (C.move l) w • (C.face l).old) (T.Q l)
  have hf (w : unitInterval) : f w = C.transit k (T.z k.castSucc) w := dist_comm _ _
  have hg (w : unitInterval) : g w = C.transit l w (T.z l.succ) := rfl
  have hmin : IsMinOn (fun w => f w + g w) (Icc 0 1) (T.z k.succ : ℝ) := by
    refine isMinOn_iff.mpr fun w hw => ?_
    simpa only [← hf, ← hg] using T.hinge_min hk hl e ⟨w, hw⟩
  have df : HasDerivAt f ((if C.move k then 1 else -1) * cos (T.β k) * ‖(C.face k).fresh‖)
      (T.z k.succ : ℝ) :=
    hasDerivAt_radial_dist (hasDerivAt_radial _ _) (T.fromHeld_pos hk).2
      (ne₁₃_of_not_collinear (T.noncollinear hk)).symm
  have dg : HasDerivAt g ((if C.move l then 1 else -1) * cos (T.α l) * ‖(C.face l).old‖)
      (T.z l.castSucc : ℝ) :=
    hasDerivAt_radial_dist (hasDerivAt_radial _ _) (T.fromHeld_pos hl).1
      (ne₁₃_of_not_collinear (T.noncollinear hl))
  rw [← e] at dg
  obtain ⟨ha, hb⟩ := T.interior (B.mem_hinges_of_adjacent hk hl e)
  have h := (hmin.isLocalMin (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (df.add dg)
  rw [← dist_zero_right, ← dist_zero_right, (C.face_lengths k).2, (C.face_lengths l).1,
    e, ← add_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (C.face l).L_pos.ne'

theorem hinge_same (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) (hm : C.move k = C.move l) :
    T.β k + T.α l = π := by
  have h := T.hinge_cos hk hl e
  rw [hm, ← mul_add] at h
  have hz := (mul_eq_zero.mp h).resolve_left (by split <;> simp)
  obtain ⟨ha, hb⟩ := T.α_mem hl
  apply eq_sub_iff_add_eq.mp
  refine injOn_cos (Ioo_subset_Icc_self (T.β_mem hk))
    ⟨sub_nonneg.mpr hb.le, sub_le_self _ ha.le⟩ ?_
  rw [cos_pi_sub]
  exact eq_neg_of_add_eq_zero_left hz

theorem hinge_switch (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) (hm : C.move k ≠ C.move l) :
    T.β k = T.α l := by
  apply injOn_cos (Ioo_subset_Icc_self (T.β_mem hk)) (Ioo_subset_Icc_self (T.α_mem hl))
  have h := T.hinge_cos hk hl e
  rw [Bool.eq_not_of_ne hm] at h
  cases ha : C.move l <;> simpa [ha, add_eq_zero_iff_eq_neg] using h

theorem hinge_straight (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) (a : Bool) :
    (if a = C.move k then π - T.β k else T.β k) +
      (if a = C.move l then π - T.α l else T.α l) = π := by
  by_cases hm : C.move k = C.move l
  · rw [hm]
    split <;> linarith only [T.hinge_same hk hl e hm]
  · rw [T.hinge_switch hk hl e hm, Bool.eq_not_of_ne hm]
    cases a <;> cases C.move l <;> simp

end DelaunayDirect.WeakPrice.UnitPolygon.Core.BoundaryArc.Transits
