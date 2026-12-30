module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ArcAngles
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.HingeAngles

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core.BoundaryArc

open Real Set EuclideanGeometry

variable {b n m : ℕ} {C : Core b n} {x y : Vertex n} {D : ℝ}
  (B : C.BoundaryArc x y (m + 1))

theorem step_mem_chordFaces (i : Fin (m + 1)) : B.step i ∈ B.chordFaces :=
  Finset.mem_Icc.mpr ⟨B.step_strictMono.monotone (Fin.zero_le i),
    B.step_strictMono.monotone (Fin.le_last i)⟩

namespace Transits

variable {B} (T : B.Transits D) {k l : Fin n}

theorem P_first : T.P (B.step 0) = (C.face (B.step 0)).old := by
  change C.fromHeld _ (T.z B.entrySide) • _ = _
  rw [T.z_entry, C.fromHeld_moveFraction, one_smul]

theorem Q_last : T.Q (B.step (Fin.last m)) = (C.face (B.step (Fin.last m))).fresh := by
  change C.fromHeld _ (T.z B.exitSide) • _ = _
  rw [T.z_exit, C.fromHeld_moveFraction, one_smul]

theorem Q_first_sbtw (hm : 0 < m) :
    Sbtw ℝ 0 (T.Q (B.step 0)) (C.face (B.step 0)).fresh :=
  T.Q_sbtw (Finset.left_mem_Icc.mpr (Finset.nonempty_Icc.mp (B.hinges_nonempty_iff.mpr hm)))

theorem P_last_sbtw (hm : 0 < m) :
    Sbtw ℝ 0 (T.P (B.step (Fin.last m))) (C.face (B.step (Fin.last m))).old :=
  T.P_sbtw (Finset.right_mem_Icc.mpr (Finset.nonempty_Icc.mp (B.hinges_nonempty_iff.mpr hm)))

def entrySector : ℝ :=
  let i := B.step 0
  ∠ (T.Q i) (C.face i).old (C.face i).fresh

def exitSector : ℝ :=
  let j := B.step (Fin.last m)
  ∠ (T.P j) (C.face j).fresh (C.face j).old

private theorem sector_pos {X Y Z : Point} (h : Sbtw ℝ 0 Z Y)
    (hx : ¬ Collinear ℝ ({X, 0, Y} : Set Point)) : 0 < ∠ Z X Y := by
  apply angle_pos_of_not_collinear
  rw [Set.insert_comm]
  intro hc
  have hs := h.wbtw.collinear
  have hall := (hs.collinear_insert_iff_of_ne (by simp) (by simp) h.ne_right).mpr hc
  exact hx ((hs.collinear_insert_iff_of_ne (by simp) (by simp) h.left_ne_right).mp hall)

theorem entrySector_pos (hm : 0 < m) : 0 < T.entrySector :=
  sector_pos (T.Q_first_sbtw hm) (C.face (B.step 0)).noncollinear

theorem exitSector_pos (hm : 0 < m) : 0 < T.exitSector := by
  apply sector_pos (T.P_last_sbtw hm)
  rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
  exact (C.face _).noncollinear

theorem entrySector_eq (hm : 0 < m) :
    T.entrySector = π - φ (C.t (B.step 0)) - (C.face (B.step 0)).δ - T.α (B.step 0) := by
  rw [eq_sub_iff_add_eq', α, T.P_first]
  exact (angle_add_angle_eq_of_sbtw (T.Q_first_sbtw hm)).trans
    (C.face (B.step 0)).triangle_angles.2.1

theorem exitSector_eq (hm : 0 < m) :
    T.exitSector = φ (C.t (B.step (Fin.last m))) - T.β (B.step (Fin.last m)) := by
  rw [eq_sub_iff_add_eq', β, T.Q_last]
  exact (angle_add_angle_eq_of_sbtw (T.P_last_sbtw hm)).trans
    (C.face (B.step (Fin.last m))).triangle_angles.2.2

def chordDirection (k : Fin n) : ℝ :=
  C.heading k.castSucc + (if C.move k then π - T.α k else T.α k)

theorem chordDirection_outgoing (hk : k ∈ B.chordFaces) :
    T.chordDirection k = C.heading k.succ + (if C.move k then T.β k else π - T.β k) := by
  rw [chordDirection, C.heading_succ]
  split <;> linarith only [T.angle_sum hk]

theorem chordDirection_adjacent (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) : T.chordDirection k = T.chordDirection l := by
  rw [T.chordDirection_outgoing hk, chordDirection, e, add_right_inj]
  have h := T.hinge_straight hk hl e true
  simp only [Bool.true_eq] at h
  split_ifs at h ⊢ <;> linarith only [h]

theorem chordDirection_eq_first (hk : k ∈ B.chordFaces) :
    T.chordDirection k = T.chordDirection (B.step 0) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
    rcases hl.eq_or_lt with he | h
    · rw [he]
    have hlt := Fin.strictMono_castSucc h
    obtain ⟨l, e⟩ := Fin.eq_succ_of_ne_zero ((Fin.zero_le _).trans_lt hlt).ne'
    have hlk : l < k := Fin.succ_le_castSucc_iff.mp e.ge
    have hl : l ∈ B.chordFaces :=
      Finset.mem_Icc.mpr ⟨Fin.castSucc_lt_succ_iff.mp (hlt.trans_eq e), hlk.le.trans hu⟩
    exact (T.chordDirection_adjacent hl hk e.symm).symm.trans (ih l hlk hl)

theorem entrySector_eq_turn (hm : 0 < m) :
    T.entrySector = if C.side x then T.chordDirection (B.step 0) - B.direction 0
      else B.direction 0 - T.chordDirection (B.step 0) := by
  rw [T.entrySector_eq hm, chordDirection, direction, unitDirection, C.heading_succ, B.move_step]
  split <;> ring

theorem exitSector_eq_turn (hm : 0 < m) :
    T.exitSector = if C.side x then B.direction (Fin.last m) - T.chordDirection (B.step (Fin.last m))
      else T.chordDirection (B.step (Fin.last m)) - B.direction (Fin.last m) := by
  rw [T.exitSector_eq hm, T.chordDirection_outgoing (B.step_mem_chordFaces _),
    direction, unitDirection, B.move_step]
  split <;> ring

theorem sum_deficit_eq_sectors (hm : 0 < m) :
    ∑ k, B.deficit k = T.entrySector + T.exitSector := by
  rw [B.sum_deficit, T.entrySector_eq_turn hm, T.exitSector_eq_turn hm,
    T.chordDirection_eq_first (B.step_mem_chordFaces (Fin.last m))]
  split <;> ring

end Transits

theorem sum_deficit_pos (hm : 0 < m) (h : C.InteriorLift x y D) : 0 < ∑ k, B.deficit k := by
  obtain ⟨T⟩ := B.chord_transits h
  rw [T.sum_deficit_eq_sectors hm]
  exact add_pos (T.entrySector_pos hm) (T.exitSector_pos hm)

end DelaunayDirect.WeakPrice.UnitPolygon.Core.BoundaryArc
