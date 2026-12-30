module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ChordCrossings

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open scoped EuclideanGeometry

variable {b n m : ℕ}

namespace CoreFace

variable (F : CoreFace b) {u v : ℝ}

theorem radial_angle (hu : 0 < u) (hv : 0 < v) :
    ∠ (u • F.old) (0 : Point) (v • F.fresh) = F.δ := by
  rw [← F.triangle_angles.1]
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hv]

theorem radial_noncollinear (hu : 0 < u) (hv : 0 < v) :
    ¬ Collinear ℝ ({u • F.old, 0, v • F.fresh} : Set Point) := by
  have h := F.noncollinear
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at h ⊢
  simpa only [smul_eq_zero, hu.ne', hv.ne', false_or, F.radial_angle hu hv,
    F.triangle_angles.1] using h

end CoreFace

namespace Core

variable (C : Core b n)

def moveFraction (k : Fin n) : unitInterval := if C.move k then 1 else 0

theorem mark_moveFraction_castSucc (k : Fin n) :
    C.mark k.castSucc (C.moveFraction k) = .inl (C.moving k) := by
  cases h : C.move k <;> simp [moveFraction, moving, h]

theorem mark_moveFraction_succ (k : Fin n) :
    C.mark k.succ (C.moveFraction k) = .inl (.inr k) := by
  rw [← C.endpoint_move k]
  cases h : C.move k <;> simp [moveFraction, h]

theorem fromHeld_moveFraction (k : Fin n) : C.fromHeld k (C.moveFraction k) = 1 := by
  cases h : C.move k <;> simp [fromHeld, moveFraction, h]

theorem fromHeld_pos (k : Fin n) {z : unitInterval} (hz : (z : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < C.fromHeld k z := by
  unfold fromHeld
  split
  · exact hz.1
  · exact sub_pos.mpr hz.2

namespace BoundaryArc

variable {C} {x y : Vertex n} {D : ℝ} (B : C.BoundaryArc x y (m + 1))
  {r s : Fin (n + 1)} {k l : Fin n}

def chordFaces := Finset.Icc (B.step 0) (B.step (Fin.last m))

def entrySide := (B.step 0).castSucc

def exitSide := (B.step (Fin.last m)).succ

theorem entry_lt_exit : B.entrySide < B.exitSide :=
  Fin.castSucc_lt_succ_iff.mpr (B.step_strictMono.monotone (Fin.le_last _))

theorem mem_hinges_iff : r ∈ B.hinges ↔ B.entrySide < r ∧ r < B.exitSide := by
  rw [hinges, Finset.mem_Icc, entrySide, exitSide, Fin.castSucc_lt_iff_succ_le,
    Fin.le_castSucc_iff]

theorem mem_chordFaces_iff : k ∈ B.chordFaces ↔
    B.entrySide ≤ k.castSucc ∧ k.succ ≤ B.exitSide := by
  rw [chordFaces, Finset.mem_Icc, entrySide, exitSide, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_succ_iff]

theorem mem_hinges_of_adjacent (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) : k.succ ∈ B.hinges := by
  rw [B.mem_hinges_iff]
  exact ⟨(B.mem_chordFaces_iff.mp hk).1.trans_lt Fin.castSucc_lt_succ,
    e.trans_lt (Fin.castSucc_lt_succ.trans_le (B.mem_chordFaces_iff.mp hl).2)⟩

structure Transits (D : ℝ) where
  lift : C.InteriorLift x y D
  cuts : C.OrderedCrossings B.hinges (.inl x) (.inl y) D

theorem chord_transits (h : C.InteriorLift x y D) : Nonempty (B.Transits D) := by
  obtain ⟨A⟩ := B.ordered_crossings h.2.2
  exact ⟨⟨h, A⟩⟩

namespace Transits

variable {B} (T : B.Transits D)

def z (r : Fin (n + 1)) : unitInterval :=
  if r = B.entrySide then C.moveFraction (B.step 0)
  else if r = B.exitSide then C.moveFraction (B.step (Fin.last m))
  else ⟨T.cuts.fraction r, Set.Ioo_subset_Icc_self (T.cuts.fraction r).property⟩

def time (r : Fin (n + 1)) : ℝ :=
  if r = B.entrySide then 0 else if r = B.exitSide then D else T.cuts.time r

theorem z_entry : T.z B.entrySide = C.moveFraction (B.step 0) := by simp [z]

theorem z_exit : T.z B.exitSide = C.moveFraction (B.step (Fin.last m)) := by
  simp [z, B.entry_lt_exit.ne']

theorem time_entry : T.time B.entrySide = 0 := by simp [time]

theorem time_exit : T.time B.exitSide = D := by simp [time, B.entry_lt_exit.ne']

theorem mark_entry : C.mark B.entrySide (T.z B.entrySide) = .inl x := by
  rw [T.z_entry, entrySide, C.mark_moveFraction_castSucc, B.moving_first]

theorem mark_exit : C.mark B.exitSide (T.z B.exitSide) = .inl y := by
  rw [T.z_exit, exitSide, C.mark_moveFraction_succ, B.fresh_last]

theorem z_hinge (hr : r ∈ B.hinges) : (T.z r : ℝ) = T.cuts.fraction r := by
  obtain ⟨hl, hu⟩ := B.mem_hinges_iff.mp hr
  simp [z, hl.ne', hu.ne]

theorem interior (hr : r ∈ B.hinges) : (T.z r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  (T.z_hinge hr).symm ▸ (T.cuts.fraction r).property

theorem mark_hinge (hr : r ∈ B.hinges) :
    C.mark r (T.z r) = .inr (r, T.cuts.fraction r) := by
  obtain ⟨hl, hu⟩ := B.mem_hinges_iff.mp hr
  simp only [z, hl.ne', hu.ne, ↓reduceIte, C.mark_interior]

theorem time_hinge (hr : r ∈ B.hinges) : T.time r = T.cuts.time r := by
  obtain ⟨hl, hu⟩ := B.mem_hinges_iff.mp hr
  simp [time, hl.ne', hu.ne]

theorem between (hr : B.entrySide ≤ r) (hrs : r ≤ s) (hs : s ≤ B.exitSide) :
    C.faces.Route C.wall (C.mark r (T.z r)) (C.mark s (T.z s)) (T.time s - T.time r) := by
  rcases hrs.eq_or_lt with rfl | h
  · rw [sub_self]
    exact .refl _
  rcases hr.eq_or_lt with rfl | hl
  · rw [T.mark_entry, T.time_entry, sub_zero]
    rcases hs.eq_or_lt with rfl | hu
    · rw [T.mark_exit, T.time_exit]
      exact T.lift.2.2
    have hₛ := B.mem_hinges_iff.mpr ⟨h, hu⟩
    rw [T.mark_hinge hₛ, T.time_hinge hₛ]
    exact T.cuts.initial s hₛ
  have hᵣ := B.mem_hinges_iff.mpr ⟨hl, h.trans_le hs⟩
  rw [T.mark_hinge hᵣ, T.time_hinge hᵣ]
  rcases hs.eq_or_lt with rfl | hu
  · rw [T.mark_exit, T.time_exit]
    exact T.cuts.terminal r hᵣ
  have hₛ := B.mem_hinges_iff.mpr ⟨hl.trans h, hu⟩
  rw [T.mark_hinge hₛ, T.time_hinge hₛ]
  exact T.cuts.between r hᵣ s hₛ h

theorem time_sub_le (hr : B.entrySide ≤ r) (hrs : r ≤ s) (hs : s ≤ B.exitSide)
    {d : ℝ} (path : C.faces.Travel (C.mark r (T.z r)) (C.mark s (T.z s)) d) :
    T.time s - T.time r ≤ d := by
  have left := (T.between le_rfl hr (hrs.trans hs)).travel
  have right := (T.between (hr.trans hrs) hs le_rfl).travel
  rw [T.mark_entry, T.time_entry, sub_zero] at left
  rw [T.mark_exit, T.time_exit] at right
  have hmin : C.d_I x y ≤ _ := Faces.d_I_le ((left.join path id).join right id)
  rw [T.lift.2.1] at hmin
  linarith only [hmin]

theorem time_sub_eq_transit (hk : k ∈ B.chordFaces) :
    T.time k.succ - T.time k.castSucc = C.transit k (T.z k.castSucc) (T.z k.succ) := by
  obtain ⟨hi, hj⟩ := B.mem_chordFaces_iff.mp hk
  refine le_antisymm (T.time_sub_le hi k.castSucc_le_succ hj (C.travel_across k _ _)) ?_
  rw [← C.dist_develop_across]
  exact C.dist_develop_le_travel (T.between hi k.castSucc_le_succ hj).travel

theorem fromHeld_pos (hk : k ∈ B.chordFaces) :
    0 < C.fromHeld k (T.z k.castSucc) ∧ 0 < C.fromHeld k (T.z k.succ) := by
  obtain ⟨hi, hj⟩ := Finset.mem_Icc.mp hk
  constructor
  · rcases hi.eq_or_lt with rfl | h
    · change 0 < C.fromHeld _ (T.z B.entrySide)
      rw [T.z_entry, C.fromHeld_moveFraction]
      exact zero_lt_one
    · exact C.fromHeld_pos k (T.interior ((B.castSucc_mem_hinges_iff k).mpr
        (Finset.mem_Ioc.mpr ⟨h, hj⟩)))
  · rcases hj.eq_or_lt with rfl | h
    · change 0 < C.fromHeld _ (T.z B.exitSide)
      rw [T.z_exit, C.fromHeld_moveFraction]
      exact zero_lt_one
    · exact C.fromHeld_pos k (T.interior ((B.succ_mem_hinges_iff k).mpr
        (Finset.mem_Ico.mpr ⟨hi, h⟩)))

theorem hinge_min (hk : k ∈ B.chordFaces) (hl : l ∈ B.chordFaces)
    (e : k.succ = l.castSucc) (w : unitInterval) :
    C.transit k (T.z k.castSucc) (T.z k.succ) + C.transit l (T.z k.succ) (T.z l.succ) ≤
      C.transit k (T.z k.castSucc) w + C.transit l w (T.z l.succ) := by
  have left := C.travel_across k (T.z k.castSucc) w
  rw [e] at left
  have hkl := k.castSucc_le_succ.trans (e.le.trans l.castSucc_le_succ)
  have h := T.time_sub_le (B.mem_chordFaces_iff.mp hk).1 hkl (B.mem_chordFaces_iff.mp hl).2
    (left.join (C.travel_across l w (T.z l.succ)) id)
  rw [← T.time_sub_eq_transit hk, e, ← T.time_sub_eq_transit hl]
  linarith only [h]

end Transits

end BoundaryArc

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
