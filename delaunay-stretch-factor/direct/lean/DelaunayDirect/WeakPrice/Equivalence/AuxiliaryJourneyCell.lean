module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyTangency

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex}

structure TransversePortion (D : AuxiliaryDevelopment n) (i j : Fin (n + 1))
    (p : Fin (n + 2) → ℂ) (x y : D.boundary.Vertex) : Prop
    extends D.ShortestCornerJourney i j p x y where
  interiorMarks : D.InteriorMarks i j p
  ne : p i.castSucc ≠ p j.succ
  transverse : D.TransverseMarks i j p

namespace TransversePortion

variable (P : D.TransversePortion i j p x y)

def cut (a : Fin (n + 2)) : Option Separator :=
  if ha : a ∈ Ioo i.castSucc j.succ then
    have hl : i.val < a.val := ha.1
    have hr : a.val < j.val + 1 := ha.2
    let r : Fin n := ⟨a.val - 1, by omega⟩
    some (P.transverse r (by simp only [Fin.le_def, Fin.val_castSucc, r]; omega)
      (by simp only [Fin.le_def, Fin.val_succ, r]; omega)).separator
  else none

theorem cut_none_iff (a : Fin (n + 2)) :
    P.cut a = none ↔ a ∉ Ioo i.castSucc j.succ := by
  unfold cut
  split <;> simp [*]

@[simp] theorem cut_start : P.cut i.castSucc = none := by simp [P.cut_none_iff]

@[simp] theorem cut_end : P.cut j.succ = none := by simp [P.cut_none_iff]

theorem cut_internal (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    P.cut r.castSucc.succ = some (P.transverse r hi hj).separator := by
  rw [cut, dite_eq_left (internal_cut_mem hi hj)]

theorem entry_u (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim 0 Separator.u = journeyFraction i j p k.castSucc := by
  rcases hk.1.eq_or_lt with rfl | hi
  · simp [journeyFraction]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [← Fin.succ_castSucc, P.cut_internal (Fin.le_castSucc_iff.mpr hi) hk.2,
    Option.elim_some, TransverseCrossing.separator_u]

theorem exit_u (hk : k ∈ Icc i j) :
    (P.cut k.succ).elim 1 Separator.u = journeyFraction i j p k.succ := by
  rcases hk.2.eq_or_lt with rfl | hj
  · simp [journeyFraction, (dist_pos.mpr P.ne).ne']
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [P.cut_internal hk.1 (Fin.castSucc_lt_iff_succ_le.mp hj),
      Option.elim_some, TransverseCrossing.separator_u]
  · exact (hj.not_ge j.le_last).elim

theorem cut_lt (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim 0 Separator.u < (P.cut k.succ).elim 1 Separator.u := by
  rw [P.entry_u hk, P.exit_u hk]
  have hl := Fin.castSucc_le_castSucc_iff.mpr hk.1
  have hr := Fin.succ_le_succ_iff.mpr hk.2
  exact P.toShortestCornerJourney.strictMonoOn_journeyFraction P.interiorMarks P.ne
    ⟨hl, k.castSucc_le_succ.trans hr⟩ ⟨hl.trans k.castSucc_le_succ, hr⟩ k.castSucc_lt_succ

def entry (k : Fin (n + 1)) : (D.cell k).Vertex :=
  if h : k = i then
    (show ∃ a, D.vertexMap k a = x by rw [h]; exact P.start_incident).choose
  else (D.cell k).entry

def exit (k : Fin (n + 1)) : (D.cell k).Vertex :=
  if h : k = j then
    (show ∃ a, D.vertexMap k a = y by rw [h]; exact P.end_incident).choose
  else (D.cell k).exit

@[simp] theorem vertexMap_entry : D.vertexMap i (P.entry i) = x := by
  rw [entry, dite_eq_left rfl]
  exact (mem_range.mp P.start_incident).choose_spec

@[simp] theorem vertexMap_exit : D.vertexMap j (P.exit j) = y := by
  rw [exit, dite_eq_left rfl]
  exact (mem_range.mp P.end_incident).choose_spec

theorem entry_of_lt (hi : i < k) : P.entry k = (D.cell k).entry := dite_eq_right hi.ne'

theorem exit_of_lt (hj : k < j) : P.exit k = (D.cell k).exit := dite_eq_right hj.ne

local notation "S" => p i.castSucc
local notation "T" => p j.succ

theorem entryAt (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim (toUnit S T ((D.cell k).vertex (P.entry k)) = 0)
      (fun d => d.IsSide (toUnit S T (D.cell k).center) ((D.cell k).radius / dist S T)
        (lifts S T (D.cell k).θ) (P.entry k)) := by
  rcases hk.1.eq_or_lt with rfl | hi
  · rw [P.cut_start, Option.elim_none, ← D.develop_vertexMap, P.vertexMap_entry,
      ← P.start_eq, toUnit_source]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [show P.cut r.succ.castSucc = _ from P.cut_internal (Fin.le_castSucc_iff.mpr hi) hk.2,
    Option.elim_some, P.entry_of_lt hi, TransverseCrossing.separator_isSide_iff]
  exact Sym2.eq_iff.mpr (.inr (D.entry_endpoints r))

theorem exitAt (hk : k ∈ Icc i j) :
    (P.cut k.succ).elim (toUnit S T ((D.cell k).vertex (P.exit k)) = 1)
      (fun d => d.IsSide (toUnit S T (D.cell k).center) ((D.cell k).radius / dist S T)
        (lifts S T (D.cell k).θ) (P.exit k)) := by
  rcases hk.2.eq_or_lt with rfl | hj
  · rw [P.cut_end, Option.elim_none, ← D.develop_vertexMap, P.vertexMap_exit,
      ← P.end_eq, toUnit_target P.ne]
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [P.cut_internal hk.1 (Fin.castSucc_lt_iff_succ_le.mp hj), Option.elim_some,
      P.exit_of_lt hj, TransverseCrossing.separator_isSide_iff]
    exact Sym2.eq_iff.mpr (.inl (D.exit_endpoints r))
  · exact (hj.not_ge j.le_last).elim

def cell (hk : k ∈ Icc i j) : AuxiliaryCell (P.cut k.castSucc) (P.cut k.succ) where
  n := (D.cell k).n
  size := (D.cell k).size
  center := toUnit S T (D.cell k).center
  radius := (D.cell k).radius / dist S T
  radius_pos := SegmentNormalization.radius_pos P.ne (D.cell k).radius_pos
  θ := lifts S T (D.cell k).θ
  ordered := ordered_lifts S T (D.cell k).ordered
  entry := P.entry k
  exit := P.exit k
  entryAt := by
    simpa only [AuxiliaryCell.vertex, toUnit_circleMap, lifts] using P.entryAt hk
  exitAt := by
    simpa only [AuxiliaryCell.vertex, toUnit_circleMap, lifts] using P.exitAt hk
  lt := P.cut_lt hk

theorem cell_oppositeAngle (hk : k ∈ Icc i j) (a : (D.cell k).Vertex) :
    oppositeAngle (P.cell hk).θ a = oppositeAngle (D.cell k).θ a :=
  oppositeAngle_lifts S T _ a

theorem cell_sideBounds_iff (hk : k ∈ Icc i j) (f : (D.cell k).Vertex → ℝ) :
    SideBounds (P.cell hk).radius (P.cell hk).θ (fun a => f a / dist S T) ↔
      SideBounds (D.cell k).radius (D.cell k).θ f :=
  sideBounds_lifts_iff P.ne _ _ f

variable (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)

theorem cell_exitAngle :
    let C := P.cell (k := r.castSucc) ⟨hi, r.castSucc_le_succ.trans hj⟩
    oppositeAngle C.θ C.exit = D.exitAngle r :=
  (P.cell_oppositeAngle ⟨hi, r.castSucc_le_succ.trans hj⟩ (P.exit r.castSucc)).trans
    (congrArg (oppositeAngle _) (P.exit_of_lt (r.castSucc_lt_succ.trans_le hj)))

theorem cell_entryAngle :
    let C := P.cell (k := r.succ) ⟨hi.trans r.castSucc_le_succ, hj⟩
    oppositeAngle C.θ C.entry = D.entryAngle r :=
  (P.cell_oppositeAngle ⟨hi.trans r.castSucc_le_succ, hj⟩ (P.entry r.succ)).trans
    (congrArg (oppositeAngle _) (P.entry_of_lt (hi.trans_lt r.castSucc_lt_succ)))

end TransversePortion

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
