module

public import DelaunayStretch.Criticality.DetourTour
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped Real

namespace Ladder

def tourBetween (p q : Fin 5) : Finset (Fin 4) :=
  Finset.univ.filter fun j => min p q ≤ j.castSucc ∧ j.succ ≤ max p q

theorem mem_tourBetween {p q : Fin 5} {j : Fin 4} :
    j ∈ tourBetween p q ↔ min p q ≤ j.castSucc ∧ j.succ ≤ max p q := by
  simp only [tourBetween, Finset.mem_filter, Finset.mem_univ, true_and]

theorem tourBetween_comm (p q : Fin 5) : tourBetween p q = tourBetween q p := by
  simp only [tourBetween, min_comm p q, max_comm p q]

theorem tourBetween_eq_Icc {j k : Fin 4} (h : j ≤ k) :
    tourBetween j.castSucc k.succ = Finset.Icc j k := by
  have hjk := (Fin.castSucc_lt_succ_iff.mpr h).le
  ext l
  rw [mem_tourBetween, min_eq_left hjk, max_eq_right hjk, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_succ_iff, Finset.mem_Icc]

def clockwiseSteps (p q : Fin 5) : Finset (Fin 4) :=
  if p ≤ q then tourBetween p q else (tourBetween p q)ᶜ

end Ladder

def Side.railSteps (t a b : Side) : Finset (Fin 4) :=
  match t with
  | upper => clockwiseSteps a.entranceMark b.exitMark
  | lower => clockwiseSteps b.exitMark a.entranceMark

theorem Side.railSteps_eq (t a b : Side) :
    t.railSteps a b = insert (if t = upper then 0 else 2)
      ((if a = t then ∅ else {3}) ∪ (if b = t then ∅ else {1})) := by
  cases t <;> cases a <;> cases b <;> decide

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) {p q : Fin 5}

theorem sum_tourBetween (hpq : p ≤ q) :
    ∑ j ∈ tourBetween p q, C.tourArc i j =
      (C.disk i).radius * (C.tourAngle i q - C.tourAngle i p) := by
  rcases hpq.eq_or_lt with rfl | h
  · have he : tourBetween p p = ∅ := by
      ext j
      simp only [mem_tourBetween, min_self, max_self, Finset.notMem_empty, iff_false]
      exact fun hj => j.castSucc_lt_succ.not_ge (hj.2.trans hj.1)
    rw [he, Finset.sum_empty, sub_self, mul_zero]
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h.trans_le (Fin.le_last q)).ne
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le _).trans_lt h).ne'
  have hjk := Fin.castSucc_lt_succ_iff.mp h
  rw [tourBetween_eq_Icc hjk, C.sum_Icc_tourArc i hjk]

def tourAdvance (p q : Fin 5) : ℝ :=
  if p ≤ q then C.tourAngle i q - C.tourAngle i p
  else 2 * π - (C.tourAngle i p - C.tourAngle i q)

theorem sum_clockwiseSteps (p q : Fin 5) :
    ∑ j ∈ clockwiseSteps p q, C.tourArc i j = (C.disk i).radius * C.tourAdvance i p q := by
  rw [clockwiseSteps, tourAdvance]
  split
  · exact C.sum_tourBetween i ‹_›
  · rename_i h
    rw [tourBetween_comm, mul_sub, ← C.sum_tourArc, ← C.sum_tourBetween i (le_of_not_ge h),
      ← Finset.sum_add_sum_compl (tourBetween q p), add_sub_cancel_left]

theorem tourAngle_sub_mem_Ioo (hpq : p ≤ q)
    (hne : C.pos (tourTag i p) ≠ C.pos (tourTag i q)) :
    C.tourAngle i q - C.tourAngle i p ∈ Ioo 0 (2 * π) := by
  refine ⟨sub_pos.mpr (C.tourAngle_lt_of_ne i hpq hne),
    (C.tourAngle_sub_mem i hpq).2.lt_of_ne fun he => hne ?_⟩
  rw [← C.arcPoint_tourAngle, ← C.arcPoint_tourAngle, sub_eq_iff_eq_add'.mp he,
    (C.disk i).periodic_arcPoint upper _]

theorem tourAdvance_mem (hne : C.pos (tourTag i p) ≠ C.pos (tourTag i q)) :
    C.tourAdvance i p q ∈ Ioo 0 (2 * π) := by
  rw [tourAdvance]
  split
  · exact C.tourAngle_sub_mem_Ioo i ‹_› hne
  · rename_i h
    have ha := C.tourAngle_sub_mem_Ioo i (le_of_not_ge h) hne.symm
    exact ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩

theorem coe_tourAdvance (p q : Fin 5) :
    (C.tourAdvance i p q : Real.Angle) = (C.tourAngle i q : Real.Angle) - C.tourAngle i p := by
  rw [tourAdvance]
  split
  · exact Real.Angle.coe_sub _ _
  · rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, Real.Angle.coe_sub, zero_sub, neg_sub]

end DiskChain

theorem Disk.angle_eq_of_arcPoint_eq (O : Disk) (s : Side) {a b : ℝ}
    (he : O.arcPoint s a = O.arcPoint s b) : (a : Real.Angle) = b := by
  have hx := congrArg x he
  have hy := congrArg s.height he
  rw [O.x_arcPoint, O.x_arcPoint] at hx
  rw [O.height_arcPoint, O.height_arcPoint] at hy
  exact Real.Angle.cos_sin_inj (mul_left_cancel₀ O.radius_pos.ne' (add_left_cancel hy))
    (mul_left_cancel₀ O.radius_pos.ne' (add_left_cancel hx))

def directionAngle (d : Pt) : ℝ := (Complex.orthonormalBasisOneI.repr.symm d).arg

theorem directionAngle_spec {d : Pt} (hd : ‖d‖ = 1) :
    Real.cos (directionAngle d) = x d ∧ Real.sin (directionAngle d) = y d := by
  have hc := Complex.norm_mul_cos_arg (Complex.orthonormalBasisOneI.repr.symm d)
  have hs := Complex.norm_mul_sin_arg (Complex.orthonormalBasisOneI.repr.symm d)
  rw [LinearIsometryEquiv.norm_map, hd, one_mul] at hc hs
  simpa [directionAngle, x, y] using And.intro hc hs

theorem queryAxis_arcPoint (o : Pt) {d : Pt} (hd : ‖d‖ = 1) (O : Disk) (θ : ℝ) :
    queryAxis o hd (O.arcPoint upper θ) =
      (O.map (queryAxis o hd)).arcPoint upper (θ + directionAngle d) := by
  obtain ⟨hc, hs⟩ := directionAngle_spec hd
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (queryAxis o hd _) = x (queryAxis o hd O.center) + O.radius * Real.sin _
    rw [← sub_eq_iff_eq_add', x_queryAxis_sub, Real.sin_add, hc, hs]
    simp [Disk.arcPoint, PiLp.inner_apply, Fin.sum_univ_two, x, y]
    ring
  · change y (queryAxis o hd _) = y (queryAxis o hd O.center) + O.radius * Real.cos _
    rw [← sub_eq_iff_eq_add', y_queryAxis_sub, Real.cos_add, hc, hs]
    simp [Disk.arcPoint, quarterTurn, PiLp.inner_apply, Fin.sum_univ_two, x, y]
    ring

namespace DiskChain

variable {n m : ℕ} (C : DiskChain n) (i : Fin (n + 1))

theorem sum_clockwiseSteps_of_queryAxis (o : Pt) {d : Pt} (hd : ‖d‖ = 1)
    {p q : Fin 5} (hne : C.pos (tourTag i p) ≠ C.pos (tourTag i q))
    {a b : ℝ} (hab : b - a ∈ Ico 0 (2 * π))
    (ha : ((C.disk i).map (queryAxis o hd)).arcPoint upper a =
      queryAxis o hd (C.pos (tourTag i p)))
    (hb : ((C.disk i).map (queryAxis o hd)).arcPoint upper b =
      queryAxis o hd (C.pos (tourTag i q))) :
    ∑ j ∈ clockwiseSteps p q, C.tourArc i j = (C.disk i).radius * (b - a) := by
  rw [← C.arcPoint_tourAngle, queryAxis_arcPoint] at ha hb
  have hp := Disk.angle_eq_of_arcPoint_eq _ _ ha
  have hq := Disk.angle_eq_of_arcPoint_eq _ _ hb
  rw [C.sum_clockwiseSteps]
  congr 1
  apply AddCircle.injOn_coe_Ico (2 * π) 0
  · rw [zero_add]
    exact Ioo_subset_Ico_self (C.tourAdvance_mem i hne)
  · rw [zero_add]
    exact hab
  change (C.tourAdvance i p q : Real.Angle) = ↑(b - a)
  rw [coe_tourAdvance, Real.Angle.coe_sub, hp, hq, Real.Angle.coe_add, Real.Angle.coe_add,
    add_sub_add_right_eq_sub]

theorem sum_railSteps (t a b : Side) :
    ∑ j ∈ t.railSteps a b, C.tourArc i j =
      (if a = t then 0 else C.tourArc i 3) + C.rail i t +
      (if b = t then 0 else C.tourArc i 1) := by
  rw [Side.railSteps_eq]
  cases t <;> cases a <;> cases b <;>
    simp [tourArc_upper, tourArc_lower, add_comm, add_left_comm]

namespace DetourBlock

variable {C : DiskChain n} {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}
  (B : C.DetourBlock z m) (h : C.IsDetourMinimizer k s z)
  (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1)))

def originalTag : Tag m → Tag n
  | .source => tag (B.level 0) B.first_cut.choose
  | .gate j t => .gate (B.gateIdx j) t
  | .sink => tag (B.level (Fin.last (m + 1))) B.last_cut.choose

theorem originalTag_tag (l : Fin (m + 2)) (t : Side) :
    B.originalTag (tag l t) = tag (B.level l) (B.originalSide l t) := by
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    cases l using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last, B.originalSide_last]; rfl
    | cast j => rw [tag_gate, B.originalSide_gate, B.level_gate, tag_gate]; rfl

theorem chain_pos_originalTag (a : Tag m) :
    (B.chain h hne).pos a = B.align h hne (C.pos (B.originalTag a)) := by
  cases a with
  | source => rw [originalTag, ← B.first_cut.choose_spec]; rfl
  | gate => rfl
  | sink => rw [originalTag, ← B.last_cut.choose_spec]; rfl

variable (i : Fin (m + 1)) (t : Side)

theorem originalTag_entrance :
    B.originalTag (tag i.castSucc t) =
      tourTag (B.diskIdx i) (B.originalSide i.castSucc t).entranceMark := by
  rw [B.originalTag_tag, B.level_castSucc, tourTag_entrance]

theorem originalTag_exit :
    B.originalTag (tag i.succ t) =
      tourTag (B.diskIdx i) (B.originalSide i.succ t).exitMark := by
  rw [B.originalTag_tag, B.level_succ, tourTag_exit]

theorem chain_rail_zero_sides (hz : (B.chain h hne).rail i t = 0) :
    B.originalSide i.castSucc t = t ∧ B.originalSide i.succ t = t ∧
      C.rail (B.diskIdx i) t = 0 := by
  obtain ⟨he, hr⟩ := (B.chain_rail_eq_zero_iff h hne i t).mp hz
  have ha : B.originalSide i.castSucc t = t := by
    cases i using Fin.cases with
    | succ j => rw [Fin.castSucc_succ, B.originalSide_gate]
    | zero =>
      have hl : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h₀
        have hs := (congrArg Fin.succ h₀).trans (Fin.succ_last m)
        rw [rail_eq_zero_iff, Fin.castSucc_zero, tag_zero, hs, tag_last] at hz
        exact (dist_pos.mp (B.chain h hne).L_pos) hz
      obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hl
      rw [he, ← hj, B.originalSide_gate]
  exact ⟨ha, he.symm.trans ha, ha ▸ hr⟩

theorem chain_rail_eq_sum :
    (B.chain h hne).rail i t =
      ∑ j ∈ t.railSteps (B.originalSide i.castSucc t) (B.originalSide i.succ t),
        C.tourArc (B.diskIdx i) j := by
  let D := B.chain h hne
  by_cases hz : D.rail i t = 0
  · obtain ⟨ha, hb, hr⟩ := B.chain_rail_zero_sides h hne i t hz
    rw [hz, ha, hb, C.sum_railSteps, hr]
    simp
  have hp : D.pos (tag i.castSucc t) ≠ D.pos (tag i.succ t) := (D.rail_eq_zero_iff i t).not.mp hz
  rw [B.chain_pos_originalTag, B.chain_pos_originalTag, (B.align h hne).injective.ne_iff,
    B.originalTag_entrance, B.originalTag_exit] at hp
  have ha := ((D.disk i).arcPoint_arcPos t (D.entrance_on i t)).trans
    (B.chain_pos_originalTag h hne (tag i.castSucc t))
  have hb := ((D.disk i).arcPoint_arcPos t (D.exit_on i t)).trans
    (B.chain_pos_originalTag h hne (tag i.succ t))
  rw [B.originalTag_entrance] at ha
  rw [B.originalTag_exit] at hb
  have hang : (D.disk i).arcPos t (D.pos (tag i.succ t)) -
      (D.disk i).arcPos t (D.pos (tag i.castSucc t)) ∈ Ico 0 (2 * π) :=
    ⟨sub_nonneg.mpr (D.ordered i t), (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)⟩
  cases t with
  | upper =>
    exact (C.sum_clockwiseSteps_of_queryAxis (B.diskIdx i) (B.visit 0) (B.norm_direction h hne)
      hp hang ha hb).symm
  | lower =>
    rw [← (D.disk i).arcPoint_pi_sub] at ha hb
    rw [← sub_sub_sub_cancel_left _ _ π] at hang
    have he := C.sum_clockwiseSteps_of_queryAxis (B.diskIdx i) (B.visit 0) (B.norm_direction h hne)
      hp.symm hang hb ha
    rw [sub_sub_sub_cancel_left] at he
    exact he.symm

theorem chain_rail_eq :
    (B.chain h hne).rail i t =
      (if B.originalSide i.castSucc t = t then 0 else C.tourArc (B.diskIdx i) 3) +
      C.rail (B.diskIdx i) t +
      (if B.originalSide i.succ t = t then 0 else C.tourArc (B.diskIdx i) 1) := by
  rw [B.chain_rail_eq_sum, C.sum_railSteps]

end DetourBlock
end DiskChain

end DelaunayStretch
