module

public import DelaunayDirect.LowerGP.CoreStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

namespace InitialFan

def node (h : ℝ) (j : ℕ) : Site := ⟨(points h j).A, (labels h j).A⟩

def upperFace (h : ℝ) (j : ℕ) : Face Site :=
  ⟨node h j, node h (j + 1), ⟨Ends.initial.B, 0⟩⟩

theorem points_succ (h : ℝ) (i : ℕ) :
    points h (i + 1) = (points h i).step .A h (length h i)
      (fanParam (π / 2) (d h) i) (-(i * d h)) 1 := by
  unfold points
  rw [Ends.fan_succ, Side.sign, neg_one_mul, zero_add]
  rfl

variable {h : ℝ} {i : ℕ}

theorem boundary_eq {n : ℕ} {C : CoreEdge n} (T : CoreStep C h)
    (hm : T.m = .A) (hν : C.ν = 1)
    (hp : C.points = points h i) (hl : C.labels = labels h i)
    (hp' : T.next.points = points h (i + 1)) (hl' : T.next.labels = labels h (i + 1)) :
    T.boundary.map T.next.site = upperFace h i := by
  have ha : T.next.idx.A = Fin.last n := by
    simpa only [hm, Ends.moving] using T.next_moving
  simp only [CoreStep.boundary, hm, hν, Side.sign, one_mul, ite_true, Face.map,
    T.site_old, ← ha, Ends.moving, Ends.fixed]
  change Face.mk (α := Site) ⟨C.points.A, C.labels.A⟩ ⟨T.next.points.A, T.next.labels.A⟩
    ⟨C.points.B, C.labels.B⟩ = _
  rw [hp, hl, hp', hl', fixed_B]
  rfl

structure Prefix (h : ℝ) (i : ℕ) where
  mesh : h ∈ Ioc 0 (1 / 2)
  nonempty : 1 ≤ i
  le_stop : i ≤ stop h
  strip : CoreStrip (i + 2)
  valid : strip.Valid h
  points_eq : strip.edge.points = points h i
  labels_eq : strip.edge.labels = labels h i
  sign : strip.edge.ν = 1
  index_A : strip.edge.idx.A.val = i + 1
  index_B : strip.edge.idx.B.val = 1
  apex_index : strip.apex.val = if i = 1 then 0 else i
  apex_eq : strip.edge.site strip.apex = node h (i - 1)
  hinges_eq : ∀ H ∈ strip.hinges,
    (H.before.map strip.edge.site).angle + (H.after.map strip.edge.site).angle = π
  upper_eq : strip.upper.map (fun F => F.map strip.edge.site) =
    (List.range i).map (upperFace h)
  lower_eq : strip.lower = []

namespace Prefix

open CoreStrip

def start (hh : h ∈ Ioc 0 (1 / 2)) : Prefix h 1 where
  mesh := hh
  nonempty := le_rfl
  le_stop := one_le_stop hh
  strip := first hh
  valid := first_valid hh
  points_eq := first_points hh
  labels_eq := first_labels hh
  sign := rfl
  index_A := rfl
  index_B := rfl
  apex_index := rfl
  apex_eq := by
    rw [first, (firstStep hh).site_old]
    simp only [node, Nat.sub_self, points_zero, labels_zero]
    rfl
  hinges_eq := by simp [first]
  upper_eq := by
    have he := boundary_eq (i := 0) (firstStep hh) rfl rfl rfl
      (by rw [labels_zero]; rfl) (first_points hh) (first_labels hh)
    exact congrArg (fun F => [F]) he
  lower_eq := rfl

variable (P : Prefix h i)

theorem active :
    P.strip.edge.points.Active (length h i) (-(i * d h)) P.strip.edge.ν := by
  rw [P.points_eq, P.sign]
  exact InitialFan.active P.mesh P.le_stop

theorem precedingAngle :
    P.strip.precedingAngle = fanParam (π / 2) (d h) i := by
  rw [CoreStrip.precedingAngle, P.points_eq, P.apex_eq]
  exact Ends.active_initial.fan_last_angle (step P.mesh) .A
    ((mem_iff_le_stop P.mesh).mpr P.le_stop).1 P.nonempty

def nextStep (hi : i < stop h) : CoreStep P.strip.edge h where
  m := .A
  L := length h i
  θ := -(i * d h)
  a := fanParam (π / 2) (d h) i
  δ := h
  active := P.active
  step := (step P.mesh).fanStep ((mem_iff_le_stop P.mesh).mpr hi).1

def extend (hi : i < stop h) : Prefix h (i + 1) := by
  let T := P.nextStep hi
  have hs : P.strip.edge.ν * T.m.sign = -1 := by rw [P.sign, one_mul]; rfl
  have hp : T.next.points = points h (i + 1) := by
    rw [T.next_points, P.points_eq, P.sign, points_succ]
    rfl
  have hl : T.next.labels = labels h (i + 1) := by
    rw [T.next_labels, P.labels_eq, labels_succ]
    rfl
  have hb : T.next.LabelBound := by
    rw [CoreEdge.LabelBound, hp, hl]
    exact active_label_le P.mesh hi
  have hu := boundary_eq T rfl P.sign P.points_eq P.labels_eq hp hl
  refine {
    mesh := P.mesh
    nonempty := Nat.succ_pos _
    le_stop := hi
    strip := P.strip.extend T
    valid := P.valid.extend T ⟨P.mesh.1.le, le_rfl⟩ hb P.precedingAngle.le
    points_eq := hp
    labels_eq := hl
    sign := P.sign
    index_A := rfl
    index_B := P.index_B
    apex_index := ?_
    apex_eq := ?_
    hinges_eq := ?_
    upper_eq := ?_
    lower_eq := ?_ }
  · rw [ite_eq_right (Nat.ne_of_gt (Nat.succ_lt_succ P.nonempty))]
    exact P.index_A
  · rw [P.strip.extend_apex, Nat.succ_sub_one]
    change Site.mk P.strip.edge.points.A P.strip.edge.labels.A = _
    rw [P.points_eq, P.labels_eq]
    rfl
  · simp only [CoreStrip.extend, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_singleton]
    refine ⟨fun H hH => ?_, (T.hinge_eq_pi_iff P.strip.apex).mpr P.precedingAngle⟩
    simp only [Hinge.map, T.retain]
    exact P.hinges_eq H hH
  · simp only [CoreStrip.extend, ite_eq_left hs, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, T.retain, P.upper_eq, hu]
  · simp only [CoreStrip.extend, ite_eq_left hs, P.lower_eq, List.map_nil]

end Prefix

def corePrefix (hh : h ∈ Ioc 0 (1 / 2)) : ∀ i, 1 ≤ i → i ≤ stop h → Prefix h i
  | 0, hi, _ => (Nat.not_succ_le_zero 0 hi).elim
  | 1, _, _ => Prefix.start hh
  | i + 2, _, hi => (corePrefix hh (i + 1) (Nat.succ_pos _) (Nat.le_of_succ_le hi)).extend hi

def stopped (hh : h ∈ Ioc 0 (1 / 2)) : Prefix h (stop h) :=
  corePrefix hh _ (one_le_stop hh) le_rfl

def bearing (h : ℝ) (j : ℕ) : ℝ := -((2 * j + 1) * d h)

def bearings (h : ℝ) (i : ℕ) : List ℝ := (List.range i).map (bearing h)

theorem bearing_strictAnti (hh : h ∈ Ioc 0 (1 / 2)) : StrictAnti (bearing h) := by
  intro j k hjk
  have hlt : (j : ℝ) < k := Nat.cast_lt.mpr hjk
  exact neg_lt_neg (mul_lt_mul_of_pos_right (by linarith only [hlt]) (d_mem hh).1)

theorem bearings_decreasing (hh : h ∈ Ioc 0 (1 / 2)) (i : ℕ) :
    (bearings h i).Pairwise (· > ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun hjk => bearing_strictAnti hh hjk)

private theorem stop_mean_lt (hh : h ∈ Ioc 0 (1 / 2)) :
    (labels h (stop h)).mean < 3 / 4 := by
  have hc : cos (3 / 4) < 3 / 4 :=
    (cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num)
  apply lt_of_not_ge
  intro hm
  have hv := hm.trans (sub_nonneg.mp (angle_sub_mean_mem hh).1)
  have hcos := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
    ((angle_mem hh).2.le.trans (half_le_self pi_pos.le)) hv
  exact (hcos.trans_lt hc).not_ge (hm.trans (sub_nonneg.mp (cos_sub_mean_mem hh).1))

theorem bearing_mem (hh : h ∈ Ioc 0 (1 / 2)) (hi : i < stop h) :
    bearing h i ∈ Ioo (-1.50) 0 := by
  have hd := (d_mem hh).1
  have hl := sin_le hd.le
  rw [sin_d hh] at hl
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)) hd.le
  rw [Nat.cast_succ, add_mul, one_mul] at hi'
  have hs := mul_le_mul_of_nonneg_right hh.2 hh.1.le
  rw [bearing, mem_Ioo, neg_lt_neg_iff, neg_lt_zero]
  refine ⟨?_, mul_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (Nat.cast_nonneg _)) one_pos) hd⟩
  linarith only [stop_mean_lt hh, (angle_sub_mean_mem hh).2, hi', hl, hs, hh.1]

theorem bearings_mem (hh : h ∈ Ioc 0 (1 / 2)) (hi : i ≤ stop h) :
    ∀ φ ∈ bearings h i, φ ∈ Ioo (-1.50) 0 := by
  simp only [bearings, List.forall_mem_map, List.mem_range]
  exact fun _ hj => bearing_mem hh (hj.trans_le hi)

theorem upperFace_step (hh : h ∈ Ioc 0 (1 / 2)) (hi : i < stop h) :
    (upperFace h i).dst.point = (upperFace h i).src.point + displacement h (bearing h i) ∧
    (upperFace h i).dst.label = (upperFace h i).src.label + h ∧
    (upperFace h i).angle = d h := by
  have ha := ((mem_iff_le_stop hh).mpr (Nat.succ_le_of_lt hi)).1
  refine ⟨?_, ?_, Ends.active_initial.fan_angle_fixed (step hh) .A ha⟩
  · have hu := Ends.initial.moving_fan_succ .A (step hh) 0 1 ha
    rw [Side.sign, sub_self, zero_add, neg_one_mul, zero_add, one_mul] at hu
    exact hu
  · change (labels h (i + 1)).A = (labels h i).A + h
    rw [labels_succ]
    rfl

theorem Prefix.upper_steps (P : Prefix h i) :
    List.Forall₂ (fun (F : Face Site) φ =>
      F.dst.point = F.src.point + displacement h φ ∧
      F.dst.label = F.src.label + h ∧ F.angle = d h)
      (P.strip.upper.map (fun F => F.map P.strip.edge.site)) (bearings h i) := by
  rw [P.upper_eq, bearings, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun _ hj => upperFace_step P.mesh ((List.mem_range.mp hj).trans_le P.le_stop)

end InitialFan

variable {R : ODERootData} {h : ℝ} {K n : ℕ} {b : BlockBounds R}

structure CoreStrip.AtEntry (S : CoreStrip n) (E : b.State h) : Prop where
  valid : S.Valid h
  points_eq : S.edge.points = E.path.P₀
  labels_eq : S.edge.labels = E.path.H₀
  sign : S.edge.ν = E.path.ν
  previous : (S.edge.site S.apex).point = E.previous

namespace CoreStrip.AtEntry

variable {S : CoreStrip n} {E : b.State h} (H : S.AtEntry E)
include H

theorem precedingAngle : S.precedingAngle = E.precedingAngle := by
  rw [CoreStrip.precedingAngle, H.points_eq, H.previous]
  rfl

theorem strict : S.precedingAngle < OrdinaryStep.param R b.z₀ := by
  have he := E.path.oppositeAngle_old E.entry.valid (i := 0) E.entry.nonempty
  rw [OrdinaryPath.points_zero, OrdinaryPath.move_zero, Ends.moving, zero_add] at he
  have hs := E.strict
  rw [he, ← lt_sub_iff_add_lt, sub_sub_cancel] at hs
  rw [H.precedingAngle]
  exact hs

end CoreStrip.AtEntry

theorem FixedBlocks.initial_entry (F : FixedBlocks R h K) :
    (InitialFan.stopped F.mesh).strip.AtEntry (F.state 0 (Nat.zero_le K)) := by
  let P := InitialFan.stopped F.mesh
  exact ⟨P.valid, P.points_eq, P.labels_eq, P.sign, congrArg Site.point P.apex_eq⟩

end DelaunayDirect.LowerGP
