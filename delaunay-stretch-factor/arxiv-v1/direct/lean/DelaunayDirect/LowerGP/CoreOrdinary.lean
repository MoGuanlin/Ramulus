module

public import DelaunayDirect.LowerGP.CoreInitial
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real OrdinaryStep

namespace Face

variable {α : Type*}

def flip (F : Face α) : Face α := ⟨F.dst, F.src, F.apex⟩

def reversePath (fs : List (Face α)) : List (Face α) := fs.reverse.map flip

theorem reversePath_append (fs gs : List (Face α)) :
    reversePath (fs ++ gs) = reversePath gs ++ reversePath fs := by
  rw [reversePath, List.reverse_append, List.map_append]
  rfl

@[simp] theorem reversePath_reversePath (fs : List (Face α)) :
    reversePath (reversePath fs) = fs := by
  simp only [reversePath, ← List.map_reverse, List.reverse_reverse, List.map_map]
  exact List.map_id _

def forwardStep (P : Ends Point) (H : Ends ℝ) (P' : Ends Point) (H' : Ends ℝ)
    (m : Side) : Face Site :=
  ⟨⟨P.moving m, H.moving m⟩, ⟨P'.moving m, H'.moving m⟩, ⟨P.fixed m, H.fixed m⟩⟩

end Face

variable {n i : ℕ} {h : ℝ}

theorem CoreEdge.label_fixed (C : CoreEdge n) (m : Side) :
    (C.site (C.idx.fixed m)).label = C.labels.fixed m := by cases m <;> rfl

namespace CoreStep

variable {C : CoreEdge n} (T : CoreStep C h)

def forward : Face Site :=
  Face.forwardStep C.points C.labels T.next.points T.next.labels T.m

theorem forward_src : T.forward.src = C.site (C.idx.moving T.m) := by
  simp only [forward, Face.forwardStep, ← C.point_moving, ← C.label_moving]

theorem boundary_assigned :
    T.boundary.map T.next.site =
      if C.ν * T.m.sign = -1 then T.forward else T.forward.flip := by
  unfold boundary
  split <;> simp only [Face.map, T.site_old, ← T.next_moving, forward, Face.forwardStep,
    Face.flip, ← C.point_moving, ← C.label_moving, ← C.point_fixed, ← C.label_fixed,
    ← T.next.point_moving, ← T.next.label_moving]

end CoreStep

namespace CoreStrip

variable (S : CoreStrip n)

def assignedUpper : List (Face Site) := S.upper.map (fun F => F.map S.edge.site)

def assignedLower : List (Face Site) := S.lower.map (fun F => F.map S.edge.site)

theorem extend_assigned (T : CoreStep S.edge h) :
    (S.extend T).assignedUpper = S.assignedUpper ++
      (if S.edge.ν * T.m.sign = -1 then [T.forward] else []) ∧
    (S.extend T).assignedLower =
      (if S.edge.ν * T.m.sign = 1 then [T.forward.flip] else []) ++ S.assignedLower := by
  rcases T.incidence with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
    norm_num [assignedUpper, assignedLower, extend, Function.comp_def, T.boundary_assigned, hs]

end CoreStrip

variable {R : ODERootData}

namespace OrdinaryPath

variable {B : OrdinaryRun R} (W : OrdinaryPath B)

def forwardFace (j : ℕ) : Face Site :=
  Face.forwardStep (W.points j) (W.labels j) (W.points (j + 1)) (W.labels (j + 1)) (W.move j)

def indices (s : ℝ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun j => W.ν * (W.move j).sign = s

theorem mem_indices {s : ℝ} {j : ℕ} :
    j ∈ W.indices s i ↔ j < i ∧ W.ν * (W.move j).sign = s := by
  simp [indices]

def steps (s : ℝ) (i : ℕ) : List (Face Site) := (W.indices s i).map W.forwardFace

theorem steps_succ (s : ℝ) (i : ℕ) :
    W.steps s (i + 1) = W.steps s i ++
      (if W.ν * (W.move i).sign = s then [W.forwardFace i] else []) := by
  by_cases hs : W.ν * (W.move i).sign = s <;> simp [steps, indices, List.range_succ, hs]

theorem steps_spec {ℓ₀ : ℝ} (V : B.Valid ℓ₀) (hi : i ≤ B.stop) (s : ℝ) :
    List.Forall₂ (fun (F : Face Site) j =>
      F.dst.point = F.src.point + displacement B.h (W.bearing j) ∧
      F.dst.label = F.src.label + B.h ∧
      F.angle = turn B.h (B.length j) (param R (B.phase j)))
      (W.steps s i) (W.indices s i) := by
  rw [steps, List.forall₂_map_left_iff, List.forall₂_same]
  intro j hj
  exact ⟨W.moving_point j, W.moving_label j, W.boundary_angle V
    ((W.mem_indices.mp hj).1.trans_le hi)⟩

end OrdinaryPath

variable {b : BlockBounds R} {E : b.State h} {S : CoreStrip n}

abbrev BlockBounds.State.run (E : b.State h) : OrdinaryRun R := b.run h E.L

namespace OrdinaryPath

structure Prefix (H : S.AtEntry E) (i : ℕ) where
  le_stop : i ≤ E.run.stop
  strip : CoreStrip (n + i)
  valid : strip.Valid h
  retain : ∀ k : Fin n, strip.edge.site (k.castAdd i) = S.edge.site k
  points_eq : strip.edge.points = E.path.points i
  labels_eq : strip.edge.labels = E.path.labels i
  sign : strip.edge.ν = E.path.ν
  apex_eq : strip.edge.site strip.apex =
    if i = 0 then S.edge.site S.apex else (E.path.forwardFace (i - 1)).src
  strict : strip.precedingAngle < param R (E.run.phase i)
  hinges_strict : ∀ G ∈ strip.hinges.drop S.hinges.length,
    (G.before.map strip.edge.site).angle + (G.after.map strip.edge.site).angle < π
  upper_eq : strip.assignedUpper = S.assignedUpper ++ E.path.steps (-1) i
  lower_eq : strip.assignedLower = Face.reversePath (E.path.steps 1 i) ++ S.assignedLower

namespace Prefix

def start (H : S.AtEntry E) : Prefix H 0 where
  le_stop := Nat.zero_le _
  strip := S
  valid := H.valid
  retain := fun _ => rfl
  points_eq := H.points_eq
  labels_eq := H.labels_eq
  sign := H.sign
  apex_eq := rfl
  strict := H.strict
  hinges_strict := by simp
  upper_eq := (List.append_nil _).symm
  lower_eq := rfl

variable {H : S.AtEntry E} (P : Prefix H i)

theorem active : P.strip.edge.points.Active (E.run.length i) (E.path.angle i) P.strip.edge.ν := by
  rw [P.points_eq, P.sign]
  exact E.path.active E.entry.valid P.le_stop

theorem hinges_length : P.strip.hinges.length = S.hinges.length + i := by
  obtain ⟨hf, hg, _⟩ := H.valid.counts
  obtain ⟨hf', hg', _⟩ := P.valid.counts
  omega

theorem lower_forward : Face.reversePath P.strip.assignedLower =
    Face.reversePath S.assignedLower ++ E.path.steps 1 i := by
  rw [P.lower_eq, Face.reversePath_append, Face.reversePath_reversePath]

theorem previous :
    (P.strip.edge.site P.strip.apex).point =
      if i = 0 then E.previous else (E.path.points (i - 1)).moving (E.path.move (i - 1)) := by
  rw [P.apex_eq]
  split
  · exact H.previous
  · rfl

def nextStep (hi : i < E.run.stop) : CoreStep P.strip.edge h where
  m := E.path.move i
  L := E.run.length i
  θ := E.path.angle i
  a := param R (E.run.phase i)
  δ := h
  active := P.active
  step := (E.entry.valid.ordinaryStep hi.le).step

def extend (hi : i < E.run.stop) : Prefix H (i + 1) := by
  let T := P.nextStep hi
  have hp : T.next.points = E.path.points (i + 1) := by
    rw [T.next_points, P.points_eq, P.sign, points_succ]
    rfl
  have hl : T.next.labels = E.path.labels (i + 1) := by
    rw [T.next_labels, P.labels_eq, labels_succ]
    rfl
  have hb : T.next.LabelBound := by
    rw [CoreEdge.LabelBound, hp, hl]
    exact E.path.active_label_le E.entry.valid hi
  have hm : T.m = E.path.move i := rfl
  have hf : T.forward = E.path.forwardFace i := by
    rw [CoreStep.forward, hp, hl, P.points_eq, P.labels_eq, hm]
    rfl
  refine {
    le_stop := hi
    strip := P.strip.extend T
    valid := P.valid.extend T ⟨T.step.h_pos.le, le_rfl⟩ hb P.strict.le
    retain := fun k => (T.site_old (k.castAdd i)).trans (P.retain k)
    points_eq := hp
    labels_eq := hl
    sign := P.sign
    apex_eq := ?_
    strict := ?_
    hinges_strict := ?_
    upper_eq := ?_
    lower_eq := ?_ }
  · rw [P.strip.extend_apex, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
      ← hf, T.forward_src]
  · rw [P.strip.extend_angle]
    exact (E.entry.valid.param_succ_mem hi).1
  · have hlen : S.hinges.length ≤ (P.strip.hinges.map (fun G => G.map Fin.castSucc)).length := by
      rw [List.length_map, P.hinges_length]
      exact Nat.le_add_right _ _
    simp only [CoreStrip.extend, List.drop_append_of_le_length hlen, ← List.map_drop,
      List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
    refine ⟨fun G hG => ?_, (T.hinge_strict_iff P.strip.apex).mpr P.strict⟩
    simp only [Hinge.map, T.retain]
    exact P.hinges_strict G hG
  · rw [(P.strip.extend_assigned T).1, P.upper_eq, P.sign, hm, hf, steps_succ, List.append_assoc]
  · rw [(P.strip.extend_assigned T).2, P.lower_eq, P.sign, hm, hf, steps_succ,
      Face.reversePath_append, List.append_assoc]
    split <;> rfl

variable (Q : Prefix H E.run.stop)

theorem contact_angle_sum :
    (Q.strip.active.map Q.strip.edge.site).angle + (π - arcsin R.s) =
      ContactFan.entryAngleSum E.path := by
  have ha : (E.path.points E.run.stop).oppositeAngle (ContactFan.points E.path 1).B =
      π - arcsin R.s := by
    rw [ContactFan.points_one E.path E.entry.valid]
    exact (E.path.active E.entry.valid le_rfl).oppositeAngle_old (ContactFan.step E.entry.valid) .B
  rw [CoreStrip.active, CoreEdge.face_angle, Q.points_eq, Q.previous,
    ite_eq_right (Nat.ne_of_gt E.entry.nonempty), ← ha]
  rfl

theorem contact_strict (T : BlockBounds.Transition E.entry) :
    Q.strip.precedingAngle < arcsin R.s := by
  have hc := Q.contact_angle_sum.trans_lt T.contact_strict
  rw [CoreStrip.active, CoreEdge.face_angle, ← lt_sub_iff_add_lt, sub_sub_cancel] at hc
  exact hc

end Prefix

end OrdinaryPath

namespace CoreStrip.AtEntry

variable (H : S.AtEntry E)

def ordinaryPrefix : ∀ i, i ≤ E.run.stop → OrdinaryPath.Prefix H i
  | 0, _ => OrdinaryPath.Prefix.start H
  | i + 1, hi => (ordinaryPrefix i (Nat.le_of_succ_le hi)).extend hi

@[simp] theorem ordinaryPrefix_zero :
    (H.ordinaryPrefix 0 (Nat.zero_le _)).strip = S := rfl

def ordinaryExit : OrdinaryPath.Prefix H E.run.stop := H.ordinaryPrefix _ le_rfl

end CoreStrip.AtEntry

end DelaunayDirect.LowerGP
