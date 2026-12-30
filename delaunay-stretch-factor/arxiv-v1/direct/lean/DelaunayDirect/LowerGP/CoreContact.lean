module

public import DelaunayDirect.LowerGP.CoreOrdinary

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real

variable {n i : ℕ} {h : ℝ}

namespace CoreStrip

variable (S : CoreStrip n)

def hingeSums : List ℝ :=
  S.hinges.map fun G => (G.before.map S.edge.site).angle + (G.after.map S.edge.site).angle

theorem extend_hingeSums (U : CoreStep S.edge h) :
    (S.extend U).hingeSums = S.hingeSums ++ [S.precedingAngle + (π - U.a)] := by
  simp only [hingeSums, extend, List.map_append, List.map_map, Function.comp_def,
    Hinge.map, U.retain, List.map_cons, List.map_nil, newHinge, active, CoreEdge.face_angle,
    U.face_angle, precedingAngle]

def exchange : CoreStrip n :=
  { S with edge := { S.edge with idx := S.edge.idx.exchange, ν := -S.edge.ν } }

@[simp] theorem exchange_site : S.exchange.edge.site = S.edge.site := rfl

@[simp] theorem exchange_idx : S.exchange.edge.idx = S.edge.idx.exchange := rfl

@[simp] theorem exchange_sign : S.exchange.edge.ν = -S.edge.ν := rfl

@[simp] theorem exchange_apex : S.exchange.apex = S.apex := rfl

@[simp] theorem exchange_faces : S.exchange.faces = S.faces := rfl

@[simp] theorem exchange_hinges : S.exchange.hinges = S.hinges := rfl

@[simp] theorem exchange_points : S.exchange.edge.points = S.edge.points.exchange := rfl

@[simp] theorem exchange_labels : S.exchange.edge.labels = S.edge.labels.exchange := rfl

theorem exchange_active (hν : S.edge.ν = 1 ∨ S.edge.ν = -1) :
    S.exchange.active = S.active := by
  simp only [active, exchange, CoreEdge.face, Ends.upper_exchange _ hν, Ends.lower_exchange _ hν]

theorem exchange_boundary (hν : S.edge.ν = 1 ∨ S.edge.ν = -1) :
    S.exchange.boundary = S.boundary := by
  rw [boundary, S.exchange_active hν]
  rfl

variable {S} in
theorem Valid.exchange (V : S.Valid h) (hν : S.edge.ν = 1 ∨ S.edge.ν = -1) :
    S.exchange.Valid h := by
  have ha := S.exchange_active hν
  have hb := S.exchange_boundary hν
  refine {
    creation := V.creation
    older := V.older
    entries := V.entries
    exits := by rw [ha]; exact V.exits
    vertices := by rw [hb]; exact V.vertices
    upperPath := by rw [ha]; exact V.upperPath
    lowerPath := by rw [ha]; exact V.lowerPath
    partition := by rw [Partition, hb]; exact V.partition
    center := V.center
    bound := ?_
    faces_ok := V.faces_ok
    legal := V.legal
    permanent := V.permanent }
  rw [CoreEdge.LabelBound, exchange_points, exchange_labels, Ends.exchange_A, Ends.exchange_B,
    Ends.exchange_A, Ends.exchange_B, abs_sub_comm, dist_comm]
  exact V.bound

end CoreStrip

variable {R : ODERootData}

namespace ContactFan

variable {B : OrdinaryRun R} (W : OrdinaryPath B)

def forwardFace (j : ℕ) : Face Site :=
  Face.forwardStep (points W j) (labels W j) (points W (j + 1)) (labels W (j + 1)) .B

def bearing (j : ℕ) : ℝ :=
  W.ν * (W.angle B.stop + (π / 2 - arcsin R.s + (2 * j + 1) * d B))

theorem forwardFace_step {ℓ₀ : ℝ} (V : B.Valid ℓ₀) (hi : i < stop W) :
    (forwardFace W i).dst.point =
      (forwardFace W i).src.point + displacement B.h (bearing W i) ∧
    (forwardFace W i).dst.label = (forwardFace W i).src.label + B.h ∧
    (forwardFace W i).angle = d B := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := (W.points B.stop).moving_fan_succ .B (step V) (W.angle B.stop) W.ν
      (angle_lt W V (Nat.succ_le_of_lt hi))
    rw [Side.sign, one_mul] at hp
    exact hp
  · change (labels W (i + 1)).B = (labels W i).B + B.h
    rw [labels_succ]
    rfl
  · simp only [Face.angle, forwardFace, Face.forwardStep, Ends.moving, Ends.fixed, fixed_A]
    exact boundary_angle W V hi

def steps (s : ℝ) (i : ℕ) : List (Face Site) :=
  if W.ν = s then (List.range i).map (forwardFace W) else []

def bearings (s : ℝ) (i : ℕ) : List ℝ :=
  if W.ν = s then (List.range i).map (bearing W) else []

theorem steps_succ (s : ℝ) (i : ℕ) :
    steps W s (i + 1) = steps W s i ++ (if W.ν = s then [forwardFace W i] else []) := by
  by_cases hs : W.ν = s <;> simp [steps, hs, List.range_succ]

theorem steps_spec {ℓ₀ : ℝ} (V : B.Valid ℓ₀) (hi : i ≤ stop W) (s : ℝ) :
    List.Forall₂ (fun (F : Face Site) φ =>
      F.dst.point = F.src.point + displacement B.h φ ∧
      F.dst.label = F.src.label + B.h ∧ F.angle = d B)
      (steps W s i) (bearings W s i) := by
  rw [steps, bearings]
  split
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun _ hj => forwardFace_step W V ((List.mem_range.mp hj).trans_le hi)
  · exact .nil

variable {b : BlockBounds R} {E : b.State h} {S : CoreStrip n} {H : S.AtEntry E}

structure Prefix (Q : OrdinaryPath.Prefix H E.run.stop) (i : ℕ) where
  le_stop : i ≤ stop E.path
  strip : CoreStrip (n + E.run.stop + i)
  valid : strip.Valid h
  retain : ∀ k : Fin (n + E.run.stop), strip.edge.site (k.castAdd i) = Q.strip.edge.site k
  copies : ∀ j (hj : j < i), strip.edge.site ⟨n + E.run.stop + j, Nat.add_lt_add_left hj _⟩ =
    (forwardFace E.path j).dst
  index_A : strip.edge.idx.A = Q.strip.edge.idx.A.castAdd i
  index_B : 0 < i → strip.edge.idx.B.val + 1 = n + E.run.stop + i
  points_eq : strip.edge.points = points E.path i
  labels_eq : strip.edge.labels = labels E.path i
  sign : strip.edge.ν = E.path.ν
  apex_eq : strip.edge.site strip.apex =
    if i = 0 then Q.strip.edge.site Q.strip.apex else (forwardFace E.path (i - 1)).src
  angle_eq : strip.precedingAngle =
    if i = 0 then Q.strip.precedingAngle else fanParam (arcsin R.s) (d E.run) i
  hinges_eq : strip.hingeSums = Q.strip.hingeSums ++
    (List.range i).map fun j => if j = 0 then entryAngleSum E.path else π
  upper_eq : strip.assignedUpper = Q.strip.assignedUpper ++ steps E.path (-1) i
  lower_eq : strip.assignedLower = Face.reversePath (steps E.path 1 i) ++ Q.strip.assignedLower

namespace Prefix

def start (Q : OrdinaryPath.Prefix H E.run.stop) : Prefix Q 0 where
  le_stop := Nat.zero_le _
  strip := Q.strip
  valid := Q.valid
  retain := fun _ => rfl
  copies := fun _ hj => (Nat.not_lt_zero _ hj).elim
  index_A := rfl
  index_B := fun hi => (Nat.lt_irrefl _ hi).elim
  points_eq := Q.points_eq
  labels_eq := Q.labels_eq.trans (labels_zero E.path).symm
  sign := Q.sign
  apex_eq := rfl
  angle_eq := rfl
  hinges_eq := by simp
  upper_eq := by simp [steps]
  lower_eq := by simp [steps, Face.reversePath]

variable {Q : OrdinaryPath.Prefix H E.run.stop} (P : Prefix Q i)

theorem active :
    P.strip.edge.points.Active (length E.run i) (E.path.angle E.run.stop + i * d E.run)
      P.strip.edge.ν := by
  rw [P.points_eq, P.sign]
  exact ContactFan.active E.path E.entry.valid P.le_stop

theorem lower_forward : Face.reversePath P.strip.assignedLower =
    Face.reversePath Q.strip.assignedLower ++ steps E.path 1 i := by
  rw [P.lower_eq, Face.reversePath_append, Face.reversePath_reversePath]

theorem incoming (T : BlockBounds.Transition E.entry) :
    let a := fanParam (arcsin R.s) (d E.run) i
    P.strip.precedingAngle ≤ a ∧
      P.strip.precedingAngle + (π - a) = if i = 0 then entryAngleSum E.path else π := by
  dsimp only
  rw [P.angle_eq]
  split
  · subst i
    rw [fanParam_zero]
    refine ⟨(Q.contact_strict T).le, ?_⟩
    simpa only [CoreStrip.active, CoreEdge.face_angle, CoreStrip.precedingAngle]
      using Q.contact_angle_sum
  · exact ⟨le_rfl, (add_comm ..).trans (sub_add_cancel ..)⟩

def nextStep (hi : i < stop E.path) : CoreStep P.strip.edge h where
  m := .B
  L := length E.run i
  θ := E.path.angle E.run.stop + i * d E.run
  a := fanParam (arcsin R.s) (d E.run) i
  δ := h
  active := P.active
  step := step_of_lt_stop E.path E.entry.valid hi

def extend (T : BlockBounds.Transition E.entry) (hi : i < stop E.path) :
    Prefix Q (i + 1) := by
  let U := P.nextStep hi
  have hp : U.next.points = points E.path (i + 1) := by
    rw [U.next_points, P.points_eq, P.sign, points_succ]
    rfl
  have hl : U.next.labels = labels E.path (i + 1) := by
    rw [U.next_labels, P.labels_eq, labels_succ]
    rfl
  have hb : U.next.LabelBound := by
    rw [CoreEdge.LabelBound, hp, hl]
    exact active_label_le E.path E.entry.valid hi
  have hf : U.forward = forwardFace E.path i := by
    rw [CoreStep.forward, hp, hl, P.points_eq, P.labels_eq]
    rfl
  have hs : P.strip.edge.ν * U.m.sign = E.path.ν := by rw [P.sign]; exact mul_one _
  refine {
    le_stop := hi
    strip := P.strip.extend U
    valid := P.valid.extend U ⟨U.step.h_pos.le, le_rfl⟩ hb (P.incoming T).1
    retain := fun k => (U.site_old (k.castAdd i)).trans (P.retain k)
    copies := ?_
    index_A := congrArg Fin.castSucc P.index_A
    index_B := fun _ => rfl
    points_eq := hp
    labels_eq := hl
    sign := P.sign
    apex_eq := ?_
    angle_eq := ?_
    hinges_eq := ?_
    upper_eq := ?_
    lower_eq := ?_ }
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (U.site_old ⟨_, Nat.add_lt_add_left hj _⟩).trans (P.copies j hj)
    · exact congrArg Face.dst hf
  · rw [P.strip.extend_apex, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
      ← hf, U.forward_src]
  · have hd : turn h U.L U.a = d E.run :=
      (step E.entry.valid).fanTurn (angle_lt E.path E.entry.valid P.le_stop)
    rw [P.strip.extend_angle, hd, ite_eq_right (Nat.succ_ne_zero _), fanParam_succ]
    rfl
  · have he : P.strip.precedingAngle + (π - U.a) =
        if i = 0 then entryAngleSum E.path else π := (P.incoming T).2
    rw [P.strip.extend_hingeSums, he, P.hinges_eq, List.range_succ, List.map_append,
      List.append_assoc]
    rfl
  · rw [(P.strip.extend_assigned U).1, P.upper_eq, hs, hf, steps_succ, List.append_assoc]
  · rw [(P.strip.extend_assigned U).2, P.lower_eq, hs, hf, steps_succ,
      Face.reversePath_append, List.append_assoc]
    split <;> rfl

theorem exchange_entry (F : Prefix Q (stop E.path)) (T : BlockBounds.Transition E.entry) :
    F.strip.exchange.AtEntry (E.exchange T) := by
  refine ⟨F.valid.exchange F.active.sign, ?_, ?_, ?_, ?_⟩
  · rw [CoreStrip.exchange_points, F.points_eq]
    rfl
  · rw [CoreStrip.exchange_labels, F.labels_eq]
    rfl
  · rw [CoreStrip.exchange_sign, F.sign, E.exchange_sign]
  · rw [CoreStrip.exchange_site, CoreStrip.exchange_apex, F.apex_eq,
      ite_eq_right (Nat.ne_of_gt (one_le_stop E.path E.entry.valid))]
    rfl

end Prefix

end ContactFan

variable {b : BlockBounds R} {E : b.State h} {S : CoreStrip n}

def BlockBounds.State.steps (E : b.State h) (s : ℝ) : List (Face Site) :=
  E.path.steps s E.run.stop ++ ContactFan.steps E.path s (ContactFan.stop E.path)

namespace CoreStrip.AtEntry

open ContactFan

variable (H : S.AtEntry E) (T : BlockBounds.Transition E.entry)

def contactPrefix : ∀ i, i ≤ stop E.path → Prefix H.ordinaryExit i
  | 0, _ => Prefix.start H.ordinaryExit
  | i + 1, hi => (contactPrefix i (Nat.le_of_succ_le hi)).extend T hi

@[simp] theorem contactPrefix_zero :
    (H.contactPrefix T 0 (Nat.zero_le _)).strip = H.ordinaryExit.strip := rfl

def contactExit : Prefix H.ordinaryExit (stop E.path) := H.contactPrefix T _ le_rfl

def afterBlock : CoreStrip (n + E.run.stop + stop E.path) := (H.contactExit T).strip.exchange

theorem afterBlock_entry : (H.afterBlock T).AtEntry (E.exchange T) :=
  (H.contactExit T).exchange_entry T

theorem afterBlock_indices :
    (H.afterBlock T).edge.idx.A.val + 1 = n + E.run.stop + stop E.path ∧
    (H.afterBlock T).edge.idx.B = H.ordinaryExit.strip.edge.idx.A.castAdd (stop E.path) ∧
    (H.afterBlock T).active = (H.contactExit T).strip.active := by
  let F := H.contactExit T
  exact ⟨F.index_B (one_le_stop E.path E.entry.valid), F.index_A,
    F.strip.exchange_active F.active.sign⟩

theorem afterBlock_paths :
    (H.afterBlock T).assignedUpper = S.assignedUpper ++ E.steps (-1) ∧
    Face.reversePath (H.afterBlock T).assignedLower =
      Face.reversePath S.assignedLower ++ E.steps 1 := by
  change (H.contactExit T).strip.assignedUpper = _ ∧
    Face.reversePath (H.contactExit T).strip.assignedLower = _
  rw [(H.contactExit T).upper_eq, (H.contactExit T).lower_forward, H.ordinaryExit.upper_eq,
    H.ordinaryExit.lower_forward, List.append_assoc, List.append_assoc]
  exact ⟨rfl, rfl⟩

end CoreStrip.AtEntry

end DelaunayDirect.LowerGP
