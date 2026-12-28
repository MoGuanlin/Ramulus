module

public import DelaunayDirect.LowerGP.CoreBlocks
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

variable {h L : ℝ} {n i : ℕ}

def Face.BoundaryStep (h : ℝ) (G : Face Site) (φ : ℝ) : Prop :=
  G.dst.point = G.src.point + displacement h φ ∧ G.dst.label - G.src.label ∈ Icc 0 h

theorem Face.FullStep.boundary {G : Face Site} {φ : ℝ} (H : G.FullStep h φ) (hh : 0 ≤ h) :
    G.BoundaryStep h φ := by
  refine ⟨H.1, ?_⟩
  rw [H.2, add_sub_cancel_left]
  exact ⟨hh, le_rfl⟩

namespace ClosingFan.Path

variable (W : Path h L)
local notation "J" => count h L
local notation "b" => angle h L
local notation "j" => (J - 1 : ℕ)

def labels (i : ℕ) : Ends ℝ := ⟨W.H₀.A, W.label i⟩

@[simp] theorem labels_zero : W.labels 0 = W.H₀ := by simp [labels]

theorem labels_succ (i : ℕ) :
    W.labels (i + 1) = (W.labels i).advance .B (W.label (i + 1) - W.label i) := by
  simp only [labels, Ends.advance, add_sub_cancel]

def forwardFace (i : ℕ) : Face Site :=
  ⟨W.site i, W.site (i + 1), ⟨W.apex i, if i + 1 < J then W.H₀.A else W.label (i - 1)⟩⟩

theorem forwardFace_of_lt (hi : i + 1 < J) :
    W.forwardFace i = Face.forwardStep (W.points i) (W.labels i)
      (W.points (i + 1)) (W.labels (i + 1)) .B := by
  simp only [forwardFace, site, W.vertex_eq hi, W.vertex_eq (Nat.lt_of_succ_lt hi),
    apex, ite_eq_left hi, Face.forwardStep, Ends.moving, Ends.fixed, W.fixed_A, labels]

theorem forwardFace_last :
    W.forwardFace j = ⟨W.site j, ⟨W.P₀.A, W.H₀.A⟩, W.site (j - 1)⟩ := by
  have hp := (Nat.sub_le j 1).trans_lt W.valid.last_lt
  rw [forwardFace, apex, Nat.sub_add_cancel W.valid.count_pos, W.site_count,
    ite_eq_right (lt_irrefl J), ite_eq_right (lt_irrefl J)]
  simp only [site, W.vertex_eq hp]

def bearing (i : ℕ) : ℝ := W.θ₀ + (π / 2 - b + (2 * i + 1) * d h L)

theorem bearing_last : W.bearing j = W.θ₀ + j * d h L + π / 2 := by
  have he : (↑j + 1) * d h L = b := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel W.valid.count_pos,
      W.valid.count_mul_d]
  rw [bearing]
  linear_combination he

theorem vertex_step (hi : i < J) :
    W.vertex (i + 1) = W.vertex i + displacement h (W.bearing i) := by
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ J from hi) with hn | hn
  · rw [W.vertex_eq hn, W.vertex_eq hi]
    have hv := W.P₀.moving_fan_succ .B W.valid.step W.θ₀ 1 (W.valid.angle_lt hn)
    rw [Side.sign, one_mul, one_mul] at hv
    exact hv
  · have hi' : i = j := (Nat.succ_sub_one i).symm.trans (congrArg (· - 1) hn)
    have hv := (W.active W.valid.last_lt).vector
    rw [W.fixed_A, W.valid.last_length, one_mul] at hv
    rw [hn, W.vertex_count, hi', W.vertex_eq W.valid.last_lt, W.bearing_last,
      add_comm, ← sub_eq_iff_eq_add, hv, displacement, cos_add_pi_div_two, sin_add_pi_div_two]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

def steps (i : ℕ) : List (Face Site) := (List.range i).map W.forwardFace

def bearings (i : ℕ) : List ℝ := (List.range i).map W.bearing

theorem steps_succ (i : ℕ) : W.steps (i + 1) = W.steps i ++ [W.forwardFace i] := by
  simp [steps, List.range_succ]

theorem steps_spec (hi : i ≤ J) :
    List.Forall₂ (fun G φ => G.BoundaryStep h φ ∧ G.angle = d h L) (W.steps i) (W.bearings i) := by
  rw [steps, bearings, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro k hk
  have hk' := (List.mem_range.mp hk).trans_le hi
  exact ⟨⟨W.vertex_step hk', W.label_inc k⟩, (W.boundary hk').2⟩

structure Prefix (S : CoreStrip n) (i : ℕ) where
  lt_count : i < J
  reset : S.precedingAngle < b
  strip : CoreStrip (n + i)
  valid : strip.Valid h
  retain : ∀ k : Fin n, strip.edge.site (k.castAdd i) = S.edge.site k
  copies : ∀ k (hk : k < i), strip.edge.site ⟨n + k, Nat.add_lt_add_left hk _⟩ = W.site (k + 1)
  index_A : strip.edge.idx.A = S.edge.idx.A.castAdd i
  index_B : 0 < i → strip.edge.idx.B.val + 1 = n + i
  points_eq : strip.edge.points = W.points i
  labels_eq : strip.edge.labels = W.labels i
  sign : strip.edge.ν = 1
  apex_eq : 0 < i → strip.edge.site strip.apex = W.site (i - 1)
  angle_eq : strip.precedingAngle = if i = 0 then S.precedingAngle else fanParam b (d h L) i
  hinges_eq : strip.hingeSums = S.hingeSums ++
    (List.range i).map fun k => if k = 0 then S.precedingAngle + (π - b) else π
  upper_eq : strip.assignedUpper = S.assignedUpper
  lower_forward : Face.reversePath strip.assignedLower =
    Face.reversePath S.assignedLower ++ W.steps i

namespace Prefix

def start (S : CoreStrip n) (V : S.Valid h) (hp : S.edge.points = W.P₀)
    (hl : S.edge.labels = W.H₀) (hs : S.edge.ν = 1) (hr : S.precedingAngle < b) :
    W.Prefix S 0 where
  lt_count := W.valid.count_pos
  reset := hr
  strip := S
  valid := V
  retain := fun _ => rfl
  copies := fun _ hk => (Nat.not_lt_zero _ hk).elim
  index_A := rfl
  index_B := fun hi => (Nat.lt_irrefl _ hi).elim
  points_eq := hp
  labels_eq := hl.trans W.labels_zero.symm
  sign := hs
  apex_eq := fun hi => (Nat.lt_irrefl _ hi).elim
  angle_eq := rfl
  hinges_eq := by simp
  upper_eq := rfl
  lower_forward := (List.append_nil _).symm

variable {W} {S : CoreStrip n} (P : W.Prefix S i)

theorem active_indices :
    P.strip.active.src = S.edge.idx.A.castAdd i ∧
    (0 < i → P.strip.active.dst.val + 1 = n + i) := by
  simp only [CoreStrip.active, CoreEdge.face, Ends.upper, Ends.lower, P.sign, ite_true]
  exact ⟨P.index_A, P.index_B⟩

theorem active_sites :
    P.strip.edge.site P.strip.active.src = ⟨W.P₀.A, W.H₀.A⟩ ∧
    P.strip.edge.site P.strip.active.dst = W.site i := by
  simp only [CoreStrip.active, CoreEdge.face, Ends.upper, Ends.lower, P.sign, ite_true]
  change Site.mk P.strip.edge.points.A P.strip.edge.labels.A = _ ∧
    Site.mk P.strip.edge.points.B P.strip.edge.labels.B = _
  rw [P.points_eq, P.labels_eq, W.fixed_A, site, W.vertex_eq P.lt_count]
  exact ⟨rfl, rfl⟩

theorem incoming :
    let a := fanParam b (d h L) i
    P.strip.precedingAngle ≤ a ∧ P.strip.precedingAngle + (π - a) =
      if i = 0 then S.precedingAngle + (π - b) else π := by
  dsimp only
  rw [P.angle_eq]
  split
  · subst i
    rw [fanParam_zero]
    exact ⟨P.reset.le, rfl⟩
  · exact ⟨le_rfl, (add_comm ..).trans (sub_add_cancel ..)⟩

def nextStep (hi : i + 1 < J) : CoreStep P.strip.edge h where
  m := .B
  L := length h L i
  θ := W.θ₀ + i * d h L
  a := fanParam b (d h L) i
  δ := W.label (i + 1) - W.label i
  active := by rw [P.points_eq, P.sign]; exact W.active P.lt_count
  step := (W.valid.step_iff P.lt_count).mpr hi

def extend (hi : i + 1 < J) : W.Prefix S (i + 1) := by
  let T := P.nextStep hi
  have hp : T.next.points = W.points (i + 1) := by
    rw [T.next_points, P.points_eq, P.sign, W.points_succ]
    rfl
  have hl : T.next.labels = W.labels (i + 1) := by
    rw [T.next_labels, P.labels_eq, W.labels_succ]
    rfl
  have hb : T.next.LabelBound := by
    rw [CoreEdge.LabelBound, hp, hl, W.fixed_A]
    exact W.active_label_le hi
  have hf : T.forward = W.forwardFace i := by
    rw [CoreStep.forward, hp, hl, P.points_eq, P.labels_eq, W.forwardFace_of_lt hi]
    rfl
  have hs : P.strip.edge.ν * T.m.sign = 1 := by rw [P.sign, one_mul]; rfl
  refine {
    lt_count := hi
    reset := P.reset
    strip := P.strip.extend T
    valid := P.valid.extend T (W.label_inc i) hb P.incoming.1
    retain := fun k => (T.site_old (k.castAdd i)).trans (P.retain k)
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
    lower_forward := ?_ }
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact (T.site_old ⟨_, Nat.add_lt_add_left hk _⟩).trans (P.copies k hk)
    · exact congrArg Face.dst hf
  · intro _
    rw [P.strip.extend_apex, Nat.succ_sub_one, ← T.forward_src, hf]
    rfl
  · have hd : turn h T.L T.a = d h L := W.valid.step.fanTurn (W.valid.angle_lt P.lt_count)
    rw [P.strip.extend_angle, hd, ite_eq_right (Nat.succ_ne_zero _), fanParam_succ]
    rfl
  · have he : P.strip.precedingAngle + (π - T.a) =
        if i = 0 then S.precedingAngle + (π - b) else π := P.incoming.2
    rw [P.strip.extend_hingeSums, he, P.hinges_eq, List.range_succ, List.map_append,
      List.append_assoc]
    rfl
  · rw [(P.strip.extend_assigned T).1, hs, ite_eq_right (by norm_num : (1 : ℝ) ≠ -1),
      List.append_nil, P.upper_eq]
  · rw [(P.strip.extend_assigned T).2, hs, ite_eq_left (rfl : (1 : ℝ) = 1), hf,
      Face.reversePath_append, P.lower_forward, W.steps_succ, List.append_assoc]
    rfl

variable (Q : W.Prefix S (count h L - 1))

theorem last_forward :
    (Q.strip.active.map Q.strip.edge.site).flip = W.forwardFace j := by
  have hj : 0 < j := Nat.sub_pos_of_lt W.valid.two_le_count
  change Face.mk (Q.strip.edge.site Q.strip.active.dst) (Q.strip.edge.site Q.strip.active.src)
    (Q.strip.edge.site Q.strip.apex) = _
  rw [Q.active_sites.1, Q.active_sites.2, Q.apex_eq hj, W.forwardFace_last]

theorem last_angle : (Q.strip.active.map Q.strip.edge.site).angle = d h L := by
  have hj : 0 < j := Nat.sub_pos_of_lt W.valid.two_le_count
  rw [CoreStrip.active, CoreEdge.face_angle]
  change Q.strip.precedingAngle = _
  rw [Q.angle_eq, ite_eq_right hj.ne', W.valid.last_param]

theorem last_permanent : (Q.strip.active.map Q.strip.edge.site).Permanent h := by
  refine ⟨Q.strip.edge.ordered_bound Q.valid.bound, ?_, Q.last_angle.symm ▸ W.valid.d_mem⟩
  rw [Face.map, Q.active_sites.1, Q.active_sites.2, site, W.vertex_eq W.valid.last_lt]
  exact W.last_dist

end Prefix

end ClosingFan.Path

namespace CoreStrip

variable (S : CoreStrip n)

def rightBoundary : List (Face (Fin n)) := S.upper ++ S.active :: S.lower

theorem boundary_eq : S.boundary = S.rightBoundary ++ [S.central] := by
  simp only [boundary, rightBoundary, List.append_assoc, List.cons_append]

def forwardLower : List (Face Site) :=
  Face.reversePath (S.active.map S.edge.site :: S.assignedLower)

theorem forwardLower_eq : S.forwardLower =
    Face.reversePath S.assignedLower ++ [(S.active.map S.edge.site).flip] := by
  rw [forwardLower, Face.reversePath, List.reverse_cons, List.map_append]
  rfl

variable {S}

theorem Valid.rightBoundary_walk (V : S.Valid h) :
    Face.Walk S.central.dst S.rightBoundary S.central.src :=
  V.upperPath.append (.cons S.active V.lowerPath)

theorem Valid.rightBoundary_permanent (V : S.Valid h) (ha : (S.active.map S.edge.site).Permanent h) :
    ∀ G ∈ S.rightBoundary, (G.map S.edge.site).Permanent h := by
  obtain ⟨hu, hl⟩ := List.forall_mem_append.mp V.permanent
  exact List.forall_mem_append.mpr ⟨hu, List.forall_mem_cons.mpr ⟨ha, hl⟩⟩

end CoreStrip

namespace FixedBlocks

variable {R : ODERootData} {K : ℕ} (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))
    (hr : F.last.precedingAngle < F.closingAngle)

local notation "N" => F.vertexCount K le_rfl
local notation "J" => F.closingCount

def closingPrefix : ∀ i, i < J → (F.closingPath he V).Prefix F.beforeClosing i
  | 0, _ => ClosingFan.Path.Prefix.start (F.closingPath he V) F.beforeClosing
      F.beforeClosing_entry.valid F.beforeClosing_entry.points_eq F.beforeClosing_entry.labels_eq
      (F.beforeClosing_sign he) (F.beforeClosing_entry.precedingAngle.trans_lt hr)
  | i + 1, hi => (closingPrefix i (Nat.lt_of_succ_lt hi)).extend hi

@[simp] theorem closingPrefix_zero :
    (F.closingPrefix he V hr 0 V.count_pos).strip = F.beforeClosing := rfl

def closingExit : (F.closingPath he V).Prefix F.beforeClosing (J - 1) :=
  F.closingPrefix he V hr _ V.last_lt

def rightHalf : CoreStrip (N + (J - 1)) := (F.closingExit he V hr).strip

theorem rightHalf_valid : (F.rightHalf he V hr).Valid h :=
  (F.closingExit he V hr).valid

theorem rightHalf_permanent :
    let U := F.rightHalf he V hr
    ∀ G ∈ U.rightBoundary, (G.map U.edge.site).Permanent h :=
  (F.rightHalf_valid he V hr).rightBoundary_permanent (F.closingExit he V hr).last_permanent

theorem rightHalf_terminal :
    let U := F.rightHalf he V hr
    U.active.src = F.beforeClosing.edge.idx.A.castAdd (J - 1) ∧
    U.active.dst.val + 1 = N + (J - 1) ∧ U.edge.site U.active.src = F.rightTerminal := by
  let Q := F.closingExit he V hr
  exact ⟨Q.active_indices.1, Q.active_indices.2 (Nat.sub_pos_of_lt V.two_le_count),
    Q.active_sites.1⟩

theorem rightHalf_paths :
    (F.rightHalf he V hr).assignedUpper =
      (List.range (InitialFan.stop h)).map (InitialFan.upperFace h) ++ F.blockSteps (-1) K le_rfl ∧
    (F.rightHalf he V hr).forwardLower = F.blockSteps 1 K le_rfl ++ (F.closingPath he V).steps J := by
  let Q := F.closingExit he V hr
  have hl : Face.reversePath F.beforeClosing.assignedLower = F.blockSteps 1 K le_rfl :=
    (F.coreStage_paths le_rfl).2
  refine ⟨Q.upper_eq.trans (F.coreStage_paths le_rfl).1, ?_⟩
  change Q.strip.forwardLower = _
  have hf : (Q.strip.active.map Q.strip.edge.site).flip =
      (F.closingPath he V).forwardFace (J - 1) := Q.last_forward
  rw [CoreStrip.forwardLower_eq, Q.lower_forward, hl, hf, List.append_assoc,
    ← (F.closingPath he V).steps_succ, Nat.sub_add_cancel (show 0 < J from V.count_pos)]

theorem rightHalf_steps :
    List.Forall₂ (Face.FullStep h) (F.rightHalf he V hr).assignedUpper
      (InitialFan.bearings h (InitialFan.stop h) ++ F.blockBearings (-1) K le_rfl) ∧
    List.Forall₂ (Face.BoundaryStep h) (F.rightHalf he V hr).forwardLower
      (F.blockBearings 1 K le_rfl ++ (F.closingPath he V).bearings J) := by
  refine ⟨?_, ?_⟩
  · change List.Forall₂ _ (F.closingExit he V hr).strip.assignedUpper _
    rw [(F.closingExit he V hr).upper_eq]
    exact (F.coreStage_steps le_rfl).1
  · rw [(F.rightHalf_paths he V hr).2]
    exact List.rel_append ((F.blockSteps_spec 1 le_rfl).imp fun _ _ H => H.boundary F.mesh.1.le)
      (((F.closingPath he V).steps_spec le_rfl).imp fun _ _ H => H.1)

end FixedBlocks

end DelaunayDirect.LowerGP
