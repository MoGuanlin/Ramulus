module

public import DelaunayDirect.LowerGP.CoreStep
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Multiset.Bind

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

namespace Face

variable {α β : Type*}

inductive Walk : α → List (Face α) → α → Prop
  | nil (u) : Walk u [] u
  | cons (F : Face α) {fs v} : Walk F.dst fs v → Walk F.src (F :: fs) v

variable {u v w : α} {fs gs : List (Face α)}

theorem Walk.single (F : Face α) : Walk F.src [F] F.dst := .cons F (.nil _)

theorem Walk.append (p : Walk u fs v) (q : Walk v gs w) : Walk u (fs ++ gs) w := by
  induction p with
  | nil => exact q
  | cons F _ ih => exact .cons F (ih q)

theorem Walk.map (p : Walk u fs v) (f : α → β) :
    Walk (f u) (fs.map (fun F => F.map f)) (f v) := by
  induction p with
  | nil => exact .nil _
  | cons F _ ih => exact .cons (F.map f) ih

def sides (F : Face α) : Multiset (Face α) := {F} + {F.rot} + {F.rot.rot}

def Exits (F G : Face α) : Prop := F.rot = G ∨ F.rot.rot = G

theorem Exits.map {F G : Face α} (e : F.Exits G) (f : α → β) :
    (F.map f).Exits (G.map f) := by
  rcases e with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

def Permanent (F : Face Site) (h : ℝ) : Prop :=
  F.BaseBound ∧ dist F.src.point F.dst.point = h ∧ F.angle ∈ Ioo 0 (π / 2)

end Face

structure Hinge (α : Type*) where
  before : Face α
  after : Face α

namespace Hinge

variable {α β : Type*} (H : Hinge α)

def map (f : α → β) : Hinge β := ⟨H.before.map f, H.after.map f⟩

def sides : Multiset (Face α) := {H.before} + {H.after}

def Legal (s : α → Site) : Prop :=
  H.after.edge = H.before.edge.swap ∧
    (H.before.map s).angle + (H.after.map s).angle ≤ π

end Hinge

structure CoreStrip (n : ℕ) where
  edge : CoreEdge n
  apex : Fin n
  central : Face (Fin n)
  faces : List (Face (Fin n))
  hinges : List (Hinge (Fin n))
  upper : List (Face (Fin n))
  lower : List (Face (Fin n))

namespace CoreStrip

variable {n : ℕ} {h : ℝ} (S : CoreStrip n)

def active : Face (Fin n) := S.edge.face S.apex

def boundary : List (Face (Fin n)) := S.upper ++ S.active :: (S.lower ++ [S.central])

def precedingAngle : ℝ := S.edge.points.oppositeAngle (S.edge.site S.apex).point

def Partition : Prop :=
  (S.faces : Multiset (Face (Fin n))).bind Face.sides =
    ↑S.boundary + (S.hinges : Multiset (Hinge (Fin n))).bind Hinge.sides

structure Valid (h : ℝ) : Prop where
  creation : S.central.dst :: S.central.src :: S.faces.map Face.apex = List.finRange n
  older : ∀ F ∈ S.faces, F.src < F.apex ∧ F.dst < F.apex
  entries : S.central :: S.hinges.map Hinge.after = S.faces
  exits : List.Forall₂ Face.Exits S.faces (S.hinges.map Hinge.before ++ [S.active])
  vertices : (S.boundary.map Face.src).Perm (List.finRange n)
  upperPath : Face.Walk S.central.dst S.upper S.active.src
  lowerPath : Face.Walk S.active.dst S.lower S.central.src
  partition : S.Partition
  center : S.central.map S.edge.site =
    ⟨⟨Ends.initial.B, 0⟩, ⟨Ends.initial.A, 0⟩, ⟨(InitialFan.points h 1).A, h⟩⟩
  bound : S.edge.LabelBound
  faces_ok : ∀ F ∈ S.faces, (F.map S.edge.site).Clockwise ∧ (F.map S.edge.site).Bounded
  legal : ∀ H ∈ S.hinges, H.Legal S.edge.site
  permanent : ∀ F ∈ S.upper ++ S.lower, (F.map S.edge.site).Permanent h

namespace Valid

variable {S} (V : S.Valid h)
include V

theorem counts :
    S.faces.length + 2 = n ∧ S.hinges.length + 1 = S.faces.length ∧
    S.boundary.length = n ∧ S.upper.length + S.lower.length = S.faces.length := by
  have hf := congrArg List.length V.creation
  have hh := congrArg List.length V.entries
  have hb := V.vertices.length_eq
  simp only [List.length_cons, List.length_map, List.length_finRange] at hf hh hb
  refine ⟨hf, hh, hb, ?_⟩
  simp only [boundary, List.length_append, List.length_cons, List.length_nil] at hb
  omega

end Valid

def origin : CoreEdge 2 where
  site := ![⟨Ends.initial.A, 0⟩, ⟨Ends.initial.B, 0⟩]
  idx := ⟨0, 1⟩
  ν := 1

section First

variable (hh : h ∈ Ioc 0 (1 / 2))

def firstStep : CoreStep origin h :=
  ⟨.A, 2, 0, π / 2, h, Ends.active_initial, InitialFan.step hh⟩

def first : CoreStrip 3 where
  edge := (firstStep hh).next
  apex := (origin.idx.moving .A).castSucc
  central := (firstStep hh).face
  faces := [(firstStep hh).face]
  hinges := []
  upper := [(firstStep hh).boundary]
  lower := []

theorem first_points : (first hh).edge.points = InitialFan.points h 1 := by
  rw [first, (firstStep hh).next_points, InitialFan.points, Ends.fan_succ,
    (InitialFan.step hh).fanLength_zero, fanParam_zero]
  simp only [Ends.fan_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rfl

theorem first_labels : (first hh).edge.labels = InitialFan.labels h 1 := by
  rw [first, (firstStep hh).next_labels, InitialFan.labels_succ, InitialFan.labels_zero]
  rfl

private theorem first_incidence :
    (firstStep hh).face.rot = (firstStep hh).boundary ∧
    (firstStep hh).face.rot.rot = (first hh).active := by
  rcases (firstStep hh).incidence with ⟨_, e₁, e₂⟩ | ⟨hs, _⟩
  · exact ⟨e₁, e₂⟩
  · norm_num [origin, firstStep, Side.sign] at hs

theorem first_valid : (first hh).Valid h := by
  let T := firstStep hh
  have h₀ : origin.LabelBound := by
    change |(0 : ℝ) - 0| ≤ dist Ends.initial.A Ends.initial.B
    rw [sub_self, abs_zero]
    exact dist_nonneg
  have h₁ : (first hh).edge.LabelBound := by
    rw [CoreEdge.LabelBound, first_labels, first_points]
    exact InitialFan.active_label_le hh (InitialFan.one_le_stop hh)
  have hδ : T.δ ∈ Icc 0 h := ⟨hh.1.le, le_rfl⟩
  obtain ⟨hu, ha⟩ := first_incidence hh
  have he : T.face = ⟨1, 0, 2⟩ := by
    simp [CoreStep.face, origin, Ends.lower, Ends.upper]
  refine {
    creation := ?_
    older := ?_
    entries := rfl
    exits := .cons (.inr ha) .nil
    vertices := ?_
    upperPath := ?_
    lowerPath := ?_
    partition := ?_
    center := ?_
    bound := h₁
    faces_ok := ?_
    legal := by simp [first]
    permanent := ?_ }
  · change T.face.dst :: T.face.src :: [T.face.apex] = _
    rw [he]
    rfl
  · simp only [first, List.forall_mem_singleton]
    exact ⟨Fin.castSucc_lt_last _, Fin.castSucc_lt_last _⟩
  · rw [boundary, ← ha]
    change [T.boundary.src, T.face.rot.rot.src, T.face.src].Perm _
    rw [← hu, he]
    exact .cons _ (.swap ..)
  · rw [← ha]
    change Face.Walk T.face.dst [T.boundary] T.face.rot.rot.src
    rw [← hu]
    exact .single T.face.rot
  · rw [← ha]
    exact .nil _
  · rw [Partition, boundary, ← ha]
    simp only [first, ← hu, Multiset.coe_nil, Multiset.zero_bind, add_zero,
      Multiset.coe_singleton, Multiset.singleton_bind, Face.sides, ← Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [T.face])
      (l₂ := [T.face.rot, T.face.rot.rot]))
  · have hp : T.fresh.point = (InitialFan.points h 1).A := by
      rw [← first_points]
      exact (congrArg Site.point T.site_last).symm
    change T.face.map T.next.site = _
    simp only [Face.map, CoreStep.face, T.site_old, T.site_last]
    simp [origin, Ends.lower, Ends.upper, T, firstStep, CoreStep.fresh, CoreEdge.labels,
      Ends.moving] at hp ⊢
    exact hp
  · simp only [first, List.forall_mem_singleton]
    exact ⟨T.clockwise, T.bounded h₀ h₁ hδ⟩
  · simp only [first, List.append_nil, List.forall_mem_singleton]
    exact ⟨T.boundary_bound hδ, T.boundary_dist, T.boundary_acute⟩

end First

variable (T : CoreStep S.edge h)

def newHinge : Hinge (Fin (n + 1)) := ⟨S.active.map Fin.castSucc, T.face⟩

theorem newHinge_legal_iff : (S.newHinge T).Legal T.next.site ↔ S.precedingAngle ≤ T.a :=
  (and_iff_right (T.reverse_edge S.apex)).trans (T.hinge_legal_iff S.apex)

def extend : CoreStrip (n + 1) where
  edge := T.next
  apex := (S.edge.idx.moving T.m).castSucc
  central := S.central.map Fin.castSucc
  faces := S.faces.map (fun F => F.map Fin.castSucc) ++ [T.face]
  hinges := S.hinges.map (fun H => H.map Fin.castSucc) ++ [S.newHinge T]
  upper :=
    let us := S.upper.map (fun F => F.map Fin.castSucc)
    if S.edge.ν * T.m.sign = -1 then us ++ [T.boundary] else us
  lower :=
    let ls := S.lower.map (fun F => F.map Fin.castSucc)
    if S.edge.ν * T.m.sign = -1 then ls else T.boundary :: ls

theorem extend_active : (S.extend T).active = T.outgoing := rfl

theorem extend_apex : (S.extend T).edge.site (S.extend T).apex =
    S.edge.site (S.edge.idx.moving T.m) := T.site_old _

theorem extend_angle : (S.extend T).precedingAngle = T.a - turn h T.L T.a := by
  rw [precedingAngle, ← CoreEdge.face_angle]
  exact T.outgoing_angle

theorem extend_permanent :
    (S.extend T).upper ++ (S.extend T).lower =
      S.upper.map (fun F => F.map Fin.castSucc) ++
        T.boundary :: S.lower.map (fun F => F.map Fin.castSucc) := by
  by_cases hs : S.edge.ν * T.m.sign = -1 <;> simp [extend, hs]

theorem extend_boundary :
    (S.extend T).boundary = S.upper.map (fun F => F.map Fin.castSucc) ++
      T.face.rot :: T.face.rot.rot ::
        (S.lower ++ [S.central]).map (fun F => F.map Fin.castSucc) := by
  rw [boundary, extend_active]
  rcases T.incidence with ⟨hs, e, f⟩ | ⟨hs, e, f⟩ <;>
    norm_num [extend, hs, ← e, ← f]

variable {S} in
theorem Partition.map {α : Type*} (P : S.Partition) (g : Fin n → α) :
    (S.faces.map (fun F => F.map g) : Multiset (Face α)).bind Face.sides =
      ↑(S.boundary.map (fun F => F.map g)) +
        (S.hinges.map (fun H => H.map g) : Multiset (Hinge α)).bind Hinge.sides := by
  unfold Partition at P
  have he := congrArg (Multiset.map (fun F => F.map g)) P
  simp only [← Multiset.map_coe, Multiset.bind_map, Multiset.map_bind, Face.sides,
    Hinge.sides, Hinge.map, Multiset.map_add, Multiset.map_singleton, Face.map_rot] at he ⊢
  exact he

theorem extend_partition (P : S.Partition) : (S.extend T).Partition := by
  rw [Partition, S.extend_boundary T]
  simp only [extend, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.add_bind,
    Multiset.singleton_bind, P.map Fin.castSucc]
  simp only [boundary, List.map_append, List.map_cons, ← Multiset.coe_add,
    ← Multiset.cons_coe, ← Multiset.singleton_add, Face.sides, Hinge.sides, newHinge]
  ac_rfl

namespace Valid

variable {S} (V : S.Valid h) (T : CoreStep S.edge h)
include V

theorem extend_entries :
    (S.extend T).central :: (S.extend T).hinges.map Hinge.after = (S.extend T).faces := by
  have he := congrArg (fun fs => fs.map (fun F => F.map Fin.castSucc) ++ [T.face]) V.entries
  simpa only [extend, Hinge.map, newHinge, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, List.cons_append] using he

theorem extend_exits :
    List.Forall₂ Face.Exits (S.extend T).faces
      ((S.extend T).hinges.map Hinge.before ++ [(S.extend T).active]) := by
  have old : List.Forall₂ Face.Exits (S.faces.map (fun F => F.map Fin.castSucc))
      ((S.hinges.map Hinge.before ++ [S.active]).map (fun F => F.map Fin.castSucc)) :=
    List.rel_map (fun {_ _} e => e.map Fin.castSucc) V.exits
  have last : T.face.Exits T.outgoing := by
    rcases T.incidence with ⟨_, _, e⟩ | ⟨_, e, _⟩
    · exact Or.inr e
    · exact Or.inl e
  rw [extend_active]
  simpa only [extend, Hinge.map, newHinge, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def] using List.rel_append old (.cons last .nil)

theorem extend_vertices :
    ((S.extend T).boundary.map Face.src).Perm (List.finRange (n + 1)) := by
  rw [List.finRange_succ_last]
  refine List.Perm.trans ?_ (((V.vertices.map Fin.castSucc).cons (Fin.last n)).trans
    (List.perm_append_singleton ..).symm)
  rw [S.extend_boundary T, boundary]
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
  exact (List.Perm.append_left _ (.swap ..)).trans List.perm_middle

theorem extend_paths :
    Face.Walk (S.extend T).central.dst (S.extend T).upper (S.extend T).active.src ∧
    Face.Walk (S.extend T).active.dst (S.extend T).lower (S.extend T).central.src := by
  have hu := V.upperPath.map Fin.castSucc
  have hl := V.lowerPath.map Fin.castSucc
  rw [extend_active]
  rcases T.incidence with ⟨hs, e, f⟩ | ⟨hs, e, f⟩
  · simp only [extend, ite_eq_left hs, ← e, ← f]
    exact ⟨hu.append (.single T.face.rot), hl⟩
  · have hn : S.edge.ν * T.m.sign ≠ -1 := ne_of_eq_of_ne hs (by norm_num)
    simp only [extend, ite_eq_right hn, ← e, ← f]
    exact ⟨hu, .cons T.face.rot.rot hl⟩

theorem extend
    (hδ : T.δ ∈ Icc 0 h) (hout : T.next.LabelBound) (ha : S.precedingAngle ≤ T.a) :
    (S.extend T).Valid h := by
  obtain ⟨hu, hl⟩ := V.extend_paths T
  refine {
    creation := ?_
    older := ?_
    entries := V.extend_entries T
    exits := V.extend_exits T
    vertices := V.extend_vertices T
    upperPath := hu
    lowerPath := hl
    partition := S.extend_partition T V.partition
    center := (T.retain _).trans V.center
    bound := hout
    faces_ok := ?_
    legal := ?_
    permanent := ?_ }
  · rw [List.finRange_succ_last, ← V.creation]
    simp only [CoreStrip.extend, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, List.cons_append]
    rfl
  · simp only [CoreStrip.extend, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_singleton]
    exact ⟨V.older, Fin.castSucc_lt_last _, Fin.castSucc_lt_last _⟩
  · simp only [CoreStrip.extend, List.forall_mem_append, List.forall_mem_map, T.retain,
      List.forall_mem_singleton]
    exact ⟨V.faces_ok, T.clockwise, T.bounded V.bound hout hδ⟩
  · simp only [CoreStrip.extend, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_singleton]
    refine ⟨fun H hH => ?_, (S.newHinge_legal_iff T).mpr ha⟩
    obtain ⟨he, hang⟩ := V.legal H hH
    simp only [Hinge.Legal, Hinge.map, T.retain]
    exact ⟨congrArg (Prod.map Fin.castSucc Fin.castSucc) he, hang⟩
  · rw [S.extend_permanent T]
    simp only [CoreStrip.extend, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
      T.retain]
    obtain ⟨pu, pl⟩ := List.forall_mem_append.mp V.permanent
    exact ⟨pu, ⟨T.boundary_bound hδ, T.boundary_dist, T.boundary_acute⟩, pl⟩

end Valid

end CoreStrip

end DelaunayDirect.LowerGP
