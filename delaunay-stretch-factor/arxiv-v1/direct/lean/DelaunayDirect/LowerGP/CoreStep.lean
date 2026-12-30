module

public import DelaunayDirect.LowerGP.Reflection
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set EuclideanGeometry

structure Face (α : Type*) where
  src : α
  dst : α
  apex : α

namespace Face

variable {α β : Type*}

def edge (F : Face α) : α × α := (F.src, F.dst)

def rot (F : Face α) : Face α := ⟨F.dst, F.apex, F.src⟩

def map (F : Face α) (f : α → β) : Face β := ⟨f F.src, f F.dst, f F.apex⟩

@[simp] theorem map_rot (F : Face α) (f : α → β) : F.rot.map f = (F.map f).rot := rfl

variable (F : Face Site)

def Clockwise : Prop := orient F.src.point F.dst.point F.apex.point < 0

def angle : ℝ := ∠ F.src.point F.apex.point F.dst.point

def BaseBound : Prop := F.src.EdgeBound F.dst

def Bounded : Prop := F.BaseBound ∧ F.rot.BaseBound ∧ F.rot.rot.BaseBound

theorem Clockwise.rot {G : Face Site} (hc : G.Clockwise) : G.rot.Clockwise := by
  have he : orient G.dst.point G.apex.point G.src.point =
      orient G.src.point G.dst.point G.apex.point := by
    simp only [orient, det₂, PiLp.sub_apply]
    ring
  exact he.trans_lt hc

end Face

structure CoreEdge (n : ℕ) where
  site : Fin n → Site
  idx : Ends (Fin n)
  ν : ℝ

namespace CoreEdge

variable {n : ℕ} (C : CoreEdge n)

def points : Ends Point := ⟨(C.site C.idx.A).point, (C.site C.idx.B).point⟩

def labels : Ends ℝ := ⟨(C.site C.idx.A).label, (C.site C.idx.B).label⟩

theorem point_upper : (C.site (C.idx.upper C.ν)).point = C.points.upper C.ν := by
  by_cases h : C.ν = 1 <;> simp [Ends.upper, h, points]

theorem point_lower : (C.site (C.idx.lower C.ν)).point = C.points.lower C.ν := by
  by_cases h : C.ν = 1 <;> simp [Ends.lower, h, points]

theorem point_moving (m : Side) : (C.site (C.idx.moving m)).point = C.points.moving m := by
  cases m <;> rfl

theorem point_fixed (m : Side) : (C.site (C.idx.fixed m)).point = C.points.fixed m := by
  cases m <;> rfl

theorem label_moving (m : Side) : (C.site (C.idx.moving m)).label = C.labels.moving m := by
  cases m <;> rfl

def LabelBound : Prop := |C.labels.A - C.labels.B| ≤ dist C.points.A C.points.B

def face (p : Fin n) : Face (Fin n) := ⟨C.idx.upper C.ν, C.idx.lower C.ν, p⟩

theorem angle_eq (x : Point) :
    ∠ (C.points.upper C.ν) x (C.points.lower C.ν) = C.points.oppositeAngle x := by
  by_cases h : C.ν = 1
  · simp [Ends.upper, Ends.lower, h, Ends.oppositeAngle]
  · rw [Ends.upper, Ends.lower, ite_eq_right h, ite_eq_right h]
    exact angle_comm ..

theorem face_angle (p : Fin n) :
    ((C.face p).map C.site).angle = C.points.oppositeAngle (C.site p).point := by
  simp only [face, Face.map, Face.angle, point_upper, point_lower, angle_eq]

theorem ordered_bound (hb : C.LabelBound) :
    (C.site (C.idx.upper C.ν)).EdgeBound (C.site (C.idx.lower C.ν)) := by
  have h : (C.site C.idx.A).EdgeBound (C.site C.idx.B) := hb
  by_cases hs : C.ν = 1
  · simpa [Ends.upper, Ends.lower, hs] using h
  · simpa [Ends.upper, Ends.lower, hs] using h.symm

end CoreEdge

structure CoreStep {n : ℕ} (C : CoreEdge n) (h : ℝ) where
  m : Side
  L : ℝ
  θ : ℝ
  a : ℝ
  δ : ℝ
  active : C.points.Active L θ C.ν
  step : Step h L a

namespace CoreStep

variable {n : ℕ} {C : CoreEdge n} {h : ℝ} (T : CoreStep C h)

def fresh : Site :=
  ⟨(C.points.step T.m h T.L T.a T.θ C.ν).moving T.m, C.labels.moving T.m + T.δ⟩

def next : CoreEdge (n + 1) where
  site := Fin.snoc C.site T.fresh
  idx := match T.m with
    | .A => ⟨Fin.last n, C.idx.B.castSucc⟩
    | .B => ⟨C.idx.A.castSucc, Fin.last n⟩
  ν := C.ν

@[simp] theorem site_old (i : Fin n) : T.next.site i.castSucc = C.site i :=
  Fin.snoc_castSucc (α := fun _ => Site) _ _ _

@[simp] theorem site_last : T.next.site (Fin.last n) = T.fresh :=
  Fin.snoc_last (α := fun _ => Site) _ _

@[simp] theorem retain (F : Face (Fin n)) :
    (F.map Fin.castSucc).map T.next.site = F.map C.site := by
  simp only [Face.map, site_old]

@[simp] theorem next_moving : T.next.idx.moving T.m = Fin.last n := by
  cases hm : T.m <;> simp [next, hm, Ends.moving]

theorem next_points : T.next.points = C.points.step T.m h T.L T.a T.θ C.ν := by
  cases hm : T.m <;>
    simp [CoreEdge.points, next, fresh, hm, Ends.moving, Ends.step, Ends.advance]

theorem next_labels : T.next.labels = C.labels.advance T.m T.δ := by
  cases hm : T.m <;>
    simp [CoreEdge.labels, next, fresh, hm, Ends.moving, Ends.advance]

def face (_ : CoreStep C h) : Face (Fin (n + 1)) :=
  ⟨(C.idx.lower C.ν).castSucc, (C.idx.upper C.ν).castSucc, Fin.last n⟩

def outgoing : Face (Fin (n + 1)) := T.next.face (C.idx.moving T.m).castSucc

def boundary : Face (Fin (n + 1)) :=
  let u := (C.idx.moving T.m).castSucc
  let p := (C.idx.fixed T.m).castSucc
  if C.ν * T.m.sign = -1 then ⟨u, Fin.last n, p⟩ else ⟨Fin.last n, u, p⟩

theorem reverse_edge (p : Fin n) :
    T.face.edge = ((C.face p).map Fin.castSucc).edge.swap := rfl

theorem incidence :
    (C.ν * T.m.sign = -1 ∧ T.face.rot = T.boundary ∧ T.face.rot.rot = T.outgoing) ∨
    (C.ν * T.m.sign = 1 ∧ T.face.rot = T.outgoing ∧ T.face.rot.rot = T.boundary) := by
  rcases T.active.sign with hs | hs <;> cases hm : T.m <;>
    norm_num [face, Face.rot, boundary, outgoing, CoreEdge.face, next, Ends.upper,
      Ends.lower, Ends.moving, Ends.fixed, Side.sign, hs, hm]

theorem clockwise : (T.face.map T.next.site).Clockwise := by
  simp only [Face.Clockwise, Face.map, face, site_old, site_last, C.point_lower, C.point_upper]
  rw [orient_swap_left, neg_lt_zero]
  exact T.active.fresh_left T.step T.m

theorem outgoing_angle : (T.outgoing.map T.next.site).angle = T.a - turn h T.L T.a := by
  rw [outgoing, T.next.face_angle, T.next_points, T.site_old, C.point_moving]
  exact T.active.oppositeAngle_new T.step T.m

theorem boundary_dist :
    dist (T.boundary.map T.next.site).src.point (T.boundary.map T.next.site).dst.point = h := by
  have hd : dist T.fresh.point (C.points.moving T.m) = h :=
    C.points.boundary_dist T.m T.step T.θ C.ν
  simp only [boundary, Face.map]
  split <;> simp only [site_old, site_last, C.point_moving]
  · exact (dist_comm ..).trans hd
  · exact hd

theorem boundary_angle : (T.boundary.map T.next.site).angle = turn h T.L T.a := by
  have ha := T.active.angle_fixed T.step T.m
  simp only [boundary, Face.angle, Face.map]
  split <;> simp only [site_old, site_last, C.point_moving, C.point_fixed]
  · exact ha
  · exact (angle_comm ..).trans ha

theorem boundary_acute : (T.boundary.map T.next.site).angle ∈ Ioo 0 (π / 2) := by
  rw [T.boundary_angle]
  exact ⟨T.step.turn_pos, T.step.turn_lt_pi_div_two⟩

theorem boundary_label_diff :
    |(T.boundary.map T.next.site).src.label - (T.boundary.map T.next.site).dst.label| = |T.δ| := by
  simp only [boundary, Face.map]
  split <;> simp only [site_old, site_last, C.label_moving, fresh]
  · rw [abs_sub_comm, add_sub_cancel_left]
  · rw [add_sub_cancel_left]

theorem boundary_bound (hδ : T.δ ∈ Icc 0 h) : (T.boundary.map T.next.site).BaseBound := by
  rw [Face.BaseBound, Site.EdgeBound, T.boundary_label_diff, T.boundary_dist, abs_of_nonneg hδ.1]
  exact hδ.2

theorem bounded (hin : C.LabelBound) (hout : T.next.LabelBound) (hδ : T.δ ∈ Icc 0 h) :
    (T.face.map T.next.site).Bounded := by
  refine ⟨?_, ?_⟩
  · simp only [Face.BaseBound, face, Face.map, site_old]
    exact (C.ordered_bound hin).symm
  have ha : (T.outgoing.map T.next.site).BaseBound := T.next.ordered_bound hout
  simp only [← Face.map_rot]
  rcases T.incidence with ⟨_, e₁, e₂⟩ | ⟨_, e₁, e₂⟩ <;> rw [e₂, e₁]
  · exact ⟨T.boundary_bound hδ, ha⟩
  · exact ⟨ha, T.boundary_bound hδ⟩

theorem face_angle : (T.face.map T.next.site).angle = π - T.a := by
  simp only [Face.angle, face, Face.map, site_old, site_last, C.point_lower, C.point_upper]
  rw [angle_comm, C.angle_eq]
  exact T.active.oppositeAngle_old T.step T.m

theorem hinge_sum (p : Fin n) :
    (((C.face p).map Fin.castSucc).map T.next.site).angle + (T.face.map T.next.site).angle =
      C.points.oppositeAngle (C.site p).point + (π - T.a) := by
  rw [T.retain, C.face_angle, T.face_angle]

theorem hinge_legal_iff (p : Fin n) :
    (((C.face p).map Fin.castSucc).map T.next.site).angle + (T.face.map T.next.site).angle ≤ π ↔
      C.points.oppositeAngle (C.site p).point ≤ T.a := by
  rw [T.hinge_sum, ← le_sub_iff_add_le, sub_sub_cancel]

theorem hinge_strict_iff (p : Fin n) :
    (((C.face p).map Fin.castSucc).map T.next.site).angle + (T.face.map T.next.site).angle < π ↔
      C.points.oppositeAngle (C.site p).point < T.a := by
  rw [T.hinge_sum, ← lt_sub_iff_add_lt, sub_sub_cancel]

theorem hinge_eq_pi_iff (p : Fin n) :
    (((C.face p).map Fin.castSucc).map T.next.site).angle + (T.face.map T.next.site).angle = π ↔
      C.points.oppositeAngle (C.site p).point = T.a := by
  rw [T.hinge_sum, ← eq_sub_iff_add_eq, sub_sub_cancel]

end CoreStep

end DelaunayDirect.LowerGP
