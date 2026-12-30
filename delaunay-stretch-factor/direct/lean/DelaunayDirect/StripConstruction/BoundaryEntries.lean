import DelaunayDirect.StripConstruction.BlockJoins

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real
open scoped EuclideanGeometry

structure BoundaryEntry where
  src : Pt
  dst : Pt
  opp : Pt
  len : ℝ
  w : ℝ
  ω : ℝ
  pos : 0 < len
  vector : dst - src = ray len w
  angle : ∠ src opp dst = ω
  face : PositiveFace src opp dst

namespace BoundaryEntry

variable (e : BoundaryEntry)

theorem length : dist e.dst e.src = e.len := dist_of_ray e.vector e.pos

private theorem ray_sub_turn (d a : ℝ) : ray d (a - 2 * π) = ray d a := by
  rw [ray, cos_sub_two_pi, sin_sub_two_pi, ray]

def flip : BoundaryEntry where
  src := conjPt e.dst
  dst := conjPt e.src
  opp := conjPt e.opp
  len := e.len
  w := -π - e.w
  ω := e.ω
  pos := e.pos
  vector := by
    rw [show -π - e.w = π - e.w - 2 * π by ring, ray_sub_turn]
    exact conjPt_reverse_ray e.vector
  angle := by rw [conjPt_angle, EuclideanGeometry.angle_comm, e.angle]
  face := e.face.conj_reverse

def mirror : BoundaryEntry where
  src := reflectPt e.dst
  dst := reflectPt e.src
  opp := reflectPt e.opp
  len := e.len
  w := -(2 * π) - e.w
  ω := e.ω
  pos := e.pos
  vector := by
    rw [reflectPt, reflectPt, neg_sub_neg, reverse_ray (conjPt_reverse_ray e.vector),
      show -(2 * π) - e.w = π - e.w - π - 2 * π by ring, ray_sub_turn]
  angle := by rw [reflectPt_angle, EuclideanGeometry.angle_comm, e.angle]
  face := e.face.reflect_reverse

def translate (m : ℤ) : BoundaryEntry :=
  { e with
    w := e.w - m * (2 * π)
    vector := by rw [e.vector, ray, ray, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] }

theorem translate_zero : e.translate 0 = e := by simp [translate]

theorem translate_add (m l : ℤ) : e.translate (m + l) = (e.translate m).translate l := by
  simp only [translate, Int.cast_add, add_mul, sub_sub]

end BoundaryEntry

variable {p : GroupProfile} {n k : ℕ}

def Fan.entry (F : Fan n) (j : Fin n) : BoundaryEntry where
  src := F.P j.val
  dst := F.P (j.val + 1)
  opp := Fan.base
  len := 2 * sin F.u
  w := -((2 * j.val + 1) * F.u)
  ω := F.u
  pos := mul_pos (by norm_num) F.sin_pos
  vector := F.step _
  angle := (EuclideanGeometry.angle_comm ..).trans (F.face_angles j.isLt).2.1
  face := F.face_pos j.isLt

namespace PairSchedule

variable (s : PairSchedule p n) (j : Fin n)

def highEntry : BoundaryEntry where
  src := (s.state j.castSucc).A
  dst := (s.state j.succ).A
  opp := (s.state j.succ).B
  len := (s.state j.castSucc).D * (s.q j).l
  w := s.μ j + (s.q j).v - π
  ω := (s.q j).j - s.t
  pos := mul_pos (s.state _).pos (s.q j).l_pos
  vector := by
    rw [s.state_succ, reverse_ray (ActiveEdge.pair_A ..), s.state_r]
    rfl
  angle := by
    rw [s.state_succ, EuclideanGeometry.angle_comm]
    exact (ActiveEdge.pair_row_angles ..).1
  face := by rw [s.state_succ]; exact (ActiveEdge.pair_pos ..).2

def lowEntry : BoundaryEntry where
  src := (s.state j.succ).B
  dst := (s.state j.castSucc).B
  opp := (s.state j.castSucc).A
  len := (s.state j.castSucc).D * (s.q j).m
  w := s.μ j - (s.q j).v - π
  ω := (s.q j).j + s.t
  pos := mul_pos (s.state _).pos (s.q j).m_pos
  vector := by
    rw [s.state_succ, reverse_ray (ActiveEdge.pair_B ..), s.state_r]
    rfl
  angle := by rw [s.state_succ]; exact (ActiveEdge.pair_row_angles ..).2
  face := by rw [s.state_succ]; exact (ActiveEdge.pair_pos ..).1.cycle

end PairSchedule

namespace GroupWord

variable (w : GroupWord p n k)

def switchEntry (i : Fin k) (j : Fin n) : BoundaryEntry where
  src := (w.switchState i j.succ).B
  dst := (w.switchState i j.castSucc).B
  opp := (w.group i).finish.A
  len := (w.switchState i j.castSucc).D * (w.schedule.run.q j).s
  w := p.x_star + (w.switchState i j.succ).u - (w.schedule.run.q j).θ - π
  ω := (w.schedule.run.q j).δ
  pos := (w.switchState i _).side_pos _
  vector := by
    rw [w.switch_succ, reverse_ray (SwitchState.moving ..), (w.group i).finish_r]
  angle := by rw [w.switch_succ, EuclideanGeometry.angle_comm, SwitchState.pivot_angle]
  face := (w.faces_pos.2.2 i j).cycle

def localLast : BoundaryEntry where
  src := w.finish.A
  dst := w.finish.B
  opp := conjPt (w.switchState w.lastGroup (w.group w.lastGroup).lastIdx.castSucc).B
  len := w.finish.D
  w := p.y_star - π
  ω := SwitchSchedule.endAngle p.b n
  pos := w.finish.pos
  vector := by rw [reverse_ray w.finish.cross, w.finish_r]
  angle := by
    have h := w.switch_outgoing_eq w.lastGroup
    rw [w.lastGroup_succ] at h
    exact h
  face := by
    have h := (w.faces_pos.2.2 w.lastGroup (w.group w.lastGroup).lastIdx).conj_reverse
    rw [PairSchedule.lastIdx_succ] at h
    rw [w.finish_eq]
    exact h

def lastEntry : BoundaryEntry := if Even k then w.localLast else w.localLast.flip

theorem lastEntry_data :
    w.lastEntry.w = (if Even k then p.y_star - π else -p.y_star) ∧
    w.lastEntry.ω = SwitchSchedule.endAngle p.b n := by
  unfold lastEntry
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨show -π - (p.y_star - π) = -p.y_star by ring, rfl⟩

end GroupWord
end DelaunayDirect.StripConstruction
