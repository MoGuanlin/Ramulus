module

public import DelaunayDirect.LowerGP.BoundaryDirections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set EuclideanGeometry

theorem det₂_displacement (h k α β : ℝ) :
    det₂ (displacement h α) (displacement k β) = h * k * sin (β - α) := by
  simp only [det₂, displacement, Matrix.cons_val_zero, Matrix.cons_val_one, sin_sub]
  ring

theorem inner_displacement (h k α β : ℝ) :
    inner ℝ (displacement h α) (displacement k β) = h * k * cos (β - α) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, displacement,
    Matrix.cons_val_zero, Matrix.cons_val_one, cos_sub]
  ring

variable {F G : Face Site} {h α β : ℝ}

theorem angle_displacement (hh : 0 < h) (ht : β - α ∈ Icc 0 π) :
    InnerProductGeometry.angle (displacement h α) (displacement h β) = β - α := by
  refine injOn_cos ⟨InnerProductGeometry.angle_nonneg ..,
    InnerProductGeometry.angle_le_pi ..⟩ ht ?_
  rw [InnerProductGeometry.cos_angle, inner_displacement, norm_displacement hh.le,
    norm_displacement hh.le, mul_div_cancel_left₀ _ (mul_pos hh hh).ne']

theorem Face.HasBearing.vector (hb : F.HasBearing h α) :
    F.dst.point - F.src.point = displacement h α := by
  rw [HasBearing] at hb
  rw [hb, add_sub_cancel_left]

theorem Face.HasBearing.dist_eq (hb : F.HasBearing h α) (hh : 0 ≤ h) :
    dist F.src.point F.dst.point = h := by
  rw [dist_comm, dist_eq_norm, hb.vector, norm_displacement hh]

def Hinge.Strict {ι : Type*} (H : Hinge ι) (s : ι → Site) : Prop :=
  H.after.edge = H.before.edge.swap ∧ H.angleSum s < π

theorem Hinge.Strict.legal {ι : Type*} {H : Hinge ι} {s : ι → Site} (hs : H.Strict s) :
    H.Legal s := ⟨hs.1, hs.2.le⟩

private theorem strict_of_acute (he : G.edge = F.edge.swap)
    (hf : F.angle < π / 2) (hg : G.angle < π / 2) : (Hinge.mk F G).Strict id :=
  ⟨he, (add_lt_add hf hg).trans_eq (add_halves π)⟩

private theorem base_angles {p u v : Point} {γ : ℝ} (hh : 0 < h)
    (hu : dist p u = h) (hv : dist p v = h) (ha : ∠ u p v = γ) :
    ∠ v u p = (π - γ) / 2 ∧ ∠ p v u = (π - γ) / 2 := by
  have hne : p ≠ u := dist_pos.mp (hh.trans_eq hu.symm)
  have hs := angle_add_angle_add_angle_eq_pi v hne
  have he : ∠ v u p = ∠ p v u :=
    (angle_comm ..).trans (angle_eq_angle_of_dist_eq (hu.trans hv.symm))
  rw [ha, he] at hs
  rw [he, and_self]
  linarith only [hs]

structure Rhombus (F G : Face Site) (h α β : ℝ) : Prop where
  pos : 0 < h
  turn : β - α ∈ Ioo 0 (π / 2)
  join : F.dst = G.src
  first : F.HasBearing h α
  second : G.HasBearing h β

namespace Rhombus

variable (R : Rhombus F G h α β)

def fourth (_ : Rhombus F G h α β) : Site :=
  ⟨F.src.point + displacement h β, F.dst.label⟩

@[simp] theorem fourth_point : R.fourth.point = F.src.point + displacement h β := rfl

@[simp] theorem fourth_label : R.fourth.label = F.dst.label := rfl

def firstFace : Face Site := ⟨F.src, R.fourth, F.dst⟩

def secondFace : Face Site := ⟨F.dst, R.fourth, G.dst⟩

theorem bearings : R.firstFace.HasBearing h β ∧ R.secondFace.rot.HasBearing h α := by
  refine ⟨rfl, ?_⟩
  change G.dst.point = F.src.point + displacement h β + displacement h α
  have hu : F.dst.point = F.src.point + displacement h α := R.first
  have hv : G.dst.point = G.src.point + displacement h β := R.second
  rw [hv, ← R.join, hu, add_right_comm]

theorem side_lengths :
    dist F.src.point F.dst.point = h ∧ dist F.dst.point G.dst.point = h ∧
    dist F.src.point R.fourth.point = h ∧ dist R.fourth.point G.dst.point = h := by
  refine ⟨R.first.dist_eq R.pos.le, ?_, R.bearings.1.dist_eq R.pos.le,
    R.bearings.2.dist_eq R.pos.le⟩
  rw [R.join]
  exact R.second.dist_eq R.pos.le

theorem diagonal_bound : F.dst.EdgeBound R.fourth := by
  rw [Site.EdgeBound, fourth_label, sub_self, abs_zero]
  exact dist_nonneg

theorem baseBound_iff :
    (R.firstFace.BaseBound ↔ F.BaseBound) ∧ (R.secondFace.rot.BaseBound ↔ G.BaseBound) := by
  obtain ⟨hu, hv, hv', hu'⟩ := R.side_lengths
  change (F.src.EdgeBound R.fourth ↔ F.src.EdgeBound F.dst) ∧
    (R.fourth.EdgeBound G.dst ↔ G.src.EdgeBound G.dst)
  rw [← R.join]
  simp only [Site.EdgeBound, hu, hv, hv', hu', fourth_label, iff_self, and_self]

theorem bounded (hf : F.BaseBound) (hg : G.BaseBound) :
    R.firstFace.Bounded ∧ R.secondFace.Bounded := by
  have hq : F.dst.EdgeBound G.dst := by rw [R.join]; exact hg
  exact ⟨⟨R.baseBound_iff.1.mpr hf, R.diagonal_bound.symm, Site.EdgeBound.symm hf⟩,
    ⟨R.diagonal_bound, R.baseBound_iff.2.mpr hg, hq.symm⟩⟩

include R in
theorem second_vector : G.dst.point - F.dst.point = displacement h β := by
  rw [R.join]
  exact R.second.vector

theorem orientations :
    orient F.src.point R.fourth.point F.dst.point = -(h ^ 2 * sin (β - α)) ∧
    orient F.dst.point R.fourth.point G.dst.point = -(h ^ 2 * sin (β - α)) := by
  have hv : R.fourth.point - F.src.point = displacement h β := R.bearings.1.vector
  have hd : R.fourth.point - F.dst.point = displacement h β - displacement h α := by
    rw [← hv, ← R.first.vector, sub_sub_sub_cancel_right]
  have he (u v : Point) : det₂ (v - u) v = det₂ v u := by
    simp only [det₂, PiLp.sub_apply]
    ring
  rw [orient, orient, hv, R.first.vector, hd, R.second_vector, he, and_self,
    det₂_displacement, ← neg_sub β α, sin_neg, mul_neg, sq]

theorem clockwise : R.firstFace.Clockwise ∧ R.secondFace.Clockwise := by
  have hs := sin_pos_of_pos_of_lt_pi R.turn.1 (R.turn.2.trans (half_lt_self pi_pos))
  have hn := neg_neg_of_pos (mul_pos (pow_pos R.pos 2) hs)
  exact ⟨R.orientations.1.trans_lt hn, R.orientations.2.trans_lt hn⟩

theorem diagonal_angles : R.firstFace.rot.angle = β - α ∧ R.secondFace.angle = β - α := by
  have hv : R.fourth.point - F.src.point = displacement h β := R.bearings.1.vector
  have hu : G.dst.point - R.fourth.point = displacement h α := R.bearings.2.vector
  have ha := angle_displacement R.pos ⟨R.turn.1.le, (R.turn.2.trans (half_lt_self pi_pos)).le⟩
  change InnerProductGeometry.angle (R.fourth.point - F.src.point)
      (F.dst.point - F.src.point) = _ ∧
    InnerProductGeometry.angle (F.dst.point - G.dst.point) (R.fourth.point - G.dst.point) = _
  rw [hv, R.first.vector, ← neg_sub G.dst.point F.dst.point, ← neg_sub G.dst.point R.fourth.point,
    R.second_vector, hu, InnerProductGeometry.angle_neg_neg, and_self,
    InnerProductGeometry.angle_comm, ha]

theorem first_angles :
    R.firstFace.angle = (π - (β - α)) / 2 ∧
    R.firstFace.rot.rot.angle = (π - (β - α)) / 2 := by
  obtain ⟨hp, _, hp', _⟩ := R.side_lengths
  exact (base_angles R.pos hp' hp R.diagonal_angles.1).symm

theorem second_angles :
    R.secondFace.rot.angle = (π - (β - α)) / 2 ∧
    R.secondFace.rot.rot.angle = (π - (β - α)) / 2 := by
  obtain ⟨_, hq, _, hq'⟩ := R.side_lengths
  exact base_angles R.pos ((dist_comm ..).trans hq) ((dist_comm ..).trans hq')
    R.diagonal_angles.2

include R in
theorem side_angle_mem : (π - (β - α)) / 2 ∈ Ioo 0 (π / 2) :=
  ⟨half_pos (sub_pos.mpr (R.turn.2.trans (half_lt_self pi_pos))),
    div_lt_div_of_pos_right (sub_lt_self π R.turn.1) zero_lt_two⟩

theorem diagonal_strict : (Hinge.mk R.firstFace.rot R.secondFace).Strict id :=
  strict_of_acute rfl (R.diagonal_angles.1.trans_lt R.turn.2)
    (R.diagonal_angles.2.trans_lt R.turn.2)

theorem covered_strict (hf : F.Permanent h) (hg : G.Permanent h) :
    (Hinge.mk F R.firstFace.rot.rot).Strict id ∧
    (Hinge.mk G R.secondFace.rot.rot).Strict id := by
  have he : R.secondFace.rot.rot.edge = G.edge.swap :=
    congrArg (fun C => (G.dst, C)) R.join
  exact ⟨strict_of_acute rfl hf.2.2.2 (R.first_angles.2.trans_lt R.side_angle_mem.2),
    strict_of_acute he hg.2.2.2 (R.second_angles.2.trans_lt R.side_angle_mem.2)⟩

theorem permanent (hf : F.BaseBound) (hg : G.BaseBound) :
    R.firstFace.Permanent h ∧ R.secondFace.rot.Permanent h := by
  obtain ⟨_, _, hp, hq⟩ := R.side_lengths
  exact ⟨⟨R.baseBound_iff.1.mpr hf, hp, R.first_angles.1.symm ▸ R.side_angle_mem⟩,
    ⟨R.baseBound_iff.2.mpr hg, hq, R.second_angles.1.symm ▸ R.side_angle_mem⟩⟩

end Rhombus

end DelaunayDirect.LowerGP
