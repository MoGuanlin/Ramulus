module

public import DelaunayDirect.LowerGP.FaceLift
public import DelaunayDirect.LowerGP.FaceIntersections
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

namespace Face

variable {G F : Face Site} {x v : Point}

section

variable (he : F.edge = G.edge.swap)
include he

theorem heightPlane_sub_of_reverse (x : Point) :
    F.heightPlane x - G.heightPlane x =
      orient G.src.point G.dst.point x * (cot G.angle + cot F.angle) := by
  have hs : F.src = G.dst := congrArg Prod.fst he
  have hd : F.dst = G.src := congrArg Prod.snd he
  rw [heightPlane_apply, heightPlane_apply, hs, hd, add_comm G.dst.point,
    real_inner_comm G.dst.point G.src.point, orient_swap_left G.src.point]
  ring

end

namespace Clockwise

variable (hG : G.Clockwise) (hF : F.Clockwise)
include hG hF

theorem cot_add_cot_eq :
    cot G.angle + cot F.angle =
      sin (G.angle + F.angle) / (sin G.angle * sin F.angle) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_add_div _ _ hG.sin_angle_pos.ne' hF.sin_angle_pos.ne', add_comm (_ * _), sin_add]

theorem cot_add_cot_nonneg_iff : 0 ≤ cot G.angle + cot F.angle ↔ G.angle + F.angle ≤ π := by
  rw [hG.cot_add_cot_eq hF, le_div_iff₀ (mul_pos hG.sin_angle_pos hF.sin_angle_pos), zero_mul]
  refine ⟨fun hs => le_of_not_gt fun ha => ?_,
    sin_nonneg_of_nonneg_of_le_pi (add_pos hG.angle_mem.1 hF.angle_mem.1).le⟩
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha)
    (sub_lt_iff_lt_add.mpr (add_lt_add hG.angle_mem.2 hF.angle_mem.2))
  rw [sin_sub_pi, neg_pos] at hp
  exact hp.not_ge hs

theorem cot_add_cot_pos_iff : 0 < cot G.angle + cot F.angle ↔ G.angle + F.angle < π := by
  constructor
  · intro hp
    refine ((hG.cot_add_cot_nonneg_iff hF).mp hp.le).lt_of_ne fun ha => hp.ne ?_
    rw [hG.cot_add_cot_eq hF, ha, sin_pi, zero_div]
  · intro ha
    rw [hG.cot_add_cot_eq hF]
    exact div_pos (sin_pos_of_pos_of_lt_pi (add_pos hG.angle_mem.1 hF.angle_mem.1) ha)
      (mul_pos hG.sin_angle_pos hF.sin_angle_pos)

theorem cot_add_cot_eq_zero_iff : cot G.angle + cot F.angle = 0 ↔ G.angle + F.angle = π := by
  rw [eq_comm, eq_iff_le_not_lt, hG.cot_add_cot_nonneg_iff hF, hG.cot_add_cot_pos_iff hF,
    ← eq_iff_le_not_lt]

variable (he : F.edge = G.edge.swap)
include he

theorem heightPlane_apply_eq_iff :
    G.heightPlane x = F.heightPlane x ↔
      orient G.src.point G.dst.point x = 0 ∨ G.angle + F.angle = π := by
  rw [eq_comm, ← sub_eq_zero, heightPlane_sub_of_reverse he, mul_eq_zero,
    hG.cot_add_cot_eq_zero_iff hF]

theorem heightPlane_eq_iff : G.heightPlane = F.heightPlane ↔ G.angle + F.angle = π := by
  constructor
  · intro h
    exact ((hG.heightPlane_apply_eq_iff hF he).mp
      (DFunLike.congr_fun h G.apex.point)).resolve_left (ne_of_lt hG)
  · intro ha
    ext x
    exact (hG.heightPlane_apply_eq_iff hF he).mpr (.inr ha)

theorem heightPlane_le_on_hull (ha : G.angle + F.angle ≤ π) (hx : x ∈ G.hull) :
    F.heightPlane x ≤ G.heightPlane x := by
  rw [← sub_nonpos, heightPlane_sub_of_reverse he]
  exact mul_nonpos_of_nonpos_of_nonneg (triangle_support hG hx).1
    ((hG.cot_add_cot_nonneg_iff hF).mpr ha)

end Clockwise

end Face

namespace RhombusSort.Built

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {J : Hinge D.Vertex} {i j : Fin D.faces.length} {x v : Point} (B : Built h k D)
include B

theorem hinge_clockwise (hJ : J ∈ D.hinges) :
    (J.before.map D.site).Clockwise ∧ (J.after.map D.site).Clockwise ∧
      (J.after.map D.site).edge = (J.before.map D.site).edge.swap := by
  obtain ⟨hb, ha⟩ := B.hinge_mem_faceSides hJ
  exact ⟨B.clockwise_of_mem_faceSides hb, B.clockwise_of_mem_faceSides ha,
    congrArg (Prod.map D.site D.site) (B.ok.2.1 J hJ).1⟩

theorem exists_hinge_sides (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J) :
    ∃ G ∈ (D.faces.get i).sides, ∃ F ∈ (D.faces.get j).sides,
      (G.map D.site).Clockwise ∧ (F.map D.site).Clockwise ∧
      (F.map D.site).edge = (G.map D.site).edge.swap ∧
      (G.map D.site).angle + (F.map D.site).angle = J.angleSum D.site := by
  obtain ⟨hb, ha, he⟩ := B.hinge_clockwise hJ
  rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · exact ⟨_, hi, _, hj, hb, ha, he, rfl⟩
  · exact ⟨_, hi, _, hj, ha, hb, congrArg Prod.swap he.symm, add_comm _ _⟩

theorem heightPlane_eq_of_mem_sides {G : Face D.Vertex} (hg : G ∈ (D.faces.get i).sides) :
    (G.map D.site).heightPlane = ((D.faces.get i).map D.site).heightPlane :=
  Face.heightPlane_map_eq_of_mem_sides hg (B.ok.1 _ (D.faces.get_mem i)).1

theorem hinge_heightPlane_eq_iff (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J) :
    ((D.faces.get i).map D.site).heightPlane = ((D.faces.get j).map D.site).heightPlane ↔
      J.angleSum D.site = π := by
  obtain ⟨G, hi, F, hj, hG, hF, he, ha⟩ := B.exists_hinge_sides hJ hij
  rw [← B.heightPlane_eq_of_mem_sides hi, ← B.heightPlane_eq_of_mem_sides hj,
    hG.heightPlane_eq_iff hF he, ha]

theorem hinge_heightPlane_le (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J)
    (hx : x ∈ ((D.faces.get i).map D.site).hull) :
    ((D.faces.get j).map D.site).heightPlane x ≤ ((D.faces.get i).map D.site).heightPlane x := by
  obtain ⟨G, hi, F, hj, hG, hF, he, ha⟩ := B.exists_hinge_sides hJ hij
  rw [← Face.hull_map_eq_of_mem_sides hi] at hx
  rw [← B.heightPlane_eq_of_mem_sides hi, ← B.heightPlane_eq_of_mem_sides hj]
  exact hG.heightPlane_le_on_hull hF he (ha.trans_le (B.ok.2.1 J hJ).2) hx

end RhombusSort.Built

end DelaunayDirect.LowerGP
