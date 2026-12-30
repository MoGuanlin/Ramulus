module

public import DelaunayChains.SaturatedGates.InscribedArc
public import DelaunayChains.SaturatedGates.OppositeRedraw
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side
open scoped EuclideanGeometry

def wedgeArcLength (a w p : Pt) : ℝ := arcFactor (∠ p a w) * dist p w

theorem wedgeArcLength_swap (a w p : Pt) :
    wedgeArcLength a w p = wedgeArcLength a p w := by
  rw [wedgeArcLength, wedgeArcLength, EuclideanGeometry.angle_comm, dist_comm]

theorem wedgeArcLength_realign (o u v a w p : Pt) :
    wedgeArcLength (realign o u v a) (realign o u v w) (realign o u v p) =
      wedgeArcLength a w p := by
  have he : ∠ (realign o u v p) (realign o u v a) (realign o u v w) = ∠ p a w :=
    (realign o u v).toAffineIsometry.angle_map p a w
  rw [wedgeArcLength, he, dist_realign, wedgeArcLength]

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def oppositeLeftArc (z : ℂ × ℂ) : ℝ :=
  wedgeArcLength (C.pos (.gate j upper)) (C.pos (.gate j lower)) (oppositeLeftEnd C j z)

def oppositeRightArc (z : ℂ × ℂ) : ℝ :=
  wedgeArcLength (C.pos (.gate j lower)) (C.pos (.gate j upper)) (oppositeRightEnd C j z)

def oppositeLeftVector : ℂ := complexCoord (C.pos (.gate j upper) - C.pos .source)

def oppositeRightVector : ℂ := complexCoord (C.pos .sink - C.pos (.gate j lower))

theorem opposite_vectors_im_pos :
    0 < (oppositeLeftVector C j).im ∧ 0 < (oppositeRightVector C j).im := by
  simp only [oppositeLeftVector, oppositeRightVector, map_sub, Complex.sub_im,
    complexCoord_im, C.source_axis, C.sink_axis, sub_zero, sub_pos]
  exact C.straddle j

def oppositeDisplacement (z : ℂ × ℂ) : ℂ :=
  complexCoord (C.pos (.gate j lower) - C.pos (.gate j upper)) +
    z.1 * oppositeLeftVector C j + z.2 * oppositeRightVector C j

theorem oppositeDisplacement_eq (z : ℂ × ℂ) :
    oppositeDisplacement C j z =
      complexCoord (similarityAt (C.pos (.gate j lower)) z.2 (C.pos .sink) -
        similarityAt (C.pos (.gate j upper)) z.1 (C.pos .source)) := by
  simp only [oppositeDisplacement, oppositeLeftVector, oppositeRightVector, similarityAt,
    map_sub, map_add, complexCoord.apply_symm_apply]
  ring

@[simp] theorem oppositeDisplacement_initial :
    oppositeDisplacement C j (1, 1) = (C.L : ℂ) := by
  rw [oppositeDisplacement_eq, similarityAt_one, similarityAt_one, complexCoord_terminals]

@[simp] theorem norm_oppositeDisplacement_initial :
    ‖oppositeDisplacement C j (1, 1)‖ = C.L := by
  rw [oppositeDisplacement_initial, Complex.norm_of_nonneg C.L_pos.le]

end DelaunayChains.SaturatedGates
