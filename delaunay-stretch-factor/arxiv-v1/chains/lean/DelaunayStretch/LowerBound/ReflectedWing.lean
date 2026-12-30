module

public import DelaunayStretch.LowerBound.FrozenBalance
public import DelaunayStretch.LowerBound.RootDisk
public import DelaunayStretch.LowerBound.TerminalDisk
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

theorem mirrorPoint_involutive : Function.Involutive mirrorPoint := mirrorPoint_mirrorPoint

theorem mirrorPoint_isometry : Isometry mirrorPoint := by
  refine Isometry.of_dist_eq fun p q => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_coordinates, dist_sq_coordinates, x_mirrorPoint, x_mirrorPoint,
    y_mirrorPoint, y_mirrorPoint]
  ring

theorem mirrorPoint_circle (O : Disk) : mirrorPoint '' O.circle = (mirrorDisk O).circle := by
  rw [mirrorPoint_involutive.image_eq_preimage_symm]
  ext p
  rw [mem_preimage, ← Disk.power_eq_zero_iff, ← Disk.power_eq_zero_iff, mirrorDisk_power]

theorem strictMono_mirror_rev {m : ℕ} {p : Fin m → Pt}
    (h : StrictMono fun i => x (p i)) :
    StrictMono fun i : Fin m => x (mirrorPoint (p i.rev)) :=
  fun _ _ hij => neg_lt_neg (h (Fin.rev_strictAnti hij))

theorem mirrorDisk_arcPos {O : Disk} {p : Pt} (s : Side)
    (hc : |y O.center| < O.radius) (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) :
    (mirrorDisk O).arcPos s (mirrorPoint p) = -O.arcPos s p := by
  have ht := (O.arcPos_mem_iff s hc hp).mpr hs
  have hπ : |-(O.arcPos s p)| < π := by
    rw [abs_neg]
    exact (abs_le.mpr ht).trans_lt (O.arcHalfAngle_spec s hc).1.2
  have he := mirrorDisk_arcPoint O s (O.arcPos s p)
  rw [O.arcPoint_arcPos s hp] at he
  rw [← he, Disk.arcPos_arcPoint _ _ (Ioo_subset_Ioc_self (abs_lt.mp hπ))]

theorem mirrorPoint_arc (O : Disk) (s : Side) (a b : ℝ) :
    mirrorPoint '' (O.arcPoint s '' Icc a b) = (mirrorDisk O).arcPoint s '' Icc (-b) (-a) := by
  rw [image_image]
  simp only [← mirrorDisk_arcPoint]
  rw [← image_image _ Neg.neg, image_neg_Icc]

namespace PlanarGate

variable {G A B : PlanarGate} {L O R : Disk}

namespace Pencil

variable (H : G.Pencil L R)
include H

theorem mirror_centers : x (mirrorDisk R).center < x (mirrorDisk L).center :=
  neg_lt_neg H.centers

theorem mirror_proper_crossing :
    |(mirrorDisk R).radius - (mirrorDisk L).radius| <
        dist (mirrorDisk R).center (mirrorDisk L).center ∧
      dist (mirrorDisk R).center (mirrorDisk L).center <
        (mirrorDisk R).radius + (mirrorDisk L).radius := by
  simp only [mirrorDisk, mirrorPoint_isometry.dist_eq]
  rw [abs_sub_comm, dist_comm, add_comm]
  exact H.proper_crossing

theorem mirror_crossing :
    (mirrorDisk R).circle ∩ (mirrorDisk L).circle =
      {G.mirror.endpoint upper, G.mirror.endpoint lower} := by
  rw [inter_comm, ← mirrorPoint_circle, ← mirrorPoint_circle,
    ← image_inter mirrorPoint_involutive.injective, H.crossing, image_pair,
    mirror_endpoint, mirror_endpoint]

end Pencil

end PlanarGate

variable (R : ODERootData)

def leftTerminal (n : ℕ) : Pt := mirrorPoint (rightTerminal R n)

variable {R} (C : LowerNumericCertificate R) (n : ℕ)

def sourceDisk : Disk := mirrorDisk (terminalDisk C n)

include C

theorem leftTerminal_axis : y (leftTerminal R n) = 0 := rightTerminal_axis C n

theorem leftTerminal_on : leftTerminal R n ∈ (sourceDisk C n).circle := by
  rw [sourceDisk, ← mirrorPoint_circle]
  exact mem_image_of_mem _ (rightTerminal_on C n)

theorem terminal_x_sub :
    x (rightTerminal R n) - x (leftTerminal R n) = frozenSpan R n := by
  rw [leftTerminal, x_mirrorPoint, sub_neg_eq_add, ← two_mul, rightTerminal_eq C n]
  rfl

theorem leftTerminal_lt_rightTerminal : x (leftTerminal R n) < x (rightTerminal R n) :=
  sub_pos.mp ((frozen_span_pos C n).trans_eq (terminal_x_sub C n).symm)

theorem dist_terminals : dist (leftTerminal R n) (rightTerminal R n) = frozenSpan R n := by
  apply (sq_eq_sq₀ dist_nonneg (frozen_span_pos C n).le).mp
  rw [dist_comm, dist_sq_coordinates, rightTerminal_axis C n, leftTerminal_axis C n,
    terminal_x_sub C n, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

theorem dist_terminals_gt : 8 / 5 < dist (leftTerminal R n) (rightTerminal R n) := by
  rw [dist_terminals C n]
  exact frozen_span_gt C n

end DelaunayStretch.LowerBound
