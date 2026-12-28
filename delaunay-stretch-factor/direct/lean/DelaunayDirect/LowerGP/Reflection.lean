module

public import DelaunayDirect.LowerGP.ClosingSteps
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set EuclideanGeometry

def mirror : Point →ₗᵢ[ℝ] Point where
  toFun p := !₂[-p 0, p 1]
  map_add' p q := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [add_comm]
  map_smul' c p := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change (-p 0) ^ 2 + p 1 ^ 2 = _
    rw [neg_sq]

@[simp] theorem mirror_x (p : Point) : mirror p 0 = -p 0 := rfl

@[simp] theorem mirror_y (p : Point) : mirror p 1 = p 1 := rfl

theorem dist_mirror_self (p : Point) : dist p (mirror p) = 2 * |p 0| := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
    mirror_x, mirror_y, sub_self, sub_neg_eq_add, ← two_mul, mul_pow, mul_pow, sq_abs]
  ring

theorem mirror_eq_self_iff (p : Point) : mirror p = p ↔ p 0 = 0 := by
  rw [eq_comm, ← dist_eq_zero, dist_mirror_self, mul_eq_zero_iff_left two_ne_zero, abs_eq_zero]

@[simp] theorem angle_mirror (p q r : Point) :
    ∠ (mirror p) (mirror q) (mirror r) = ∠ p q r :=
  mirror.toAffineIsometry.angle_map p q r

@[simp] theorem orient_mirror (p q r : Point) :
    orient (mirror p) (mirror q) (mirror r) = -orient p q r := by
  simp only [orient, det₂, PiLp.sub_apply, mirror_x, mirror_y]
  ring

theorem orient_mirror_swap (p q r : Point) :
    orient (mirror q) (mirror p) (mirror r) = orient p q r := by
  rw [orient_mirror, orient_swap_left, neg_neg]

structure Site where
  point : Point
  label : ℝ

namespace Site

def reflect (u : Site) : Site := ⟨mirror u.point, -u.label⟩

@[simp] theorem reflect_point (u : Site) : u.reflect.point = mirror u.point := rfl

@[simp] theorem reflect_label (u : Site) : u.reflect.label = -u.label := rfl

def EdgeBound (u v : Site) : Prop := |u.label - v.label| ≤ dist u.point v.point

theorem EdgeBound.symm {u v : Site} (h : u.EdgeBound v) : v.EdgeBound u := by
  rw [EdgeBound, abs_sub_comm, dist_comm]
  exact h

theorem reflect_inc (u v : Site) :
    u.reflect.label - v.reflect.label = v.label - u.label :=
  neg_sub_neg ..

@[simp] theorem edgeBound_reflect_iff (u v : Site) :
    u.reflect.EdgeBound v.reflect ↔ u.EdgeBound v := by
  rw [EdgeBound, reflect_inc, abs_sub_comm, reflect_point, reflect_point, mirror.dist_map]
  rfl

end Site

@[simp] theorem mirror_initial_A : mirror Ends.initial.A = Ends.initial.A :=
  (mirror_eq_self_iff _).mpr rfl

@[simp] theorem mirror_initial_B : mirror Ends.initial.B = Ends.initial.B :=
  (mirror_eq_self_iff _).mpr rfl

namespace InitialFan

variable {h : ℝ} (hh : h ∈ Ioc 0 (1 / 2))
include hh

theorem central_angles :
    Ends.initial.oppositeAngle (points h 1).A = π / 2 ∧
    Ends.initial.oppositeAngle (mirror (points h 1).A) = π / 2 := by
  have hr := Ends.active_initial.fan_oppositeAngle_old (step hh) .A (i := 0) (one_mem hh).1
  rw [Ends.fan_zero, fanParam_zero, sub_half] at hr
  have he := angle_mirror Ends.initial.A (points h 1).A Ends.initial.B
  rw [mirror_initial_A, mirror_initial_B] at he
  exact ⟨hr, he.trans hr⟩

end InitialFan

namespace ClosingFan.Path

variable {h L : ℝ} (W : Path h L)

def site (i : ℕ) : Site := ⟨W.vertex i, W.label i⟩

@[simp] theorem site_count : W.site (count h L) = ⟨W.P₀.A, W.H₀.A⟩ := by
  rw [site, W.vertex_count, W.label_count]

end ClosingFan.Path

namespace FixedBlocks

variable {R : ODERootData} {h : ℝ} {K : ℕ} (F : FixedBlocks R h K)

def rightTerminal : Site := ⟨F.last.path.P₀.A, F.last.path.H₀.A⟩

def leftTerminal : Site := F.rightTerminal.reflect

theorem terminal_dist :
    dist F.rightTerminal.point F.leftTerminal.point = 2 * |F.last.path.P₀.A 0| :=
  dist_mirror_self _

theorem terminal_label_diff :
    F.rightTerminal.label - F.leftTerminal.label = 2 * F.last.path.H₀.A := by
  rw [leftTerminal, Site.reflect_label, sub_neg_eq_add, ← two_mul]
  rfl

def terminalRatio : ℝ :=
  (F.rightTerminal.label - F.leftTerminal.label) / dist F.rightTerminal.point F.leftTerminal.point

theorem terminalRatio_eq (hx : 0 < F.last.path.P₀.A 0) :
    F.terminalRatio = F.last.path.H₀.A / F.last.path.P₀.A 0 := by
  rw [terminalRatio, F.terminal_label_diff, F.terminal_dist, abs_of_pos hx,
    mul_div_mul_left _ _ two_ne_zero]

end FixedBlocks

end DelaunayDirect.LowerGP
