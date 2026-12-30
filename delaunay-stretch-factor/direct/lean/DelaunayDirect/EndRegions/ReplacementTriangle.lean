import DelaunayDirect.EndRegions.IndexedEdge
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set InnerProductGeometry
open scoped EuclideanGeometry

private lemma angle_ray {a b x y δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : δ ∈ Ioc 0 bCap) (he : |x - y| = δ) : angle (ray a x) (ray b y) = δ := by
  have hc : cos δ = cos (x - y) := by rw [← he, cos_abs]
  rw [angle, Complex.inner, norm_ray ha, norm_ray hb]
  refine (congrArg arccos ?_).trans
    (arccos_cos hd.1.le (hd.2.trans (by linarith [bCap_lt_half_pi, pi_pos])))
  rw [div_eq_iff (mul_pos ha hb).ne', hc, cos_sub, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, ray_re, ray_re, ray_im, ray_im]
  ring

private def det (X Y : ℂ) := X.re * Y.im - X.im * Y.re

private lemma det_ray (a b x y : ℝ) :
    det (ray a x) (ray b y) = a * b * sin (y - x) := by
  simp only [det, ray_re, ray_im, sin_sub]
  ring

namespace IndexedEdge
variable (E : IndexedEdge)

def side (X : ℂ) := det (E.A.p - E.B.p) (X - E.B.p)

def direction : Moving → ℝ
  | .A => E.φ
  | .B => E.φ + π

lemma pivot_ray (m : Moving) :
    (E.moving m).p - (E.fixed m).p = ray E.D (E.direction m) := by
  cases m with
  | A => exact E.vector
  | B =>
    change E.B.p - E.A.p = ray E.D (E.φ + π)
    rw [← neg_sub, E.vector]
    apply Complex.ext <;> simp [ray_re, ray_im]

private lemma side_from_pivot (m : Moving) (X : ℂ) :
    E.side X = det (ray E.D E.φ) (X - (E.fixed m).p) := by
  rw [← E.vector]
  cases m with
  | A => rfl
  | B => simp only [side, fixed, det, Complex.sub_re, Complex.sub_im]; ring

end IndexedEdge

namespace Replacement
variable {E E' : IndexedEdge} {m : Moving} {l : ℝ} (h : Replacement E E' m l)
include h

theorem orientation :
    E.side (E'.moving m).p < 0 ∧ 0 < E'.side (E.moving m).p := by
  have hr := E'.pivot_ray m
  rw [h.pivot] at hr
  rw [E.side_from_pivot m, E'.side_from_pivot m, h.pivot, hr, E.pivot_ray,
    det_ray, det_ray]
  have hp := mul_pos (mul_pos E.hD E'.hD) (sin_pos_on_cap h.cap)
  cases m with
  | A =>
    simp only [IndexedEdge.direction, h.turn, sub_sub_cancel,
      show E.φ - l - E.φ = -l by ring, sin_neg]
    constructor <;> linarith only [hp]
  | B =>
    simp only [IndexedEdge.direction, h.turn, show E.φ + l + π - E.φ = l + π by ring,
      show E.φ + π - (E.φ + l) = π - l by ring, sin_add_pi, sin_pi_sub]
    constructor <;> linarith only [hp]

private lemma directions :
    E'.direction m = E.direction m - l ∨ E'.direction m = E.direction m + l := by
  cases m with
  | A => exact Or.inl h.turn
  | B => right; simp only [IndexedEdge.direction, h.turn]; ring

theorem third_ray :
    ∃ ψ, (E.moving m).p - (E'.moving m).p = ray (2 * E.radius * sin l) ψ ∧
      |E.direction m - ψ| = E'.t ∧ |E'.direction m - ψ| = E.t := by
  have hv : (E.moving m).p - (E'.moving m).p =
      ray E.D (E.direction m) - ray E'.D (E'.direction m) := by
    rw [← E.pivot_ray, ← E'.pivot_ray, h.pivot]
    ring
  rw [hv, E.length_eq, E'.length_eq, h.radius_eq, show E.t = E'.t + l by linarith [h.time]]
  rcases h.directions with hd | hd
  · rw [hd]
    refine ⟨E.direction m + E'.t, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, ray_re, ray_im,
        sin_add, sin_sub, cos_add, cos_sub] <;> ring
    · rw [abs_of_neg (by linarith [E'.ht.1])]; ring
    · rw [abs_of_neg (by linarith [E'.ht.1, h.step.1])]; ring
  · rw [hd]
    refine ⟨E.direction m - E'.t, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, ray_re, ray_im,
        sin_add, sin_sub, cos_add, cos_sub] <;> ring
    · rw [sub_sub_cancel, abs_of_pos E'.ht.1]
    · rw [abs_of_pos (by linarith [E'.ht.1, h.step.1])]; ring

theorem third_length :
    dist (E.moving m).p (E'.moving m).p = 2 * E.radius * sin l := by
  obtain ⟨ψ, he, _⟩ := h.third_ray
  rw [dist_eq_norm, he, norm_ray (mul_pos (by have := E.radius_pos; positivity)
    (sin_pos_on_cap h.cap))]

theorem angles :
    let X := (E.moving m).p
    let Y := (E'.moving m).p
    let Q := (E.fixed m).p
    ∠ X Q Y = l ∧ ∠ Q X Y = E.t - l ∧ ∠ Q Y X = π - E.t := by
  obtain ⟨ψ, he, h₁, h₂⟩ := h.third_ray
  have h₀ : |E.direction m - E'.direction m| = l := by
    rcases h.directions with hd | hd
    · rw [hd, sub_sub_cancel, abs_of_pos h.step.1]
    · rw [abs_sub_comm, hd, add_sub_cancel_left, abs_of_pos h.step.1]
  have hr := E'.pivot_ray m
  rw [h.pivot] at hr
  have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) E.radius_pos) (sin_pos_on_cap h.cap)
  dsimp only [EuclideanGeometry.angle, vsub_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [E.pivot_ray, hr]
    exact angle_ray E.hD E'.hD h.cap h₀
  · rw [← neg_sub (E.moving m).p, ← neg_sub (E.moving m).p, angle_neg_neg,
      E.pivot_ray, he, ← h.time]
    exact angle_ray E.hD hp E'.ht h₁
  · rw [← neg_sub (E'.moving m).p, angle_neg_left, hr, he, angle_ray E'.hD hp E.ht h₂]

theorem opposite_angle_order {F F' : IndexedEdge} {n : Moving} {k : ℝ}
    (g : Replacement F F' n k) :
    ∠ (E.fixed m).p (E.moving m).p (E'.moving m).p +
      ∠ (F.fixed n).p (F'.moving n).p (F.moving n).p ≤ π ↔ E'.t ≤ F.t := by
  rw [h.angles.2.1, g.angles.2.2, h.time]
  constructor <;> intro he <;> linarith

end Replacement
end DelaunayDirect.EndRegions
