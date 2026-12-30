import DelaunayDirect.EndRegions.StoppingPrice

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

structure IndexedPoint where
  index : ℕ
  p : ℂ
  f : ℝ

def IndexedPoint.g (X : IndexedPoint) (C : ℝ) := X.f - C * X.p.re

inductive Moving where
  | A | B

def ray (D φ : ℝ) : ℂ := D * Complex.exp (φ * Complex.I)

lemma ray_re (D φ : ℝ) : (ray D φ).re = D * cos φ := by simp [ray]
lemma ray_im (D φ : ℝ) : (ray D φ).im = D * sin φ := by simp [ray]

lemma norm_ray {D : ℝ} (hD : 0 < D) (φ : ℝ) : ‖ray D φ‖ = D := by
  rw [ray, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hD]

structure IndexedEdge where
  A : IndexedPoint
  B : IndexedPoint
  seen : Finset ℕ
  seenA : A.index ∈ seen
  seenB : B.index ∈ seen
  distinct : A.index ≠ B.index
  D : ℝ
  φ : ℝ
  t : ℝ
  vector : A.p - B.p = ray D φ
  hD : 0 < D
  hφ : φ ∈ Icc 0 π
  ht : t ∈ Ioc 0 bCap
  label : (A.f - B.f) / D ∈ Icc (-1) 1

namespace IndexedEdge
variable (E : IndexedEdge)

def moving : Moving → IndexedPoint
  | .A => E.A
  | .B => E.B

def fixed : Moving → IndexedPoint
  | .A => E.B
  | .B => E.A

def z := (E.A.f - E.B.f) / E.D
def u := E.φ - E.t
def v := E.φ + E.t
def α := E.φ + E.z * sin E.t
def radius := E.D / (2 * sin E.t)
def center := E.B.p + ray E.radius (E.u + π / 2)

def price {M : MatchingRootBounds} (P : ProfileBounds M) :=
  E.B.g M.C_circ + E.D * W P E.φ E.z E.t

lemma hz : E.z ∈ Icc (-1) 1 := E.label
lemma distance : dist E.A.p E.B.p = E.D := by rw [dist_eq_norm, E.vector, norm_ray E.hD]
lemma radius_pos : 0 < E.radius := div_pos E.hD (mul_pos (by norm_num) (sin_pos_on_cap E.ht))

lemma length_eq : E.D = 2 * E.radius * sin E.t := by
  have hs := (sin_pos_on_cap E.ht).ne'
  unfold radius
  field_simp

lemma d_eq : E.z * sin E.t = (E.A.f - E.B.f) / (2 * E.radius) := by
  have hd := E.hD.ne'
  have hs := (sin_pos_on_cap E.ht).ne'
  unfold z radius
  field_simp

lemma center_re : E.center.re = E.B.p.re - E.radius * sin E.u := by
  rw [center, Complex.add_re, ray_re, cos_add_pi_div_two]
  ring

lemma center_A : E.center = E.A.p + ray E.radius (E.v + π / 2) := by
  rw [center, sub_eq_iff_eq_add.mp E.vector, E.length_eq]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, ray_re, ray_im, cos_add_pi_div_two,
      sin_add_pi_div_two] <;> simp only [u, v, sin_sub, sin_add, cos_sub, cos_add] <;> ring

lemma center_midpoint :
    E.center = (E.A.p + E.B.p) / 2 - ray (E.radius * cos E.t) (E.φ - π / 2) := by
  rw [eq_sub_iff_add_eq, eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), center,
    sub_eq_iff_eq_add.mp E.vector, E.length_eq]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, ray_re, ray_im, cos_add_pi_div_two,
      sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two] <;>
    simp only [u, sin_sub, cos_sub] <;> ring

lemma center_dist : dist E.center E.A.p = E.radius ∧ dist E.center E.B.p = E.radius := by
  constructor
  · rw [dist_eq_norm, E.center_A, add_sub_cancel_left, norm_ray E.radius_pos]
  · rw [dist_eq_norm, center, add_sub_cancel_left, norm_ray E.radius_pos]

def ξ (E' : IndexedEdge) (m : Moving) :=
  ((E'.moving m).f - (E.moving m).f) / (2 * E.radius)

end IndexedEdge

structure Replacement (E E' : IndexedEdge) (m : Moving) (l : ℝ) : Prop where
  fresh : (E'.moving m).index ∉ E.seen
  history : E'.seen = insert (E'.moving m).index E.seen
  pivot : E'.fixed m = E.fixed m
  step : l ∈ Ioo 0 E.t
  time : E'.t = E.t - l
  length : E'.D = E.D * sin (E.t - l) / sin E.t
  turn : E'.φ = match m with
    | .A => E.φ - l
    | .B => E.φ + l
  change : |(E'.moving m).f - (E.moving m).f| ≤ E.D * sin l / sin E.t

namespace Replacement

variable {E E' : IndexedEdge} {m : Moving} {l : ℝ} (h : Replacement E E' m l)
include h

lemma cap : l ∈ Ioc 0 bCap := ⟨h.step.1, h.step.2.le.trans E.ht.2⟩

lemma radius_eq : E'.radius = E.radius := by
  have ht := (sin_pos_on_cap E.ht).ne'
  have hs := (sin_pos_on_cap E'.ht).ne'
  rw [IndexedEdge.radius, h.length, ← h.time, IndexedEdge.radius]
  field_simp

lemma center_eq : E'.center = E.center := by
  have hp := h.pivot
  have hf := h.turn
  cases m with
  | A =>
    change E'.B = E.B at hp
    have hu : E'.u = E.u := by simp only [IndexedEdge.u, hf, h.time]; ring
    rw [IndexedEdge.center, hp, h.radius_eq, hu, IndexedEdge.center]
  | B =>
    change E'.A = E.A at hp
    have hv : E'.v = E.v := by simp only [IndexedEdge.v, hf, h.time]; ring
    rw [E'.center_A, hp, h.radius_eq, hv, E.center_A]

theorem circumcenter :
    dist E.center E.A.p = E.radius ∧ dist E.center E.B.p = E.radius ∧
      dist E.center (E'.moving m).p = E.radius := by
  refine ⟨E.center_dist.1, E.center_dist.2, ?_⟩
  rw [← h.center_eq, ← h.radius_eq]
  cases m with
  | A => exact E'.center_dist.1
  | B => exact E'.center_dist.2

end Replacement
end DelaunayDirect.EndRegions
