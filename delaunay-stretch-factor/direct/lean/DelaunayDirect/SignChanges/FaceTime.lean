import DelaunayDirect.SignChanges.Centered
import DelaunayDirect.SignChanges.CornerFormulas

namespace DelaunayDirect.SignChanges

open Real Set

noncomputable section

def faceZA (A t φ : ℝ) :=
  cos t * (sin t * cos φ - sin φ) / sin A ^ 2

def faceZφ (A t φ : ℝ) :=
  (sin t + cos t * (cos A / sin A)) * cos φ - cos t * sin (A - t) / sin A * sin φ

def faceZt (A t φ : ℝ) :=
  (cos t - sin t * (cos A / sin A)) * sin φ +
    (-2 * sin t * cos t - (cos t ^ 2 - sin t ^ 2) * (cos A / sin A)) * cos φ

private theorem faceN_eq {A : ℝ} (t : ℝ) (hs : sin A ≠ 0) :
    cos t * sin (A - t) / sin A = cos t * cos t - sin t * cos t * (cos A / sin A) := by
  rw [sin_sub]
  field_simp

namespace ExitSegment

variable {a b : ℝ} (S : ExitSegment a b)

theorem dZ {φ t : ℝ → ℝ} {p d q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hφ : HasDerivAt φ p q) (ht : HasDerivAt t d q) :
    HasDerivWithinAt (fun x => faceZ (S.A x) (t x) (φ x))
      (faceZA (S.A q) (t q) (φ q) * a + faceZφ (S.A q) (t q) (φ q) * p +
        faceZt (S.A q) (t q) (φ q) * d) (Icc 0 1) q := by
  have hA : HasDerivWithinAt S.A a (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hk : HasDerivWithinAt (fun x => cos (S.A x) / sin (S.A x))
      (-a / sin (S.A q) ^ 2) (Icc 0 1) q := by
    refine (hA.cos.div hA.sin (S.hs q hq)).congr_deriv ?_
    congr 1
    linarith only [congrArg (fun x => x * a) (sin_sq_add_cos_sq (S.A q))]
  have hp := hφ.hasDerivWithinAt (s := Icc 0 1)
  have h := ht.hasDerivWithinAt (s := Icc 0 1)
  have hm := h.sin.add (h.cos.mul hk)
  have hn := (h.cos.mul h.cos).sub ((h.sin.mul h.cos).mul hk)
  refine (((hm.mul hp.sin).add (hn.mul hp.cos)).congr_deriv ?_).congr_of_mem ?_ hq
  · simp only [faceZA, faceZφ, faceZt, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      faceN_eq (A := S.A q) (t q) (S.hs q hq)]
    ring
  · intro x hx
    unfold faceZ
    rw [faceN_eq (A := S.A x) (t x) (S.hs x hx)]
    rfl

def EA (C t φ q : ℝ) :=
  S.EA₀ C t q + C * (-(1 - S.j q) * sin (S.r q - φ) * faceZ (S.A q) t φ +
    (1 - cos (S.r q - φ)) * faceZA (S.A q) t φ)

def Ey (C t φ q : ℝ) :=
  S.Ey₀ C t q - C * sin (S.r q - φ) * faceZ (S.A q) t φ

def Eφ (C t φ q : ℝ) :=
  C * (-sin (S.r q - φ) * faceZ (S.A q) t φ +
    (1 - cos (S.r q - φ)) * faceZφ (S.A q) t φ)

def Et (C t φ q : ℝ) :=
  S.Et₀ C t q + C * (1 - cos (S.r q - φ)) * faceZt (S.A q) t φ

theorem dE (C : ℝ) {φ t : ℝ → ℝ} {p d q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hφ : HasDerivAt φ p q) (ht : HasDerivAt t d q)
    (hg : HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
    HasDerivWithinAt (fun x => S.E C (t x) (φ x) x)
      (S.EA C (t q) (φ q) q * a + S.Ey C (t q) (φ q) q * b +
        S.Eφ C (t q) (φ q) q * p + S.Et C (t q) (φ q) q * d) (Icc 0 1) q := by
  have hΩ := ((S.dr hq).sub hφ.hasDerivWithinAt).cos.const_sub 1
  refine ((S.dE₀_time C hq ht hg).add ((hΩ.const_mul C).mul (S.dZ hq hφ ht))).congr_deriv ?_
  simp only [EA, Ey, Eφ, Et, Pi.sub_apply]
  ring

attribute [local fun_prop] cA cr cp cG cg in
theorem cE (C : ℝ) {φ t : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (ht : ContinuousOn t (Icc 0 1)) :
    ContinuousOn (fun q => S.E C (t q) (φ q) q) (Icc 0 1) := by
  unfold E E₀ faceBase faceZ
  fun_prop (disch := exact S.hs)

def timeForm (C l φ₀ t₀ p d q : ℝ) :=
  let φ := coord φ₀ p
  let t := coord t₀ d
  S.E C (t 0) (φ 0) 0 - l * S.H C φ 0 +
    (S.EA C (t q) (φ q) q - l * S.HA C (φ q) q) * a +
    (S.Ey C (t q) (φ q) q - l * S.Hy C (φ q) q) * b +
    (S.Eφ C (t q) (φ q) q - l * S.Hφ C (φ q) q) * p +
    S.Et C (t q) (φ q) q * d

theorem centered_E_mem (C R l φ₀ t₀ p d : ℝ) {K : Set ℝ} (hK : Convex ℝ K)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ R ∨ b = 0 →
      HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q)
    (hz : S.H C (coord φ₀ p) 1 = 0)
    (hb : ∀ q ∈ Ioo (0 : ℝ) 1, S.timeForm C l φ₀ t₀ p d q ∈ K) :
    S.E C (coord t₀ d 1) (coord φ₀ p 1) 1 ∈ K := by
  let φ := coord φ₀ p
  let t := coord t₀ d
  let U := fun q => S.E C (t q) (φ q) q - l * S.H C φ q
  have hp : ContinuousOn φ (Icc 0 1) := by unfold φ coord; fun_prop
  have ht : ContinuousOn t (Icc 0 1) := by unfold t coord; fun_prop
  have hc : ContinuousOn U (Icc 0 1) :=
    (S.cE C hp ht).sub (continuousOn_const.mul (S.cH C hp))
  suffices h : U 1 ∈ K by simpa only [U, t, φ, hz, mul_zero, sub_zero] using h
  apply segment_value_mem ((R - S.y₀) / b) hc hK
  intro q hq hn
  have hg := hd q hq (S.off_seam hn)
  have hE := S.dE C (Ioo_subset_Icc_self hq) (coord_deriv φ₀ p q) (coord_deriv t₀ d q) hg
  have hH := S.dH C (Ioo_subset_Icc_self hq) (coord_deriv φ₀ p q) hg
  refine ⟨_, ?_, (hE.sub (hH.const_mul l)).hasDerivAt (Icc_mem_nhds hq.1 hq.2)⟩
  convert hb q hq using 1
  dsimp only [U, t, φ, timeForm]
  ring

theorem centered_E (C R l φ₀ t₀ p d : ℝ)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ R ∨ b = 0 →
      HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q)
    (hz : S.H C (coord φ₀ p) 1 = 0)
    (hb : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < S.timeForm C l φ₀ t₀ p d q) :
    0 < S.E C (coord t₀ d 1) (coord φ₀ p 1) 1 :=
  S.centered_E_mem C R l φ₀ t₀ p d (convex_Ioi 0) hd hz hb

end ExitSegment

end

end DelaunayDirect.SignChanges
