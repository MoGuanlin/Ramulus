import DelaunayDirect.SignChanges.Stationary
import DelaunayDirect.SignChanges.NecessaryActivity

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

def faceZ (A t φ : ℝ) :=
  (sin t + cos t * (cos A / sin A)) * sin φ + cos t * sin (A - t) / sin A * cos φ

namespace ExitSegment

variable {a b : ℝ} (S : ExitSegment a b)

def p (q : ℝ) := sin (S.f q) / sin (S.A q)

theorem dp {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt S.p (kappa (S.A q) (S.f q) (S.j q) / sin (S.A q) ^ 2 * a) (Icc 0 1) q := by
  have hA : HasDerivWithinAt S.A a (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hf : HasDerivWithinAt S.f (S.j q * a) (Icc 0 1) q := S.df q hq
  refine (hf.sin.div hA.sin (S.hs q hq)).congr_deriv ?_
  unfold kappa
  ring

def E₀ (C t q : ℝ) := faceBase C t (S.r q) (S.p q) (S.G q) (S.g q)

def EA₀ (C t q : ℝ) :=
  -(1 - cos t) * C * sin (S.r q + t) * (1 - S.j q) +
    2 * cos t * kappa (S.A q) (S.f q) (S.j q) * (S.G q + sin t * S.g q) / sin (S.A q) ^ 2

def Ey₀ (C t q : ℝ) :=
  -(1 - cos t) * C * sin (S.r q + t) + 2 * cos t * S.p q * (S.g q + sin t * S.gg q)

def Et₀ (C t q : ℝ) :=
  -sin t * (1 + C * cos (S.r q + t)) + (1 - cos t) * C * sin (S.r q + t) +
    2 * S.p q * (-sin t * S.G q + (cos t ^ 2 - sin t ^ 2) * S.g q)

theorem dE₀_time (C : ℝ) {t : ℝ → ℝ} {d q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : HasDerivAt t d q) (hg : HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
    HasDerivWithinAt (fun x => S.E₀ C (t x) x)
      (S.EA₀ C (t q) q * a + S.Ey₀ C (t q) q * b + S.Et₀ C (t q) q * d) (Icc 0 1) q := by
  have h := ht.hasDerivWithinAt (s := Icc 0 1)
  have h₁ := (h.cos.const_sub 1).neg.mul ((((S.dr hq).add h).cos.const_mul C).const_add 1)
  have h₂ := ((h.cos.const_mul 2).mul (S.dp hq)).mul ((S.dG q hq).add (h.sin.mul hg))
  refine (h₁.add h₂).congr_deriv ?_
  simp only [EA₀, Ey₀, Et₀, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  ring

theorem dE₀ (C t : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hg : HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
    HasDerivWithinAt (S.E₀ C t) (S.EA₀ C t q * a + S.Ey₀ C t q * b) (Icc 0 1) q := by
  simpa only [mul_zero, add_zero] using S.dE₀_time C hq (hasDerivAt_const q t) hg

theorem cp : ContinuousOn S.p (Icc 0 1) := HasDerivWithinAt.continuousOn fun _ => S.dp
theorem cr : ContinuousOn S.r (Icc 0 1) := HasDerivWithinAt.continuousOn fun _ => S.dr

variable {ξ η : ℝ} (Q : ExitSegment (-ξ) η)

structure Smooth : Prop where
  cgg : ContinuousOn Q.gg (Icc 0 1)
  dg : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt Q.g (Q.gg q * η) (Icc 0 1) q

attribute [local fun_prop] cA cf cj cjp cG cg cr cp

def stationTrace (h : Q.Smooth) : CornerTrace ξ η where
  val := Q.H₀
  dA := Q.DA
  dy := Q.Dy
  cont := by
    unfold H₀ stationBase
    fun_prop
  contA := by
    unfold DA
    dsimp only
    fun_prop
  contY := by
    have := h.cgg
    unfold Dy kappa ell
    fun_prop
  slope := fun q hq =>
    ((Q.dH₀ (Ioo_subset_Icc_self hq) (h.dg q hq)).hasDerivAt
      (Icc_mem_nhds hq.1 hq.2)).congr_deriv (by ring)

def faceTrace (h : Q.Smooth) (C t : ℝ) : CornerTrace ξ η where
  val := Q.E₀ C t
  dA := Q.EA₀ C t
  dy := Q.Ey₀ C t
  cont := by
    unfold E₀ faceBase
    fun_prop
  contA := by
    unfold EA₀ kappa
    have hn (q) (hq : q ∈ Icc (0 : ℝ) 1) : sin (Q.A q) ^ 2 ≠ 0 := pow_ne_zero _ (Q.hs q hq)
    fun_prop (disch := exact hn)
  contY := by
    have := h.cgg
    unfold Ey₀
    fun_prop
  slope := fun q hq =>
    ((Q.dE₀ C t (Ioo_subset_Icc_self hq) (h.dg q hq)).hasDerivAt
      (Icc_mem_nhds hq.1 hq.2)).congr_deriv (by ring)

def E (C t φ q : ℝ) :=
  S.E₀ C t q + C * (1 - cos (S.r q - φ)) * faceZ (S.A q) t φ

variable (M : MatchingRootBounds) (P : ProfileBounds M)
local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem corner_face_nonneg {φ u t cotσ : ℝ} (h : Q.Smooth)
    (hA : Q.A₀ = π - T) (hy : Q.y₀ = T) (hf : Q.f 0 = T)
    (hG : Q.G 0 = G_of C P.V_ext T) (hg : Q.g 0 = C * sin T + odeRHS C T (P.V_ext T))
    (ht : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000))
    (hξ : ξ ∈ Icc 0 cornerEps) (hη : η ∈ Icc 0 (2 * cornerEps))
    (hr : π - T - (Q.A 1 - Q.f 1) - T ∈ Icc 0 (ξ ^ 2))
    (hφ : |φ - T| ≤ 10 * cornerEps) (hu : |u| ≤ sin φ)
    (ha : CornerAngles (cos (Q.A 1) / sin (Q.A 1)) cotσ (sin φ))
    (hgap : 0 < cornerGap T (π - T - (Q.A 1 - Q.f 1)) φ u (cos (Q.A 1) / sin (Q.A 1)) cotσ)
    (hstat : Stationary C (Q.A 1) (Q.f 1) (Q.j 1) (Q.y 1) φ u (Q.G 1) (Q.g 1))
    (check : ∀ i ∈ Icc (0 : ℝ) 1, ∀ j ∈ Icc (0 : ℝ) 1,
      ∀ k ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      CornerSlopes C (sin φ) (faceZ (Q.A 1) t φ) (Q.DA i) (Q.Dy j) (Q.EA₀ C t k) (Q.Ey₀ C t l)) :
    0 ≤ Q.E C t φ 1 := by
  have hc : C ∈ Ioc 0 (8 / 5) := by
    have hl := M.hC_lo
    have hu' := M.hC_hi
    unfold C_lo15 at hl
    unfold C_hi15 at hu'
    constructor <;> linarith
  have hβ := P.hbeta_ext_min T ⟨le_rfl, by linarith [M.hr0_bounds.2]⟩
  rw [P.hV_ext_reg.1] at hβ
  have he : Q.r 1 = π - T - (Q.A 1 - Q.f 1) - η := by
    simp only [r, exitR, y, coord, hy, one_mul]
    ring
  obtain ⟨h₀, e₀, _⟩ := profile_contact M P ht
  unfold E
  rw [he]
  refine corner_nonneg (Q.stationTrace h) (Q.faceTrace h C t) hc ht hβ hξ hη hr hφ hu ha hgap
    ?_ ?_ ?_ check
  · change Q.H₀ 0 = 0
    simpa only [H₀, j, exitJ, A, coord, zero_mul, add_zero, hA, hf, hG, hg] using h₀
  · change Q.E₀ C t 0 = _
    simpa only [E₀, p, r, exitR, A, y, coord, zero_mul, add_zero, hA, hy, hf, hG, hg] using e₀
  · rw [← he]
    exact sub_eq_zero.mp hstat.zero

end ExitSegment

end

end DelaunayDirect.SignChanges
