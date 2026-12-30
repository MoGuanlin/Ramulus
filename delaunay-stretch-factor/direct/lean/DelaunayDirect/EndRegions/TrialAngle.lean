import DelaunayDirect.EndRegions.ProfilePieces
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

lemma bCap_lt_half_pi : bCap < π / 2 := by
  unfold bCap
  linarith [pi_gt_d4]

variable {x q φ z σ : ℝ}

lemma cos_pos_on_cap (hx : x ∈ Icc 0 bCap) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le hx.1,
    hx.2.trans_lt bCap_lt_half_pi⟩

lemma sin_pos_on_cap (hx : x ∈ Ioc 0 bCap) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (bCap_lt_half_pi.trans (by linarith [pi_pos])))

private lemma add_sin_strictMono : StrictMono (fun x : ℝ => x + sin x) := by
  intro x y hxy
  have hp : 0 < (y - x) / 2 := by linarith
  have hs := abs_sin_lt_abs hp.ne'
  rw [abs_of_pos hp] at hs
  have h : |sin y - sin x| < y - x := by
    rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |sin ((y - x) / 2)| * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
      _ < _ := by linarith
  change x + sin x < y + sin y
  linarith [(abs_lt.mp h).1]

private def addSinIso : ℝ ≃o ℝ :=
  add_sin_strictMono.orderIsoOfSurjective _ fun q => by
    have hc : Continuous (fun x : ℝ => x + sin x) := continuous_id.add continuous_sin
    have hq : q ∈ Icc (q - 1 + sin (q - 1)) (q + 1 + sin (q + 1)) :=
      ⟨by linarith [sin_le_one (q - 1)], by linarith [neg_one_le_sin (q + 1)]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : q - 1 ≤ q + 1) hc.continuousOn hq
    exact ⟨x, hx⟩

def e : ℝ → ℝ := addSinIso.symm

lemma e_add_sin (q : ℝ) : e q + sin (e q) = q := addSinIso.apply_symm_apply q

lemma e_of_add_sin (x : ℝ) : e (x + sin x) = x := addSinIso.symm_apply_apply x

lemma e_zero : e 0 = 0 := by simpa using e_of_add_sin 0

lemma e_strictMono : StrictMono e := addSinIso.symm.strictMono

lemma e_continuous : Continuous e := addSinIso.symm.continuous

lemma e_mem (hq : q ∈ Icc 0 (bCap + sin bCap)) : e q ∈ Icc 0 bCap :=
  ⟨e_zero.ge.trans (e_strictMono.monotone hq.1),
    (e_strictMono.monotone hq.2).trans_eq (e_of_add_sin bCap)⟩

lemma e_hasDerivAt (hq : q ∈ Icc 0 (bCap + sin bCap)) :
    HasDerivAt e (1 / (1 + cos (e q))) q := by
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse e_continuous.continuousAt
    ((hasDerivAt_id' (e q)).add (hasDerivAt_sin (e q)))
    (by linarith [cos_pos_on_cap (e_mem hq)]) (Filter.Eventually.of_forall e_add_sin)

lemma e_lipschitz : LipschitzOnWith 1 e (Icc 0 (bCap + sin bCap)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y hy x hx (le_of_not_ge h)
  have he := e_strictMono.monotone h
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (e_mem hx).1)
    ((e_mem hy).2.trans bCap_lt_half_pi.le) he
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr he),
    abs_of_nonpos (sub_nonpos.mpr h), NNReal.coe_one, one_mul]
  linarith [e_add_sin x, e_add_sin y]

def j (z σ : ℝ) := e (σ + z * sin σ)
def r (φ z σ : ℝ) := φ - σ + j z σ

lemma j_add_sin (z σ : ℝ) : j z σ + sin (j z σ) = σ + z * sin σ := e_add_sin _

lemma r_eq (φ z σ : ℝ) : r φ z σ = φ + z * sin σ - sin (j z σ) := by
  unfold r
  linarith [j_add_sin z σ]

lemma j_one (σ : ℝ) : j 1 σ = σ := by rw [j, one_mul, e_of_add_sin]

lemma r_one (φ σ : ℝ) : r φ 1 σ = φ := by rw [r, j_one, sub_add_cancel]

lemma j_strictMono (hs : σ ∈ Ioc 0 bCap) : StrictMono (fun z => j z σ) :=
  fun _ _ h => e_strictMono (add_lt_add_right (mul_lt_mul_of_pos_right h (sin_pos_on_cap hs)) _)

lemma r_strictMono (φ : ℝ) (hs : σ ∈ Ioc 0 bCap) : StrictMono (fun z => r φ z σ) :=
  fun _ _ h => add_lt_add_right (j_strictMono hs h) _

lemma j_bounds (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) : 0 < j z σ ∧ j z σ ≤ σ := by
  have hq : 0 < σ + z * sin σ := by
    linarith [sin_lt hs.1, mul_le_mul_of_nonneg_right hz.1 (sin_pos_on_cap hs).le]
  exact ⟨e_zero.ge.trans_lt (e_strictMono hq),
    ((j_strictMono hs).monotone hz.2).trans_eq (j_one σ)⟩

lemma j_mem (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) : j z σ ∈ Ioc 0 bCap :=
  ⟨(j_bounds hz hs).1, (j_bounds hz hs).2.trans hs.2⟩

lemma r_mem (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    r φ z σ ∈ Icc (-bCap) π := by
  unfold r
  constructor <;> linarith [j_bounds hz hs, hφ.1, hφ.2, hs.2]

lemma j_input_mem (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    σ + z * sin σ ∈ Icc 0 (bCap + sin bCap) := by
  have hj := j_mem hz hs
  rw [← j_add_sin]
  exact ⟨add_nonneg hj.1.le (sin_pos_on_cap hj).le, add_sin_strictMono.monotone hj.2⟩

lemma j_hasDerivAt (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    HasDerivAt (fun ζ => j ζ σ) (sin σ / (1 + cos (j z σ))) z := by
  have hd := ((hasDerivAt_id' z).mul_const (sin σ)).const_add σ
  rw [one_mul] at hd
  rw [div_eq_inv_mul, ← one_div]
  exact (e_hasDerivAt (j_input_mem hz hs)).comp_of_eq z hd rfl

lemma r_hasDerivAt (φ : ℝ) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    HasDerivAt (fun ζ => r φ ζ σ) (sin σ / (1 + cos (j z σ))) z :=
  (j_hasDerivAt hz hs).const_add (φ - σ)

end DelaunayDirect.EndRegions
