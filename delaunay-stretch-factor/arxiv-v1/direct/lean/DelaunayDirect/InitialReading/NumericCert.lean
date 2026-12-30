module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Definitions
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect.InitialReading

open Real Set WeakPrice.IntegratedErrors
open scoped ContDiff

def bias (τ k : ℝ) : ℝ := k * (100 - 43 * τ ^ 2) / 108

def R (τ k : ℝ) : ℝ := (1 + bias τ k) / 2

def s (τ : ℝ) : ℝ := (1 + τ ^ 2) / 2
def δ (τ : ℝ) : ℝ := (1 - τ ^ 2) / 2

def d (τ k y : ℝ) : ℝ := τ * (1 - R τ k * y)

def InCone (a b r : ℝ) : Prop :=
  0 ≤ r ∧ a ^ 2 + (max b 0) ^ 2 ≤ (639 / 400 : ℝ) ^ 2 * r ^ 2

structure PolynomialData where
  polyP : MvPolynomial (Fin 2) ℝ
  polyJ : MvPolynomial (Fin 2) ℝ
  polyE : MvPolynomial (Fin 3) ℝ
  polyG : MvPolynomial (Fin 3) ℝ
  polyV : MvPolynomial (Fin 3) ℝ
  polyH : MvPolynomial (Fin 3) ℝ

namespace PolynomialData

variable (D : PolynomialData)

def P (τ k : ℝ) := MvPolynomial.eval ![τ, k] D.polyP
def J (k x : ℝ) := MvPolynomial.eval ![k, x] D.polyJ
def E (τ k x : ℝ) := MvPolynomial.eval ![τ, k, x] D.polyE
def G (τ k y : ℝ) := MvPolynomial.eval ![τ, k, y] D.polyG
def V (τ k y : ℝ) := MvPolynomial.eval ![τ, k, y] D.polyV
def H (τ k y : ℝ) := MvPolynomial.eval ![τ, k, y] D.polyH

def A (τ k y : ℝ) : ℝ :=
  k + (1 - τ) * (1 - bias τ k) * (27 / 25 + τ * D.P τ k) +
    τ * (1 - R τ k * y) * (D.J k (R τ k * y) + (1 - τ) * D.E τ k (R τ k * y)) +
    τ * (1 - τ) * (1 - y) * D.G τ k y

def f (τ k x : ℝ) : ℝ := x * D.A τ k (x / R τ k)

def Ay (τ k y : ℝ) := deriv (D.A τ k) y
def u (τ k y : ℝ) := D.A τ k y + y * D.Ay τ k y
def T (τ k y : ℝ) :=
  R τ k * deriv (fun r => D.A r k y) τ - y * deriv (fun r => R r k) τ * D.Ay τ k y
def K (τ k y : ℝ) :=
  R τ k * deriv (fun a => D.A τ a y) k - y * deriv (R τ) k * D.Ay τ k y

def vR (τ k y : ℝ) :=
  -s τ * D.T τ k y + (s τ + k * δ τ) * D.V τ k y + R τ k * y * δ τ * D.H τ k y

def W (τ k y : ℝ) :=
  s τ - δ τ * D.A τ k y + y * (-(τ * s τ) * D.T τ k y +
    (k * δ τ - s τ) * D.K τ k y - δ τ * (1 - R τ k * y) * D.Ay τ k y)

end PolynomialData

structure InitialNumericCert extends data : PolynomialData where
  P_even : ∀ τ k, data.P τ (-k) = data.P τ k
  J_reverse : ∀ k x, data.J (-k) (1 - x) = data.J k x
  E_reverse : ∀ τ k x, data.E τ (-k) (1 - x) = data.E τ k x
  J_odd : ∀ k x, data.J (-k) x = -data.J k x
  K_eq : ∀ τ k y, data.K τ k y = τ * data.V τ k y
  Ay_eq : ∀ τ k y, data.Ay τ k y = τ * data.H τ k y
  neg_T_pos : ∀ ⦃τ k y⦄, (τ, k, y) ∈ Q → 0 < -data.T τ k y
  V_pos : ∀ ⦃τ k y⦄, (τ, k, y) ∈ Q → 0 < data.V τ k y
  one_sub_fk_pos : ∀ ⦃τ k y⦄, (τ, k, y) ∈ Q → 0 < 1 - y * data.K τ k y
  fixed_cone : ∀ ⦃τ k y⦄, (τ, k, y) ∈ Q →
    InCone (R τ k * data.u τ k y) (data.vR τ k y) (R τ k)
  moving_cone : ∀ ⦃τ k y⦄, (τ, k, y) ∈ Q →
    InCone (d τ k y * data.u τ k y) (data.W τ k y) (d τ k y)

variable {τ k x : ℝ}

theorem price : (639 / 400 : ℝ) ∈ Icc 1 2 := by norm_num

theorem neg_mem (hk : k ∈ Icc (-1) 1) : -k ∈ Icc (-1) 1 :=
  ⟨neg_le_neg hk.2, neg_le.mp hk.1⟩

theorem bias_neg (τ k : ℝ) : bias τ (-k) = -bias τ k := by unfold bias; ring

theorem R_neg (τ k : ℝ) : R τ (-k) = 1 - R τ k := by rw [R, R, bias_neg]; ring

theorem R_bounds (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    R τ k ∈ Icc (1 / 27) (26 / 27) := by
  have ht : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
  have hb : |bias τ k| ≤ 25 / 27 := by
    rw [bias, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ 100 - 43 * τ ^ 2 by linarith)]
    norm_num
    nlinarith [abs_le.mpr hk, abs_nonneg k, sq_nonneg τ,
      mul_nonneg (abs_nonneg k) (sq_nonneg τ)]
  unfold R
  constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]

theorem R_pos (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) : 0 < R τ k :=
  lt_of_lt_of_le (by norm_num) (R_bounds hτ hk).1

theorem rescale_mem (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (hx : x ∈ Icc 0 (R τ k)) :
    (τ, k, x / R τ k) ∈ Q :=
  ⟨hτ, hk, div_nonneg hx.1 (R_pos hτ hk).le, (div_le_one (R_pos hτ hk)).mpr hx.2⟩

namespace PolynomialData

private theorem smooth_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Params → Fin n → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (fun q => v q i)) :
    ContDiff ℝ ∞ (fun q => MvPolynomial.eval (v q) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hv i)

variable (D : PolynomialData)

theorem smooth_A : ContDiff ℝ ∞ (fun q : Params => D.A q.1 q.2.1 q.2.2) := by
  have hp : ContDiff ℝ ∞ (fun q : Params => D.P q.1 q.2.1) := by
    apply smooth_eval; intro i; fin_cases i <;> simp <;> fun_prop
  have hj : ContDiff ℝ ∞ (fun q : Params => D.J q.2.1 (R q.1 q.2.1 * q.2.2)) := by
    apply smooth_eval; intro i; fin_cases i <;> simp [R, bias] <;> fun_prop
  have he : ContDiff ℝ ∞ (fun q : Params => D.E q.1 q.2.1 (R q.1 q.2.1 * q.2.2)) := by
    apply smooth_eval; intro i; fin_cases i <;> simp [R, bias] <;> fun_prop
  have hg : ContDiff ℝ ∞ (fun q : Params => D.G q.1 q.2.1 q.2.2) := by
    apply smooth_eval; intro i; fin_cases i <;> simp <;> fun_prop
  unfold A
  have hb : ContDiff ℝ ∞ (fun q : Params => bias q.1 q.2.1) := by unfold bias; fun_prop
  have hr : ContDiff ℝ ∞ (fun q : Params => R q.1 q.2.1) := by unfold R; fun_prop
  fun_prop

theorem smoothAt_f (hR : R τ k ≠ 0) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun q : Params => D.f q.1 q.2.1 q.2.2) (τ, k, x) := by
  have hr : ContDiffAt ℝ ∞ (fun q : Params => R q.1 q.2.1) (τ, k, x) := by
    unfold R bias; fun_prop
  have hy := contDiffAt_snd.snd.div hr hR
  exact contDiffAt_snd.snd.mul (D.smooth_A.contDiffAt.comp _
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hy)))

theorem f_one (hk : k ∈ Icc (-1) 1) (x : ℝ) :
    D.f 1 k x = x * k + x * (1 - x) * D.J k x := by
  have hR := (R_pos (right_mem_Icc.mpr zero_le_one) hk).ne'
  simp only [f, A, mul_div_cancel₀ _ hR, sub_self, zero_mul, mul_zero, add_zero, one_mul]
  ring

end PolynomialData

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem f_switch (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    C.f τ k (R τ k) = k + C.f τ (-k) (1 - R τ k) := by
  rw [← R_neg, PolynomialData.f, PolynomialData.f, div_self (R_pos hτ hk).ne',
    div_self (R_pos hτ (neg_mem hk)).ne']
  simp only [PolynomialData.A, mul_one, sub_self, mul_zero, zero_mul, add_zero, R_neg,
    bias_neg, C.P_even, C.J_reverse, C.E_reverse]
  unfold R
  ring

def upper (τ k x : ℝ) : ℝ :=
  if x ≤ R τ k then C.f τ k x else k + C.f τ (-k) (1 - x)

theorem upper_of_le (hx : x ≤ R τ k) : C.upper τ k x = C.f τ k x := ite_eq_left hx

theorem upper_of_ge (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (hx : R τ k ≤ x) :
    C.upper τ k x = k + C.f τ (-k) (1 - x) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [C.upper_of_le le_rfl, C.f_switch hτ hk]
  · exact ite_eq_right h.not_ge

theorem upper_left (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) : C.upper τ k 0 = 0 := by
  rw [C.upper_of_le (R_pos hτ hk).le]
  simp [PolynomialData.f]

theorem upper_reverse (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (x : ℝ) :
    C.upper τ k x = k + C.upper τ (-k) (1 - x) := by
  rcases le_total x (R τ k) with hx | hx
  · have h : R τ (-k) ≤ 1 - x := by rw [R_neg]; exact sub_le_sub_left hx _
    rw [C.upper_of_le hx, C.upper_of_ge hτ (neg_mem hk) h, neg_neg, sub_sub_cancel]
    ring
  · have h : 1 - x ≤ R τ (-k) := by rw [R_neg]; exact sub_le_sub_left hx _
    rw [C.upper_of_ge hτ hk hx, C.upper_of_le h]

theorem upper_one (hk : k ∈ Icc (-1) 1) (x : ℝ) :
    C.upper 1 k x = x * k + x * (1 - x) * C.J k x := by
  unfold upper
  split
  · exact C.f_one hk x
  · rw [C.f_one (neg_mem hk), C.J_reverse]
    ring

end InitialNumericCert

variable {t : ℝ}

def tau (t : ℝ) : ℝ := (1 - t) / t

theorem tau_mem (ht : t ∈ Icc (1 / 2) 1) : tau t ∈ Icc 0 1 := by
  have h : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  exact ⟨div_nonneg (sub_nonneg.mpr ht.2) h.le, (div_le_one h).mpr (by linarith [ht.1])⟩

theorem reflect_mem (ht : t ∈ Icc 0 (1 / 2)) : 1 - t ∈ Icc (1 / 2) 1 :=
  ⟨by linarith [ht.2], sub_le_self _ ht.1⟩

theorem φ_reflect (t : ℝ) : φ (1 - t) = π - φ t := by
  rw [φ, φ, show 2 * (1 - t) - 1 = -(2 * t - 1) by ring, arctan_neg]
  ring

namespace InitialNumericCert

variable (C : InitialNumericCert)

def g (q : Params) : ℝ :=
  if 1 / 2 ≤ q.1 then C.upper (tau q.1) q.2.1 q.2.2
  else -C.upper (tau (1 - q.1)) (-q.2.1) q.2.2

theorem join (hk : k ∈ Icc (-1) 1) (x : ℝ) :
    C.upper (tau (1 / 2)) k x = -C.upper (tau (1 - 1 / 2)) (-k) x := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show tau (1 / 2) = 1 by norm_num [tau],
    C.upper_one hk, C.upper_one (neg_mem hk), C.J_odd]
  ring

theorem g_upper (ht : 1 / 2 ≤ t) : C.g (t, k, x) = C.upper (tau t) k x := ite_eq_left ht

theorem g_lower (ht : t ≤ 1 / 2) (hk : k ∈ Icc (-1) 1) :
    C.g (t, k, x) = -C.upper (tau (1 - t)) (-k) x := by
  rcases ht.eq_or_lt with rfl | h
  · rw [C.g_upper le_rfl, C.join hk]
  · exact ite_eq_right h.not_ge

theorem g_reflect (hk : k ∈ Icc (-1) 1) (t x : ℝ) :
    C.g (t, k, x) = -C.g (1 - t, -k, x) := by
  rcases le_total t (1 / 2) with h | h
  · rw [C.g_lower h hk, C.g_upper (show 1 / 2 ≤ 1 - t by linarith)]
  · rw [C.g_upper h, C.g_lower (show 1 - t ≤ 1 / 2 by linarith) (neg_mem hk),
      sub_sub_cancel, neg_neg, neg_neg]

theorem left ⦃t k : ℝ⦄ (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) : C.g (t, k, 0) = 0 := by
  rcases le_total (1 / 2) t with h | h
  · rw [C.g_upper h, C.upper_left (tau_mem ⟨h, ht.2⟩) hk]
  · rw [C.g_lower h hk, C.upper_left (tau_mem (reflect_mem ⟨ht.1, h⟩)) (neg_mem hk), neg_zero]

theorem reverse ⦃t k x : ℝ⦄ (hq : (t, k, x) ∈ Q) :
    C.g (t, k, x) = k + C.g (t, -k, 1 - x) := by
  rcases le_total (1 / 2) t with h | h
  · rw [C.g_upper h, C.g_upper h, C.upper_reverse (tau_mem ⟨h, hq.1.2⟩) hq.2.1]
  · rw [C.g_lower h hq.2.1, C.g_lower h (neg_mem hq.2.1),
      C.upper_reverse (tau_mem (reflect_mem ⟨hq.1.1, h⟩)) (neg_mem hq.2.1), neg_neg]
    ring

theorem right ⦃t k : ℝ⦄ (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) : C.g (t, k, 1) = k := by
  rw [C.reverse ⟨ht, hk, right_mem_Icc.mpr zero_le_one⟩, sub_self, C.left ht (neg_mem hk), add_zero]

private theorem continuousOn_if_le {a b F G : Params → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hF : ContinuousOn F (Q ∩ {q | a q ≤ b q})) (hG : ContinuousOn G (Q ∩ {q | b q ≤ a q}))
    (hFG : ∀ q ∈ Q, a q = b q → F q = G q) :
    ContinuousOn (fun q => if a q ≤ b q then F q else G q) Q := by
  refine ContinuousOn.if (fun q hq => hFG q hq.1 (frontier_le_subset_eq ha hb hq.2)) ?_ ?_
  · rwa [closure_le_eq ha hb]
  · simp only [not_le]
    exact hG.mono (inter_subset_inter_right _ (closure_lt_subset_le hb ha))

theorem continuousOn_upper : ContinuousOn (fun q : Params => C.upper q.1 q.2.1 q.2.2) Q := by
  have hf : ContinuousOn (fun q : Params => C.f q.1 q.2.1 q.2.2) Q :=
    fun q hq => (C.smoothAt_f (R_pos hq.1 hq.2.1).ne' _).continuousAt.continuousWithinAt
  have hr : Continuous (fun q : Params => R q.1 q.2.1) := by unfold R bias; fun_prop
  unfold upper
  refine continuousOn_if_le continuous_snd.snd hr (hf.mono inter_subset_left) ?_ ?_
  · refine continuous_snd.fst.continuousOn.add (hf.comp'
      (f := fun q : Params => (q.1, -q.2.1, 1 - q.2.2)) (by fun_prop) ?_)
    exact fun q hq => ⟨hq.1.1, neg_mem hq.1.2.1, Icc.one_sub_mem hq.1.2.2⟩
  · intro q hq he
    rw [he, C.f_switch hq.1 hq.2.1]

end InitialNumericCert

end DelaunayDirect.InitialReading
