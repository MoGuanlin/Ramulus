module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.LinearCombination

namespace DelaunayDirect.SaturatedTrials.GuardInverse

open Real Filter Topology Set Asymptotics
open scoped ContDiff

@[expose] public noncomputable section

variable {A r : ℝ}

def value (r a : ℝ) := a - r * sin a

theorem hasDerivAt_value (r a : ℝ) : HasDerivAt (value r) (1 - r * cos a) a :=
  (hasDerivAt_id' a).fun_sub ((hasDerivAt_sin a).const_mul r)

theorem denom_pos (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) : 0 < 1 - r * cos A := by
  have hc : |cos A| < 1 := by
    apply abs_lt.mpr
    constructor
    · simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hA.1.le le_rfl hA.2
    · simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hA.2.le hA.1
  rw [sub_pos]
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans_lt hc

def bracket (A : ℝ) := Ioo (A / 2) ((A + π) / 2)

private theorem mem_bracket (hA : A ∈ Ioo 0 π) : A ∈ bracket A :=
  ⟨half_lt_self hA.1, left_lt_add_div_two.mpr hA.2⟩

def solve (A : ℝ) (x : ℝ × ℝ) : ℝ :=
  Function.invFunOn (value x.1) (bracket A) x.2

private def Regular (A : ℝ) (x : ℝ × ℝ) :=
  ∀ a ∈ bracket A, 0 < 1 - x.1 * cos a

private theorem regular_near (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ x in 𝓝 (r, value r A), Regular A x := by
  have hsub : Icc (A / 2) ((A + π) / 2) ⊆ Ioo 0 π :=
    Icc_subset_Ioo (half_pos hA.1) (add_div_two_lt_right.mpr hA.2)
  have hp : ∀ᶠ x in 𝓝 (r, value r A), ∀ a ∈ Icc (A / 2) ((A + π) / 2),
      0 < 1 - x.1 * cos a := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro a ha
    have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => 1 - z.1.1 * cos z.2) := by fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (denom_pos (hsub ha) hr)
  exact hp.mono fun _ hx a ha => hx a (Ioo_subset_Icc_self ha)

private theorem Regular.mono {x : ℝ × ℝ} (h : Regular A x) :
    StrictMonoOn (value x.1) (bracket A) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun a _ => (hasDerivAt_value _ a).continuousAt.continuousWithinAt) ?_
  intro a ha
  rw [(hasDerivAt_value _ _).deriv]
  exact h _ (interior_subset ha)

theorem solve_self (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    solve A (r, value r A) = A :=
  (regular_near hA hr).self_of_nhds.mono.injOn.leftInvOn_invFunOn (mem_bracket hA)

theorem eventually_unique (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ y in 𝓝 ((r, value r A), A), value y.1.1 y.2 = y.1.2 → solve A y.1 = y.2 := by
  have hI : bracket A ∈ 𝓝 A := isOpen_Ioo.mem_nhds (mem_bracket hA)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (regular_near hA hr),
    continuous_snd.continuousAt.preimage_mem_nhds hI] with y hy ha he
  unfold solve
  rw [← he]
  exact (Regular.mono hy).injOn.leftInvOn_invFunOn ha

private theorem shrink {x : ℝ × ℝ} {a : ℝ} (hm : ∀ᶠ y in 𝓝 x, Regular A y)
    (ha : a ∈ bracket A) (he : value x.1 a = x.2) {s : Set ℝ} (hs : s ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, solve A y ∈ s ∧ value y.1 (solve A y) = y.2 := by
  obtain ⟨l, u, -, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (isOpen_Ioo.mem_nhds ha) hs)
  obtain ⟨hl, hu⟩ := Icc_mem_nhds_iff.mp hI
  have hlu := (hl.trans hu).le
  have hc (b : ℝ) : ContinuousAt (fun y : ℝ × ℝ => value y.1 b) x := by
    unfold value
    fun_prop
  have hlt := hm.self_of_nhds.mono (hsub (left_mem_Icc.mpr hlu)).1 ha hl
  have hgt := hm.self_of_nhds.mono ha (hsub (right_mem_Icc.mpr hlu)).1 hu
  rw [he] at hlt hgt
  filter_upwards [hm, (hc l).eventually_lt continuous_snd.continuousAt hlt,
    continuous_snd.continuousAt.eventually_lt (hc u) hgt] with y hy hyl hyu
  have hcont : ContinuousOn (value y.1) (Icc l u) :=
    fun b _ => (hasDerivAt_value _ b).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hbe⟩ := intermediate_value_Ioo hlu hcont (show y.2 ∈ _ from ⟨hyl, hyu⟩)
  obtain ⟨hbA, hbs⟩ := hsub (Ioo_subset_Icc_self hb)
  have hsol : solve A y = b := by
    unfold solve
    rw [← hbe]
    exact hy.mono.injOn.leftInvOn_invFunOn hbA
  rw [hsol]
  exact ⟨hbs, hbe⟩

private theorem nearby (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ x in 𝓝 (r, value r A), value x.1 (solve A x) = x.2 ∧
      0 < 1 - x.1 * cos (solve A x) ∧ ContinuousAt (solve A) x := by
  have hm := regular_near hA hr
  have ha := mem_bracket hA
  filter_upwards [eventually_eventually_nhds.mpr hm, shrink hm ha rfl
    (isOpen_Ioo.mem_nhds ha)] with x hx hs
  refine ⟨hs.2, hx.self_of_nhds _ hs.1, ?_⟩
  exact fun _ h => (shrink hx hs.1 hs.2 h).mono fun _ hy => hy.1

theorem eventually_solve (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ x in 𝓝 (r, value r A), solve A x - x.1 * sin (solve A x) = x.2 :=
  (nearby hA hr).mono fun _ h => h.1

def numerator (a : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  .snd ℝ ℝ ℝ + sin a • ContinuousLinearMap.fst ℝ ℝ ℝ

def differential (r a : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (1 - r * cos a)⁻¹ • numerator a

theorem differential_apply (r a dr du : ℝ) :
    differential r a (dr, du) = (du + sin a * dr) / (1 - r * cos a) :=
  inv_mul_eq_div _ _

private theorem implicit_derivative {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hc : ContinuousAt f x) (he : ∀ᶠ y in 𝓝 x, value y.1 (f y) = y.2)
    (hp : 0 < 1 - x.1 * cos (f x)) :
    HasFDerivAt f (differential x.1 (f x)) x := by
  let D (y : ℝ × ℝ) := 1 - y.1 * dslope sin (f x) (f y)
  have hD : ContinuousAt D x :=
    continuousAt_const.sub (continuous_fst.continuousAt.mul
      ((continuousAt_dslope_same.mpr (differentiable_sin (f x))).comp hc))
  have hDx : D x = 1 - x.1 * cos (f x) := by simp [D, Real.deriv_sin]
  have hn : D x ≠ 0 := hDx.symm ▸ hp.ne'
  have hd : ∀ᶠ y in 𝓝 x, f y - f x = (D y)⁻¹ * numerator (f x) (y - x) := by
    filter_upwards [he, hD.eventually_ne hn] with y hy hny
    rw [inv_mul_eq_div, eq_div_iff hny]
    have hx := he.self_of_nhds
    have hs := sub_smul_dslope sin (f x) (f y)
    rw [smul_eq_mul] at hs
    unfold value at hx hy
    change (f y - f x) * (1 - y.1 * dslope sin (f x) (f y)) =
      (y.2 - x.2) + sin (f x) * (y.1 - x.1)
    linear_combination hy - hx - y.1 * hs
  have hz : Tendsto (fun y => (D y)⁻¹ - (D x)⁻¹) (𝓝 x) (𝓝 0) := by
    simpa using (hD.inv₀ hn).tendsto.sub_const (D x)⁻¹
  have ho := ((isLittleO_one_iff ℝ).mpr hz).smul_isBigO ((numerator (f x)).isBigO_sub (𝓝 x) x)
  simp only [one_smul, smul_eq_mul] at ho
  refine HasFDerivAt.of_isLittleO (ho.congr' ?_ .rfl)
  filter_upwards [hd] with y hy
  rw [hy, hDx, sub_mul]
  rfl

private theorem deriv_near (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ x in 𝓝 (r, value r A), HasFDerivAt (solve A) (differential x.1 (solve A x)) x := by
  filter_upwards [nearby hA hr, eventually_eventually_nhds.mpr (eventually_solve hA hr)]
    with x hx he
  exact implicit_derivative hx.2.2 he hx.2.1

theorem hasFDerivAt_solve (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    HasFDerivAt (solve A) (differential r A) (r, value r A) := by
  simpa only [solve_self hA hr] using (deriv_near hA hr).self_of_nhds

theorem eventually_smooth (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ∀ᶠ x in 𝓝 (r, value r A), ContDiffAt ℝ ∞ (solve A) x := by
  filter_upwards [nearby hA hr, eventually_eventually_nhds.mpr (deriv_near hA hr)] with x hx hd
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨s, hs, hf⟩ := eventually_iff_exists_mem.mp hd
    exact ⟨s, hs, fun y hy => (hf y hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => differential y.1 (solve A y), eventually_iff_exists_mem.mp hd, ?_⟩
    have hi : ContDiffAt ℝ n (fun y => (1 - y.1 * cos (solve A y))⁻¹) x :=
      (contDiffAt_const.sub (contDiffAt_fst.mul ih.cos)).inv hx.2.1.ne'
    exact hi.smul (contDiffAt_const.add (ih.sin.smul contDiffAt_const))

theorem contDiffAt_solve (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) :
    ContDiffAt ℝ ∞ (solve A) (r, value r A) :=
  (eventually_smooth hA hr).self_of_nhds

theorem hasDerivAt_solve {R U : ℝ → ℝ} {t dr du : ℝ}
    (hA : A ∈ Ioo 0 π) (hr : |r| ≤ 1) (hR : HasDerivAt R dr t) (hU : HasDerivAt U du t)
    (hR₀ : R t = r) (hU₀ : U t = value r A) :
    HasDerivAt (fun s => solve A (R s, U s)) ((du + sin A * dr) / (1 - r * cos A)) t := by
  rw [← differential_apply]
  exact (hasFDerivAt_solve hA hr).comp_hasDerivAt_of_eq t (hR.prodMk hU)
    (Prod.ext hR₀.symm hU₀.symm)

abbrev FaceInput := ℝ × ℝ × ℝ × ℝ × ℝ

namespace FaceInput

variable (q : FaceInput)

def γ := q.1
def d := q.2.1
def B := q.2.2.1
def zIn := q.2.2.2.1
def zOut := q.2.2.2.2

def parameters (ε : ℝ) : ℝ × ℝ :=
  (ε * q.zIn, q.γ + ε * q.d + q.B - ε * (q.zOut * sin q.B))

def start (ε A : ℝ) := solve A (q.parameters ε)

def turn (a : ℝ) := q.d - q.zOut * sin q.B + q.zIn * sin a

theorem turn_iff (a p : ℝ) :
    q.turn a = p ↔ p + q.zOut * sin q.B - q.zIn * sin a = q.d := by
  unfold turn
  constructor <;> intro h <;> linear_combination -h

theorem guard_iff (ε a : ℝ) :
    a - q.B - ε * q.turn a = q.γ ↔
      value (q.parameters ε).1 a = (q.parameters ε).2 := by
  simp only [value, parameters, turn]
  constructor <;> intro h <;> linear_combination h

theorem smooth_parameters (ε : ℝ) :
    ContDiff ℝ ∞ (fun y : FaceInput => y.parameters ε) := by
  unfold parameters γ d B zIn zOut
  fun_prop

structure AtBase (ε A p : ℝ) : Prop where
  angle : A ∈ Ioo 0 π
  sign : |ε| = 1
  label : |q.zIn| ≤ 1
  guard : A - q.B - ε * p = q.γ
  residual : p + q.zOut * sin q.B - q.zIn * sin A = q.d

namespace AtBase

variable {q} {ε p : ℝ}

theorem of_tight {b z z' : ℝ} (hA : A ∈ Ioo 0 π) (hε : |ε| = 1) (hz : |z| ≤ 1)
    (ht : p = ε * (A - b)) (hd : p + z' * sin b - z * sin A = 0) :
    AtBase (0, 0, b, z, z') ε A p := by
  refine ⟨hA, hε, hz, ?_, hd⟩
  change A - b - ε * p = 0
  rw [ht, ← mul_assoc, ← abs_mul_abs_self, hε, one_mul, one_mul, sub_self]

variable (h : q.AtBase ε A p)
include h

theorem ratio : |ε * q.zIn| ≤ 1 := by
  rw [abs_mul, h.sign, one_mul]
  exact h.label

theorem turn_eq : q.turn A = p := (q.turn_iff A p).mpr h.residual

theorem parameters_eq : q.parameters ε = (ε * q.zIn, value (ε * q.zIn) A) := by
  refine Prod.ext rfl ((q.guard_iff ε A).mp ?_).symm
  rw [h.turn_eq, h.guard]

theorem start_eq : q.start ε A = A := by
  rw [start, h.parameters_eq, solve_self h.angle h.ratio]

theorem eventually_recover :
    ∀ᶠ y in 𝓝 q, y.start ε A - y.B - ε * y.turn (y.start ε A) = y.γ ∧
      y.turn (y.start ε A) + y.zOut * sin y.B - y.zIn * sin (y.start ε A) = y.d := by
  have ht := (smooth_parameters ε).continuous.continuousAt (x := q) |>.tendsto
  rw [h.parameters_eq] at ht
  filter_upwards [ht.eventually (eventually_solve h.angle h.ratio)] with y hy
  exact ⟨(y.guard_iff ε _).mpr hy, (y.turn_iff _ _).mp rfl⟩

theorem eventually_unique :
    ∀ᶠ y in 𝓝 (q, A), ∀ b : ℝ, y.2 - y.1.B - ε * b = y.1.γ →
      b + y.1.zOut * sin y.1.B - y.1.zIn * sin y.2 = y.1.d →
      y.1.start ε A = y.2 ∧ y.1.turn (y.1.start ε A) = b := by
  have ht : Tendsto (fun y : FaceInput × ℝ => (y.1.parameters ε, y.2)) (𝓝 (q, A))
      (𝓝 ((ε * q.zIn, value (ε * q.zIn) A), A)) := by
    rw [← h.parameters_eq]
    exact (((smooth_parameters ε).continuous.comp continuous_fst).prodMk
      continuous_snd).continuousAt
  filter_upwards [ht.eventually (GuardInverse.eventually_unique h.angle h.ratio)]
    with y hy b hg hd
  have ht' := (y.1.turn_iff y.2 b).mpr hd
  have ha : y.1.start ε A = y.2 := hy ((y.1.guard_iff ε y.2).mp (by rw [ht', hg]))
  exact ⟨ha, ha.symm ▸ ht'⟩

theorem smooth :
    ContDiffAt ℝ ∞ (fun y : FaceInput => (y.start ε A, y.turn (y.start ε A))) q := by
  have hs : ContDiffAt ℝ ∞ (fun y : FaceInput => y.start ε A) q := by
    refine ContDiffAt.comp q ?_ (smooth_parameters ε).contDiffAt
    rw [h.parameters_eq]
    exact contDiffAt_solve h.angle h.ratio
  refine hs.prodMk ?_
  unfold turn d zIn zOut B
  fun_prop

theorem eventually_guard_iff (hγ : q.γ = 0) (hl : q.B < A) :
    ∀ᶠ y in 𝓝 q, |y.turn (y.start ε A)| ≤ y.start ε A - y.B ↔ 0 ≤ y.γ := by
  have hp : 0 < ε * p := by
    rw [← sub_eq_zero.mp (h.guard.trans hγ)]
    exact sub_pos.mpr hl
  have hc : ContinuousAt (fun y : FaceInput => ε * y.turn (y.start ε A)) q :=
    continuousAt_const.mul h.smooth.continuousAt.snd
  have hs : ∀ᶠ y in 𝓝 q, 0 < ε * y.turn (y.start ε A) :=
    continuousAt_const.eventually_lt hc (by rw [h.start_eq, h.turn_eq]; exact hp)
  filter_upwards [hs, h.eventually_recover] with y hy hg
  have he := abs_of_pos hy
  rw [abs_mul, h.sign, one_mul] at he
  rw [he, ← hg.1, sub_nonneg]

end AtBase

def outRate (v : FaceInput) := v.zOut * sin q.B + q.zOut * (cos q.B * v.B)

def startRate (ε A : ℝ) (v : FaceInput) :=
  (v.γ + ε * v.d + v.B - ε * q.outRate v + sin A * (ε * v.zIn)) /
    (1 - ε * q.zIn * cos A)

def turnRate (a : ℝ) (v : FaceInput) (da : ℝ) :=
  v.d - q.outRate v + (v.zIn * sin a + q.zIn * (cos a * da))

variable {q} {ε p t : ℝ} {c : ℝ → FaceInput} {v : FaceInput}

private theorem components (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => (c s).γ) v.γ t ∧ HasDerivAt (fun s => (c s).d) v.d t ∧
    HasDerivAt (fun s => (c s).B) v.B t ∧ HasDerivAt (fun s => (c s).zIn) v.zIn t ∧
    HasDerivAt (fun s => (c s).zOut * sin (c s).B) ((c t).outRate v) t := by
  have h₁ := hasFDerivAt_snd.comp_hasDerivAt t hc
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt t h₁
  have h₃ := hasFDerivAt_snd.comp_hasDerivAt t h₂
  have hg := hasFDerivAt_fst.comp_hasDerivAt t hc
  have hd := hasFDerivAt_fst.comp_hasDerivAt t h₁
  have hb := hasFDerivAt_fst.comp_hasDerivAt t h₂
  have hi := hasFDerivAt_fst.comp_hasDerivAt t h₃
  have ho := hasFDerivAt_snd.comp_hasDerivAt t h₃
  exact ⟨hg, hd, hb, hi, ho.fun_mul hb.sin⟩

theorem AtBase.hasDerivAt_start (h : (c t).AtBase ε A p) (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => (c s).start ε A) ((c t).startRate ε A v) t := by
  obtain ⟨hg, hd, hb, hi, ho⟩ := components hc
  exact hasDerivAt_solve h.angle h.ratio (hi.const_mul ε)
    (((hg.fun_add (hd.const_mul ε)).fun_add hb).fun_sub (ho.const_mul ε)) rfl
    (congrArg Prod.snd h.parameters_eq)

theorem hasDerivAt_turn {a : ℝ → ℝ} {da : ℝ}
    (hc : HasDerivAt c v t) (ha : HasDerivAt a da t) :
    HasDerivAt (fun s => (c s).turn (a s)) ((c t).turnRate (a t) v da) t := by
  obtain ⟨-, hd, -, hi, ho⟩ := components hc
  exact (hd.fun_sub ho).fun_add (hi.fun_mul ha.sin)

theorem AtBase.hasDerivAt_pair (h : (c t).AtBase ε A p) (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => ((c s).start ε A, (c s).turn ((c s).start ε A)))
      ((c t).startRate ε A v, (c t).turnRate A v ((c t).startRate ε A v)) t := by
  have ha := h.hasDerivAt_start hc
  simpa only [h.start_eq] using ha.prodMk (hasDerivAt_turn hc ha)

theorem AtBase.startRate_eq_iff (h : q.AtBase ε A p) (v : FaceInput) (da : ℝ) :
    q.startRate ε A v = da ↔ da - v.B - ε * q.turnRate A v da = v.γ := by
  rw [startRate, div_eq_iff (denom_pos h.angle h.ratio).ne', turnRate]
  constructor <;> intro he <;> linear_combination -he

end FaceInput

end

end DelaunayDirect.SaturatedTrials.GuardInverse
