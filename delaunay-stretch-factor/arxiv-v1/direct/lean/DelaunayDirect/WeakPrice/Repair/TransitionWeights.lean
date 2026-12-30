module

public import DelaunayDirect.WeakPrice.Repair.EndpointComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {Z A k r σ : ℝ}

namespace Level

variable (l : Level)

def ω (Z : ℝ) : ℝ := l.ζ₁ * ((l.ζ₁ / Z) ^ l.μ - 1)

def χ (Z : ℝ) : ℝ := 1 - l.ω Z

def j (Z : ℝ) : ℝ := l.μ * (l.ω Z + l.ζ₁)

theorem χ_add_ω (Z : ℝ) : l.χ Z + l.ω Z = 1 := sub_add_cancel _ _

theorem one_sub_χ (Z : ℝ) : 1 - l.χ Z = l.ω Z := sub_sub_cancel _ _

theorem ω_ζ₀ : l.ω l.ζ₀ = 1 := by
  have hr := div_pos l.ζ₁_pos (add_pos one_pos l.ζ₁_pos)
  rw [ω, ζ₀, div_mul_cancel_left₀ l.ζ₁_pos.ne', one_div,
    inv_rpow (rpow_pos_of_pos hr _).le, rpow_inv_rpow hr.le l.μ_pos.ne', inv_div]
  field_simp [l.ζ₁_pos.ne']
  ring

theorem ω_ζ₁ : l.ω l.ζ₁ = 0 := by simp [ω, l.ζ₁_pos.ne']

theorem χ_ζ₀ : l.χ l.ζ₀ = 0 := by rw [χ, l.ω_ζ₀, sub_self]

theorem χ_ζ₁ : l.χ l.ζ₁ = 1 := by rw [χ, l.ω_ζ₁, sub_zero]

theorem strictAntiOn_ω : StrictAntiOn l.ω (Icc l.ζ₀ l.ζ₁) := by
  intro a ha b hb hab
  have ha' := l.ζ₀_pos.trans_le ha.1
  have hb' := l.ζ₀_pos.trans_le hb.1
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (rpow_lt_rpow
    (div_pos l.ζ₁_pos hb').le (div_lt_div_of_pos_left l.ζ₁_pos ha' hab) l.μ_pos) _) l.ζ₁_pos

theorem ω_mem (hZ : Z ∈ Icc l.ζ₀ l.ζ₁) : l.ω Z ∈ Icc (0 : ℝ) 1 := by
  have h := l.strictAntiOn_ω.antitoneOn
  have hle := l.ζ₀_lt_ζ₁.le
  exact ⟨l.ω_ζ₁.symm.trans_le (h hZ (right_mem_Icc.mpr hle) hZ.2),
    (h (left_mem_Icc.mpr hle) hZ hZ.1).trans_eq l.ω_ζ₀⟩

theorem χ_mem (hZ : Z ∈ Icc l.ζ₀ l.ζ₁) : l.χ Z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (l.ω_mem hZ).2, sub_le_self _ (l.ω_mem hZ).1⟩

theorem j_pos (hZ : Z ∈ Icc l.ζ₀ l.ζ₁) : 0 < l.j Z :=
  mul_pos l.μ_pos (add_pos_of_nonneg_of_pos (l.ω_mem hZ).1 l.ζ₁_pos)

theorem j_le (hZ : Z ∈ Icc l.ζ₀ l.ζ₁) : l.j Z ≤ 2 * l.μ := by
  rw [j, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [(l.ω_mem hZ).2, l.ζ₁_lt_one]) l.μ_pos.le

theorem hasDerivAt_ω (hZ : 0 < Z) : HasDerivAt l.ω (-(l.j Z / Z)) Z := by
  have hd := (hasDerivAt_const Z l.ζ₁).fun_div (hasDerivAt_id' Z) hZ.ne'
  have hn := (div_pos l.ζ₁_pos hZ).ne'
  have hp := hd.rpow_const (p := l.μ) (Or.inl hn)
  refine ((hp.sub_const 1).const_mul l.ζ₁).congr_deriv ?_
  rw [rpow_sub_one hn, j, ω]
  field_simp [hZ.ne', l.ζ₁_pos.ne']
  ring

theorem hasDerivAt_χ (hZ : 0 < Z) : HasDerivAt l.χ (l.j Z / Z) Z :=
  ((l.hasDerivAt_ω hZ).const_sub 1).congr_deriv (neg_neg _)

open scoped ContDiff

theorem contDiffAt_ω (hZ : 0 < Z) : ContDiffAt ℝ ∞ l.ω Z := by
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => l.ζ₁ / t) Z :=
    contDiffAt_const.div contDiffAt_id hZ.ne'
  have hp := hd.rpow_const_of_ne (p := l.μ) (div_pos l.ζ₁_pos hZ).ne'
  exact contDiffAt_const.mul (hp.sub contDiffAt_const)

theorem contDiffAt_χ (hZ : 0 < Z) : ContDiffAt ℝ ∞ l.χ Z :=
  contDiffAt_const.sub (l.contDiffAt_ω hZ)

theorem continuous_ζ : Continuous (fun X : Triple => l.ζ X.1 X.2.2) := by
  unfold ζ y
  fun_prop

end Level

inductive CutoffBranch
  | sine
  | cap
  deriving DecidableEq, Fintype

namespace CutoffBranch

variable {l : Level} {b : CutoffBranch}

def Active (b : CutoffBranch) (l : Level) (A : ℝ) : Prop :=
  match b with
  | sine => sin A ≤ l.S
  | cap => l.S ≤ sin A

def factor (b : CutoffBranch) (l : Level) (A : ℝ) : ℝ :=
  match b with
  | sine => sin A
  | cap => l.S

def slope (b : CutoffBranch) (A : ℝ) : ℝ :=
  match b with
  | sine => cos A
  | cap => 0

theorem exists_active (l : Level) (A : ℝ) : ∃ b : CutoffBranch, b.Active l A := by
  rcases le_total (sin A) l.S with h | h
  · exact ⟨sine, h⟩
  · exact ⟨cap, h⟩

theorem Active.factor_eq_min (hb : b.Active l A) : b.factor l A = min (sin A) l.S := by
  cases b with
  | sine => exact (min_eq_left hb).symm
  | cap => exact (min_eq_right hb).symm

theorem Active.s_le_factor (hb : b.Active l A) (ha : A ∈ Icc l.aₛ (π / 2)) :
    l.s ≤ b.factor l A := by
  rw [hb.factor_eq_min]
  exact l.s_le_min_sin_S ha

theorem hasDerivAt_factor (b : CutoffBranch) (l : Level) (A : ℝ) :
    HasDerivAt (b.factor l) (b.slope A) A := by
  cases b with
  | sine => exact hasDerivAt_sin A
  | cap => exact hasDerivAt_const A l.S

theorem slope_mem (b : CutoffBranch) (ha : A ∈ Icc 0 (π / 2)) :
    b.slope A ∈ Icc (0 : ℝ) 1 := by
  cases b with
  | sine =>
    exact ⟨cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ha.1, ha.2⟩,
      cos_le_one A⟩
  | cap => exact ⟨le_rfl, zero_le_one⟩

end CutoffBranch

namespace Level

open scoped ContDiff

variable (l : Level) {b : CutoffBranch}

def bandζ (b : CutoffBranch) (σ : ℝ) : Reading :=
  fun A _ r => b.factor l A * (1 - σ * r)

def bandχ (b : CutoffBranch) (σ : ℝ) : Reading :=
  fun A k r => l.χ (l.bandζ b σ A k r)

def bandω (b : CutoffBranch) (σ : ℝ) : Reading :=
  fun A k r => 1 - l.bandχ b σ A k r

theorem bandζ_eq (hb : b.Active l A) (hσr : σ * r = |r|) (k : ℝ) :
    l.bandζ b σ A k r = l.ζ A r := by
  rw [bandζ, hb.factor_eq_min, ζ, y_eq_of_sign hσr]

theorem bandχ_eq (hb : b.Active l A) (hσr : σ * r = |r|) (k : ℝ) :
    l.bandχ b σ A k r = l.χ (l.ζ A r) := by
  rw [bandχ, l.bandζ_eq hb hσr]

theorem bandω_eq (hb : b.Active l A) (hσr : σ * r = |r|) (k : ℝ) :
    l.bandω b σ A k r = l.ω (l.ζ A r) := by
  rw [bandω, l.bandχ_eq hb hσr, l.one_sub_χ]

theorem contDiff_bandζ (b : CutoffBranch) (σ : ℝ) :
    ContDiff ℝ ∞ (onTriple (l.bandζ b σ)) := by
  unfold onTriple bandζ
  cases b <;> simp only [CutoffBranch.factor] <;> fun_prop

theorem contDiffAt_bandχ (hz : l.ζ₀ ≤ l.ζ A r) (hb : b.Active l A) (hσr : σ * r = |r|)
    (k : ℝ) : ContDiffAt ℝ ∞ (onTriple (l.bandχ b σ)) (A, k, r) := by
  have hp := (l.ζ₀_pos.trans_le hz).trans_eq (l.bandζ_eq hb hσr k).symm
  exact (l.contDiffAt_χ hp).comp (A, k, r) (l.contDiff_bandζ b σ).contDiffAt

theorem contDiffAt_bandω (hz : l.ζ₀ ≤ l.ζ A r) (hb : b.Active l A) (hσr : σ * r = |r|)
    (k : ℝ) : ContDiffAt ℝ ∞ (onTriple (l.bandω b σ)) (A, k, r) :=
  contDiffAt_const.sub (l.contDiffAt_bandχ hz hb hσr k)

theorem hasJet_bandζ (b : CutoffBranch) (σ A k r : ℝ) :
    HasJet (l.bandζ b σ) A k r
      ⟨l.bandζ b σ A k r, b.slope A * (1 - σ * r), 0, -σ * b.factor l A⟩ := by
  refine ⟨rfl, (b.hasDerivAt_factor l A).mul_const _, hasDerivAt_const k _, ?_⟩
  have hd := ((hasDerivAt_id' r).const_mul σ).const_sub 1
  exact (hd.const_mul (b.factor l A)).congr_deriv (by rw [mul_one, mul_comm])

theorem hasJet_bandχ (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r)
    (hb : b.Active l A) (hσr : σ * r = |r|) (k : ℝ) :
    HasJet (l.bandχ b σ) A k r
      ⟨l.χ (l.ζ A r), l.j (l.ζ A r) * b.slope A / b.factor l A, 0,
        -σ * l.j (l.ζ A r) / y r⟩ := by
  have hf := l.s_pos.trans_le (hb.s_le_factor ha)
  have hy := l.y_pos_of_ζ₀_le ha hz
  have he : l.ζ A r = b.factor l A * y r := by rw [ζ, hb.factor_eq_min]
  have hd := l.hasJet_bandζ b σ A k r
  have hc := l.hasDerivAt_χ (l.ζ₀_pos.trans_le hz)
  have hval := (l.bandζ_eq hb hσr k).symm
  refine ⟨l.bandχ_eq hb hσr k, ?_, hasDerivAt_const k (l.bandχ b σ A k r), ?_⟩
  · refine (hc.comp_of_eq A hd.first hval).congr_deriv ?_
    dsimp only
    rw [← y_eq_of_sign hσr, he]
    field_simp
  · refine (hc.comp_of_eq r hd.third hval).congr_deriv ?_
    dsimp only
    rw [he]
    field_simp

theorem hasJet_bandχ_sine (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r)
    (hx : sin A ≤ l.S) (hσr : σ * r = |r|) (k : ℝ) :
    HasJet (l.bandχ .sine σ) A k r
      ⟨l.χ (l.ζ A r), l.j (l.ζ A r) * cos A / sin A, 0, -σ * l.j (l.ζ A r) / y r⟩ :=
  l.hasJet_bandχ (b := .sine) ha hz hx hσr k

theorem hasJet_bandχ_cap (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r)
    (hx : l.S ≤ sin A) (hσr : σ * r = |r|) (k : ℝ) :
    HasJet (l.bandχ .cap σ) A k r
      ⟨l.χ (l.ζ A r), 0, 0, -σ * l.j (l.ζ A r) / y r⟩ := by
  simpa only [CutoffBranch.slope, mul_zero, zero_div] using
    l.hasJet_bandχ (b := .cap) ha hz hx hσr k

theorem d₁_bandχ_mem (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hb : b.Active l A) (hσr : σ * r = |r|) (k : ℝ) :
    (jet (l.bandχ b σ) A k r).d₁ ∈ Icc 0 (2 * l.μ / l.s) := by
  have hs := b.slope_mem (l.truncatedAngle_subset ha)
  have hj := (l.j_pos hz).le
  have hf := hb.s_le_factor ha
  rw [(l.hasJet_bandχ ha hz.1 hb hσr k).jet_eq]
  exact ⟨div_nonneg (mul_nonneg hj hs.1) (l.s_pos.le.trans hf),
    div_le_div₀ (mul_nonneg zero_le_two l.μ_pos.le)
      ((mul_le_of_le_one_right hj hs.2).trans (l.j_le hz)) l.s_pos hf⟩

theorem y_mul_abs_d₃_bandχ (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hb : b.Active l A) (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    y r * |(jet (l.bandχ b σ) A k r).d₃| = l.j (l.ζ A r) := by
  have hy := l.y_pos_of_ζ₀_le ha hz.1
  rw [(l.hasJet_bandχ ha hz.1 hb hσr k).jet_eq]
  dsimp only
  rw [abs_div, hσ.abs_neg_mul, abs_of_pos (l.j_pos hz), abs_of_pos hy, mul_div_cancel₀ _ hy.ne']

end Level

end DelaunayDirect.WeakPrice.Repair
