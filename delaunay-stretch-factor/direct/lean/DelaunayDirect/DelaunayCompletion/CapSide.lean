module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Filter Real Set Topology

structure CapSide (L ω h : ℝ) (m : ℕ) (φ : ℝ) : Prop where
  count_pos : 0 < m
  cos_eq : cos φ = L / (2 * m * h)
  le_angle : ω ≤ φ
  angle_lt : φ < π / 2

def capCount (L ω h : ℝ) : ℕ := ⌈L / (2 * h * cos ω)⌉₊

def capAngle (L ω h : ℝ) : ℝ := arccos (L / (2 * capCount L ω h * h))

variable {L ω h φ ψ : ℝ} {m : ℕ}

private theorem acute_cos_pos (hω : ω ∈ Ioo 0 (π / 2)) : 0 < cos ω :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hω.1, hω.2⟩

private theorem acute_mem_Icc (hω : ω ∈ Ioo 0 (π / 2)) : ω ∈ Icc 0 π :=
  ⟨hω.1.le, hω.2.le.trans (half_le_self pi_pos.le)⟩

theorem CapSide.acute (hs : CapSide L ω h m φ) (hω : 0 < ω) : φ ∈ Ioo 0 (π / 2) :=
  ⟨hω.trans_le hs.le_angle, hs.angle_lt⟩

theorem CapSide.angle_unique (hs : CapSide L ω h m φ) (ht : CapSide L ω h m ψ)
    (hω : 0 < ω) : φ = ψ :=
  injOn_cos (acute_mem_Icc (hs.acute hω)) (acute_mem_Icc (ht.acute hω))
    (hs.cos_eq.trans ht.cos_eq.symm)

theorem CapSide.angle_eq_iff (hs : CapSide L ω h m φ) (hL : 0 < L)
    (hω : ω ∈ Ioo 0 (π / 2)) : φ = ω ↔ 2 * m * h = L / cos ω := by
  constructor
  · intro he
    rw [← he, hs.cos_eq, div_div_cancel₀ hL.ne']
  · intro he
    apply injOn_cos (acute_mem_Icc (hs.acute hω.1)) (acute_mem_Icc hω)
    rw [hs.cos_eq, he, div_div_cancel₀ hL.ne']

theorem capCount_pos (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) (hh : 0 < h) :
    0 < capCount L ω h :=
  Nat.ceil_pos.mpr (div_pos hL (mul_pos (by positivity) (acute_cos_pos hω)))

theorem capCount_bounds (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) (hh : 0 < h) :
    L / cos ω ≤ 2 * capCount L ω h * h ∧
    2 * capCount L ω h * h < L / cos ω + 2 * h := by
  have hd : 0 < 2 * h := by positivity
  have hq := div_pos (div_pos hL (acute_cos_pos hω)) hd
  rw [capCount, mul_comm (2 * h) (cos ω), div_mul_eq_div_div,
    mul_comm 2 (Nat.cast _), mul_assoc]
  refine ⟨(div_le_iff₀ hd).mp (Nat.le_ceil _), ?_⟩
  calc
    _ < (L / cos ω / (2 * h) + 1) * (2 * h) :=
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq.le) hd
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]

theorem capRatio_bounds (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) (hh : 0 < h) :
    0 < L / (2 * capCount L ω h * h) ∧
    L / (2 * capCount L ω h * h) ≤ cos ω ∧ cos ω < 1 := by
  have hc := acute_cos_pos hω
  have hlo := (capCount_bounds hL hω hh).1
  have hd := (div_pos hL hc).trans_le hlo
  refine ⟨div_pos hL hd, (div_le_comm₀ hd hc).mpr hlo, ?_⟩
  simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hω.2.le hω.1

theorem capSide_of_ceil (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) (hh : 0 < h) :
    CapSide L ω h (capCount L ω h) (capAngle L ω h) := by
  obtain ⟨hpos, hle, hlt⟩ := capRatio_bounds hL hω hh
  have hlo := (neg_nonpos.mpr zero_le_one).trans hpos.le
  refine ⟨capCount_pos hL hω hh, cos_arccos hlo (hle.trans hlt.le), ?_,
    arccos_lt_pi_div_two.mpr hpos⟩
  simpa only [capAngle, arccos_cos hω.1.le (acute_mem_Icc hω).2] using arccos_le_arccos hle

theorem tendsto_capLength (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) :
    Tendsto (fun h => 2 * capCount L ω h * h) (𝓝[>] 0) (𝓝 (L / cos ω)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun h : ℝ => L / cos ω + 2 * h) (𝓝[>] 0) (𝓝 (L / cos ω)) := by
    simpa using (hid.const_mul 2).const_add (L / cos ω)
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hp.mono fun _ hh => (capCount_bounds hL hω hh).1)
    (hp.mono fun _ hh => (capCount_bounds hL hω hh).2.le)

theorem tendsto_capAngle (hL : 0 < L) (hω : ω ∈ Ioo 0 (π / 2)) :
    Tendsto (capAngle L ω) (𝓝[>] 0) (𝓝 ω) := by
  have hd := (div_pos hL (acute_cos_pos hω)).ne'
  have ht := (tendsto_const_nhds (x := L)).div (tendsto_capLength hL hω) hd
  unfold capAngle
  simpa only [Pi.div_apply, div_div_cancel₀ hL.ne',
    arccos_cos hω.1.le (acute_mem_Icc hω).2] using ht.arccos

end DelaunayDirect.DelaunayCompletion
