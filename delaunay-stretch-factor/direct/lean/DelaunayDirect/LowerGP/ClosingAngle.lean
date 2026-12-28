module

public import DelaunayDirect.LowerGP.ClosingRatio
public import Mathlib.Data.Set.Function
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

namespace ClosingFan

variable {h L ℓ u v : ℝ}

theorem eventually_bracket (hℓ : 0 < ℓ) (hu : u ∈ Icc 0.6 0.8) (hv : v ∈ Icc 0.6 0.8)
    (h₀ : b₀ ∈ Ioo u v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2,
      rhs h L ∈ Ioo (lhs (count h L) v) (lhs (count h L) u) := by
  have hb := mem_Icc_of_Ioo b₀_mem
  have h₁ : 0 < sin u / u - limitRatio := sub_pos.mpr (sin_div_strictAntiOn hu hb h₀.1)
  have h₂ : 0 < limitRatio - sin v / v := sub_pos.mpr (sin_div_strictAntiOn hb hv h₀.2)
  let δ := min (sin u / u - limitRatio) (limitRatio - sin v / v)
  have hp : 0 < δ / 2 := half_pos (lt_min h₁ h₂)
  have hδu : δ ≤ sin u / u - limitRatio := min_le_left ..
  have hδv : δ ≤ limitRatio - sin v / v := min_le_right ..
  filter_upwards [eventually_abs_lhs_count_sub_lt hℓ hp, eventually_abs_rhs_sub_lt hℓ hp]
    with h hl hr L hL
  obtain ⟨hr₁, hr₂⟩ := abs_lt.mp (hr L hL)
  exact ⟨by linarith only [hδv, hr₁, (abs_lt.mp (hl L hL v hv)).2],
    by linarith only [hδu, hr₂, (abs_lt.mp (hl L hL u hu)).1]⟩

theorem eventually_endpoints (hℓ : 0 < ℓ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2,
      rhs h L ∈ Ioo (lhs (count h L) 0.8) (lhs (count h L) 0.6) := by
  have hab := (b₀_mem.1.trans b₀_mem.2).le
  exact eventually_bracket hℓ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) b₀_mem

structure Valid (h L : ℝ) : Prop where
  mesh : h ∈ Ioo 0 L
  two_le_count : 2 ≤ count h L
  endpoints : rhs h L ∈ Ioo (lhs (count h L) 0.8) (lhs (count h L) 0.6)

theorem eventually_valid (hℓ : 0 < ℓ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, Valid h L := by
  filter_upwards [Ioo_mem_nhdsGT hℓ, eventually_two_le_count hℓ, eventually_endpoints hℓ]
    with h hh hc he L hL
  exact ⟨⟨hh.1, hh.2.trans_le hL.1⟩, hc L hL, he L hL⟩

def angle (h L : ℝ) : ℝ :=
  Function.invFunOn (lhs (count h L)) (Ioo 0.6 0.8) (rhs h L)

namespace Valid

variable (V : Valid h L)
include V

theorem angle_spec :
    angle h L ∈ Ioo 0.6 0.8 ∧ lhs (count h L) (angle h L) = rhs h L :=
  Function.invFunOn_pos (intermediate_value_Ioo' (b₀_mem.1.trans b₀_mem.2).le
    (continuousOn_lhs V.two_le_count) V.endpoints)

theorem angle_mem_iff (hu : u ∈ Icc 0.6 0.8) (hv : v ∈ Icc 0.6 0.8) :
    angle h L ∈ Ioo u v ↔ rhs h L ∈ Ioo (lhs (count h L) v) (lhs (count h L) u) := by
  have hs := lhs_strictAntiOn V.two_le_count
  have hb := mem_Icc_of_Ioo V.angle_spec.1
  rw [← V.angle_spec.2, mem_Ioo, mem_Ioo, hs.lt_iff_gt hv hb, hs.lt_iff_gt hb hu, and_comm]

end Valid

theorem eventually_abs_angle_sub_lt (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, |angle h L - b₀| < ε := by
  let u := max 0.6 (b₀ - ε)
  let v := min 0.8 (b₀ + ε)
  have h₀ : b₀ ∈ Ioo u v :=
    ⟨max_lt b₀_mem.1 (sub_lt_self _ hε), lt_min b₀_mem.2 (lt_add_of_pos_right _ hε)⟩
  have hu : u ∈ Icc 0.6 0.8 := ⟨le_max_left .., (h₀.1.trans b₀_mem.2).le⟩
  have hv : v ∈ Icc 0.6 0.8 := ⟨(b₀_mem.1.trans h₀.2).le, min_le_left ..⟩
  filter_upwards [eventually_valid hℓ, eventually_bracket hℓ hu hv h₀] with h H ht L hL
  obtain ⟨hl, hr⟩ := ((H L hL).angle_mem_iff hu hv).mpr (ht L hL)
  have hl' := (le_max_right ..).trans_lt hl
  have hr' := hr.trans_le (min_le_right ..)
  exact abs_lt.mpr ⟨by linarith only [hl'], by linarith only [hr']⟩

end ClosingFan

namespace FixedBlocks

open ClosingFan BlockBounds

variable {R : ODERootData} {h : ℝ} {K : ℕ} (F : FixedBlocks R h K)

local notation "L" => dist F.last.path.P₀.A F.last.path.P₀.B

def closingAngle : ℝ := angle h L

theorem eventually_closing_gap (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ F : FixedBlocks R h K,
      |(F.closingAngle - F.last.precedingAngle) - (b₀ - arcsin R.t_star)| < ε := by
  let b := stage R (K - 1)
  have hs := OrdinaryRun.scale_pos R b.scale_pos b.z₀
  filter_upwards [eventually_abs_angle_sub_lt (stage R K).scale_pos (half_pos hε),
    Ioc_mem_nhdsGT (mul_pos (div_pos hε (by norm_num : (0 : ℝ) < 10)) hs)] with h ha hh F
  have he : h / OrdinaryRun.scale R b.ℓ₀ b.z₀ ≤ ε / 10 := (div_le_iff₀ hs).mpr hh.2
  have hp := abs_lt.mp (F.precedingAngle_bounds hK).2
  have ha' : |F.closingAngle - b₀| < ε / 2 := ha _ F.length_bounds.2
  rw [abs_lt] at ha' ⊢
  constructor <;> linarith only [he, hp.1, hp.2, ha'.1, ha'.2]

theorem eventually_closing_angle (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ F : FixedBlocks R h K,
      let P := F.last.path.P₀
      P.Active (dist P.A P.B) F.last.path.θ₀ 1 ∧ ClosingFan.Valid h (dist P.A P.B) ∧
      |F.closingAngle - b₀| < ε ∧ F.last.precedingAngle < F.closingAngle := by
  have hgap : 0 < b₀ - arcsin R.t_star := sub_pos.mpr R.lower_entry_angles.2.1
  have hs := (stage R K).scale_pos
  filter_upwards [eventually C K, eventually_valid hs, eventually_abs_angle_sub_lt hs hε,
    eventually_closing_gap (R := R) (two_pos.trans_le hK) hgap] with h F hv ha hg
  have hlo := (abs_lt.mp (hg F)).1
  exact ⟨F, F.active_of_even he, hv _ F.length_bounds.2, ha _ F.length_bounds.2,
    by linarith only [hlo]⟩

end FixedBlocks

end DelaunayDirect.LowerGP
