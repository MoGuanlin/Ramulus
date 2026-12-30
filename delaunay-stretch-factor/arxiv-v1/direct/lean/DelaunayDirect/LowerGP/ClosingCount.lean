module

public import DelaunayDirect.LowerGP.FixedBlocks
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

namespace ClosingFan

def b₀ : ℝ := 0.68

theorem b₀_mem : b₀ ∈ Ioo 0.6 0.8 := by norm_num [b₀]

theorem b₀_pos : 0 < b₀ := by norm_num [b₀]

theorem sin_b₀_pos : 0 < sin b₀ :=
  sin_pos_of_pos_of_lt_pi b₀_pos (b₀_mem.2.trans_le (by linarith [two_le_pi]))

def limitRatio : ℝ := sin b₀ / b₀

theorem limitRatio_mem : limitRatio ∈ Ioo 0 1 :=
  ⟨div_pos sin_b₀_pos b₀_pos, (div_lt_one b₀_pos).mpr (sin_lt b₀_pos)⟩

def idealCount (h L : ℝ) : ℝ := L * b₀ / (h * sin b₀)

def count (h L : ℝ) : ℕ := (round (idealCount h L)).toNat

def rhs (h L : ℝ) : ℝ := L / (count h L * h)

variable {h L ℓ : ℝ}

theorem idealCount_eq (h L : ℝ) : idealCount h L = L / (h * limitRatio) := by
  rw [limitRatio, ← mul_div_assoc, div_div_eq_mul_div, idealCount]

theorem lt_count_iff (hh : 0 < h) (N : ℕ) :
    N < count h L ↔ h * (((N : ℝ) + 1 / 2) * limitRatio) ≤ L := by
  rw [count, Int.lt_toNat, round_eq, Int.lt_floor_iff, Int.cast_natCast, idealCount_eq,
    mul_left_comm h, ← le_div_iff₀ (mul_pos hh limitRatio_mem.1)]
  constructor <;> intro hn <;> linarith only [hn]

theorem eventually_lt_count (hℓ : 0 < ℓ) (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, N < count h L := by
  have hp : 0 < ((N : ℝ) + 1 / 2) * limitRatio :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (half_pos one_pos)) limitRatio_mem.1
  filter_upwards [Ioc_mem_nhdsGT (div_pos hℓ hp)] with h hh L hL
  exact (lt_count_iff hh.1 N).mpr (((le_div_iff₀ hp).mp hh.2).trans hL.1)

theorem eventually_two_le_count (hℓ : 0 < ℓ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, 2 ≤ count h L :=
  eventually_lt_count hℓ 1

local notation "J" => count h L

theorem rhs_sub_eq (hJ : 0 < J) :
    rhs h L - limitRatio = (idealCount h L - J) * limitRatio / J := by
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [rhs, idealCount_eq, div_mul_eq_div_div L h, sub_mul,
    div_mul_cancel₀ _ limitRatio_mem.1.ne', sub_div, mul_div_cancel_left₀ _ hj.ne',
    div_mul_eq_div_div_swap]

theorem abs_rhs_sub_le (hJ : 0 < J) :
    |rhs h L - limitRatio| ≤ limitRatio / (2 * J) := by
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hr : 0 < round (idealCount h L) := Int.lt_toNat.mp hJ
  have he : |idealCount h L - J| ≤ 1 / 2 := by
    rw [← Int.cast_natCast J, count, Int.toNat_of_nonneg hr.le]
    exact abs_sub_round _
  rw [rhs_sub_eq hJ, abs_div, abs_mul, abs_of_pos limitRatio_mem.1, abs_of_pos hj]
  calc
    _ ≤ 1 / 2 * limitRatio / J :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he limitRatio_mem.1.le) hj.le
    _ = _ := by ring

theorem abs_rhs_sub_lt_mesh (hh : 0 < h) (hL : 0 < L) (hJ : 0 < J) :
    |rhs h L - limitRatio| < h / L := by
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from hJ)
  apply (abs_rhs_sub_le hJ).trans_lt
  rw [div_lt_div_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr hJ)) hL]
  calc
    _ < L := mul_lt_of_lt_one_left hL limitRatio_mem.2
    _ < h * (((J : ℝ) + 1 / 2) * limitRatio) :=
      lt_of_not_ge ((lt_count_iff hh J).not.mp (lt_irrefl J))
    _ ≤ h * ((J : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by linarith only [hj]) limitRatio_mem.2.le) hh.le
    _ ≤ h * (2 * J) := mul_le_mul_of_nonneg_left (by linarith only [hj]) hh.le

theorem eventually_abs_rhs_sub_lt (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, |rhs h L - limitRatio| < ε := by
  filter_upwards [eventually_lt_count hℓ 0, Ioo_mem_nhdsGT (mul_pos hε hℓ)] with h hc hh L hL
  have hpos := hℓ.trans_le hL.1
  exact (abs_rhs_sub_lt_mesh hh.1 hpos (hc L hL)).trans ((div_lt_iff₀ hpos).mpr
    (hh.2.trans_le (mul_le_mul_of_nonneg_left hL.1 hε.le)))

end ClosingFan

namespace FixedBlocks

open ClosingFan BlockBounds

variable {R : ODERootData} {h : ℝ} {K : ℕ} (F : FixedBlocks R h K)

local notation "L" => dist F.last.path.P₀.A F.last.path.P₀.B

def closingCount : ℕ := count h L

end FixedBlocks

end DelaunayDirect.LowerGP
