module

public import DelaunayDirect.LowerGP.TerminalBounds
public import DelaunayDirect.LowerGP.CoreGluing
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.Dyadic

open Set Filter Topology BlockBounds

variable {R : ODERootData} {K n : ℕ}

def mesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem mesh_mem_iff : mesh n ∈ Ioc 0 (1 / 2) ↔ 1 ≤ n := by
  constructor
  · intro hn
    cases n with
    | zero => norm_num [mesh] at hn
    | succ n => exact Nat.succ_pos n
  · intro hn
    refine ⟨pow_pos (by norm_num) _, ?_⟩
    simpa only [mesh, pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn

theorem tendsto_mesh : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)

open scoped Classical in
def ratio (R : ODERootData) (K n : ℕ) : ℝ :=
  if F : FixedBlocks R (mesh n) K then F.terminalRatio else 0

theorem ratio_eq (F : FixedBlocks R (mesh n) K) : ratio R K n = F.terminalRatio := by
  rw [ratio, dite_eq_left F]

def geometricError (R : ODERootData) (K : ℕ) : ℝ :=
  12.6 * R.D / 0.44 * (R.t_star / R.s) ^ K

def errorBound (R : ODERootData) (K n : ℕ) : ℝ :=
  geometricError R K + (stage R K).terminalRatioCoeff * mesh n

theorem tendsto_errorBound (R : ODERootData) (K : ℕ) :
    Tendsto (errorBound R K) atTop (𝓝 (geometricError R K)) := by
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_mesh).const_mul
    (stage R K).terminalRatioCoeff
  simpa only [mul_zero, add_zero] using! ht.const_add (geometricError R K)

theorem eventually_terminal_bounds (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ n : ℕ in atTop, (∃ F : FixedBlocks R (mesh n) K,
      ClosingFan.Valid (mesh n) (dist F.last.path.P₀.A F.last.path.P₀.B) ∧
      F.last.precedingAngle < F.closingAngle ∧
      F.last.path.P₀.midX ≤ F.last.path.P₀.A 0 ∧ 0.44 < F.last.path.P₀.A 0 ∧
      dist F.rightTerminal.point F.leftTerminal.point = 2 * F.last.path.P₀.A 0 ∧
      0.88 < dist F.rightTerminal.point F.leftTerminal.point) ∧
      |ratio R K n - R.U_star| ≤ errorBound R K n := by
  filter_upwards [tendsto_mesh.eventually (FixedBlocks.eventually_terminal_bounds C he hK)]
    with n hn
  obtain ⟨F, V, hr, hm, hx, hd, hd', hbound⟩ := hn
  rw [ratio_eq F]
  exact ⟨⟨F, V, hr, hm, hx, hd, hd'⟩, hbound⟩

theorem ratio_bounds (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    (fun n => R.U_star - errorBound R K n) ≤ᶠ[atTop] ratio R K ∧
    ratio R K ≤ᶠ[atTop] (fun n => R.U_star + errorBound R K n) := by
  have hb := (eventually_terminal_bounds C he hK).mono fun _ hn => abs_sub_le_iff.mp hn.2
  exact ⟨hb.mono fun _ h => sub_le_comm.mp h.2, hb.mono fun _ h => sub_le_iff_le_add'.mp h.1⟩

theorem abs_liminf_ratio_sub_le (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    |liminf (ratio R K) atTop - R.U_star| ≤ geometricError R K := by
  obtain ⟨hl, hu⟩ := ratio_bounds C he hK
  have tl := (tendsto_errorBound R K).const_sub R.U_star
  have tu := (tendsto_errorBound R K).const_add R.U_star
  have bl := tl.isBoundedUnder_ge.mono_ge hl
  have bu := tu.isBoundedUnder_le.mono_le hu
  have hlow := liminf_le_liminf hl tl.isBoundedUnder_ge bu.isCoboundedUnder_ge
  have hhigh := liminf_le_liminf hu bl tu.isCoboundedUnder_ge
  rw [tl.liminf_eq] at hlow
  rw [tu.liminf_eq] at hhigh
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hhigh, sub_le_comm.mpr hlow⟩

theorem tendsto_geometricError (R : ODERootData) :
    Tendsto (geometricError R) atTop (𝓝 0) := by
  obtain ⟨hpos, hlt⟩ := R.lower_controls.2.2.2.2
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le (hlt.trans (by norm_num))
  simpa only [mul_zero] using! ht.const_mul (12.6 * R.D / 0.44)

theorem tendsto_liminf_ratio (C : DirectLowerNumericCert R) :
    Tendsto (fun K => liminf (ratio R K) atTop) (atTop ⊓ 𝓟 {K : ℕ | Even K}) (𝓝 R.U_star) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inf_principal.mpr ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_geometricError R).eventually_lt_const hε]
    with K hK hsmall he
  rw [Real.dist_eq]
  exact (abs_liminf_ratio_sub_le C he hK).trans_lt hsmall

theorem eventually_ratio_gt (C : DirectLowerNumericCert R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, Even K → ∀ᶠ n : ℕ in atTop, R.U_star - ε < ratio R K n := by
  have h := (tendsto_liminf_ratio C).eventually_const_lt (sub_lt_self R.U_star hε)
  filter_upwards [eventually_ge_atTop 2, eventually_inf_principal.mp h] with K hK hlim he
  have tl := (tendsto_errorBound R K).const_sub R.U_star
  exact eventually_lt_of_lt_liminf (hlim he)
    (tl.isBoundedUnder_ge.mono_ge (ratio_bounds C he hK).1)

end DelaunayDirect.LowerGP.Dyadic
