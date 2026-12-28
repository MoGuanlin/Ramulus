module

public import DelaunayStretch.LowerBound.FacetTriangulations
public import DelaunayStretch.LowerBound.SidePathLabelBound
import Mathlib.Data.Nat.Find

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Filter Set ParabolicLift

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ} {ε : ℝ}

theorem eventually_mesh_test (hn₂ : 2 ≤ n) (hε : 0 < ε) :
    ∀ᶠ m in atTop, 3 ≤ m ∧
      (twoWingChain C n).P - ε * (twoWingChain C n).L / 2 < d_m C n m :=
  (eventually_ge_atTop 3).and ((tendsto_d_m C hn₂).eventually
    (Ioi_mem_nhds (sub_lt_self _ (half_pos (mul_pos hε (twoWingChain C n).L_pos)))))

def samplingIndex (hn₂ : 2 ≤ n) (hε : 0 < ε) : ℕ :=
  Nat.find (eventually_mesh_test C hn₂ hε).exists

theorem samplingIndex_isLeast (hn₂ : 2 ≤ n) (hε : 0 < ε) :
    IsLeast {m : ℕ | 3 ≤ m ∧
      (twoWingChain C n).P - ε * (twoWingChain C n).L / 2 < d_m C n m}
      (samplingIndex C hn₂ hε) :=
  ⟨Nat.find_spec (eventually_mesh_test C hn₂ hε).exists,
    fun _ hm => Nat.find_min' (eventually_mesh_test C hn₂ hε).exists hm⟩

theorem lt_d_m_div_L_samplingIndex (hn₂ : 2 ≤ n) (hε : 0 < ε) :
    (twoWingChain C n).P / (twoWingChain C n).L - ε / 2 <
      d_m C n (samplingIndex C hn₂ hε) / (twoWingChain C n).L := by
  have hL := (twoWingChain C n).L_pos
  rw [lt_div_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne', div_mul_eq_mul_div]
  exact (samplingIndex_isLeast C hn₂ hε).1.2

theorem d_m_div_L_lt_U_star (hn : 0 < n) (hm : 2 ≤ m) :
    d_m C n m / (twoWingChain C n).L < R.U_star :=
  (div_le_div_of_nonneg_right (d_m_le_P C hn hm) (twoWingChain C n).L_pos.le).trans_lt
    (twoWingChain_ratio_bounds C n).2

variable (hε : 0 < ε)

def witnessMesh : ℕ := samplingIndex C (ladderIndex_isLeast hε).1.1 hε

theorem witnessMesh_isLeast :
    let Q := twoWingChain C (ladderIndex hε)
    IsLeast {m : ℕ | 3 ≤ m ∧ Q.P - ε * Q.L / 2 < d_m C (ladderIndex hε) m}
      (witnessMesh C hε) :=
  samplingIndex_isLeast C (ladderIndex_isLeast hε).1.1 hε

theorem witnessMesh_ge_three : 3 ≤ witnessMesh C hε :=
  (witnessMesh_isLeast C hε).1.1

def witnessSites : Finset Pt := hexSites C (ladderIndex hε) (witnessMesh C hε)

def witnessTriangulation : DelaunayTriangulation (witnessSites C hε) :=
  hexTriangulation C (zero_lt_two.trans_le (ladderIndex_isLeast hε).1.1)
    (Nat.le_of_succ_le (witnessMesh_ge_three C hε))

def witnessSource : witnessSites C hε :=
  tagSite C (ladderIndex hε) (lt_of_lt_of_le (by decide) (witnessMesh_ge_three C hε)) .source

def witnessSink : witnessSites C hε :=
  tagSite C (ladderIndex hε) (lt_of_lt_of_le (by decide) (witnessMesh_ge_three C hε)) .sink

theorem dist_witnessSource_witnessSink :
    dist (witnessSource C hε) (witnessSink C hε) = (twoWingChain C (ladderIndex hε)).L := rfl

theorem witnessSource_ne_sink : witnessSource C hε ≠ witnessSink C hε :=
  dist_pos.mp (twoWingChain C (ladderIndex hε)).L_pos

theorem d_D_witnessTriangulation :
    d_D (witnessTriangulation C hε) (witnessSource C hε) (witnessSink C hε) =
      d_m C (ladderIndex hε) (witnessMesh C hε) :=
  d_D_eq_d_m C _ _

theorem witness_stretch_mem :
    d_D (witnessTriangulation C hε) (witnessSource C hε) (witnessSink C hε) /
      dist (witnessSource C hε) (witnessSink C hε) ∈ Ioo (R.U_star - ε) R.U_star := by
  rw [d_D_witnessTriangulation, dist_witnessSource_witnessSink]
  have hn := (ladderIndex_isLeast hε).1.1
  refine ⟨?_, d_m_div_L_lt_U_star C (zero_lt_two.trans_le hn)
    (Nat.le_of_succ_le (witnessMesh_ge_three C hε))⟩
  calc
    R.U_star - ε = R.U_star - ε / 2 - ε / 2 := by rw [sub_sub, add_halves]
    _ < (twoWingChain C (ladderIndex hε)).P / (twoWingChain C (ladderIndex hε)).L - ε / 2 :=
      sub_lt_sub_right (twoWingChain_ratio_at_ladderIndex C hε) _
    _ < _ := lt_d_m_div_L_samplingIndex C hn hε

end DelaunayStretch.LowerBound.TwoWingChain
