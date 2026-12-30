import DelaunayDirect.SaturatedTrials.TrialData
import DelaunayDirect.SaturatedTrials.SmoothSum

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real

noncomputable section

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def Q (v : ℝ) := SaturatedTrials.Q v t.φ
def ν (v : ℝ) := v * cos t.φ
def β (v : ℝ) := v * t.a
def H (v x : ℝ) := t.ν v * cos x + t.β v * sin x
def suffixP (v : ℝ) := P.suffixP v t.slot
def Z (v Y : ℝ) := t.suffixP v + t.z * Y
def Li (v Y : ℝ) := t.Q v * cos t.i - t.Z v Y * sin t.i
def Lj (v Y : ℝ) := t.Z v Y * sin t.j - t.Q v * cos t.j

theorem abs_β_lt (hp : P.Strict) {v : ℝ} (hv : 0 < v) : |t.β v| < t.Q v := by
  rw [β, abs_mul, abs_of_pos hv]
  exact mul_lt_mul_of_pos_left (t.abs_a_lt hp) hv

theorem H_i (hp : P.Strict) (v : ℝ) : t.H v t.i = P.H v t.left := by
  rw [H, ν, β, Pattern.H, (hp.faces t.left).height, mul_assoc, mul_assoc, ← mul_add,
    a, div_mul_cancel₀ _ (t.sines hp).1.ne', add_sub_cancel]

theorem H_j (hp : P.Strict) (v : ℝ) : t.H v t.j = P.H v t.right := by
  rw [H, ν, β, Pattern.H, mul_assoc, mul_assoc, ← mul_add, t.a_right hp,
    div_mul_cancel₀ _ (t.sines hp).2.ne', add_sub_cancel]

theorem sum_weight_mul (s : Finset (Fin (m + 1))) (g : Fin (m + 1) → ℝ) :
    (∑ f ∈ s, t.weight f * g f) = (∑ f ∈ s, (P f).w * g f) / t.leftWeight := by
  simp only [weight, div_mul_eq_mul_div, Finset.sum_div]

theorem sum_coeff_mul (s : Finset (Fin (m + 2))) (g : Fin (m + 2) → ℝ) :
    (∑ d ∈ s, t.coeff d * g d) = (∑ d ∈ s, P.coeff d * g d) / t.leftWeight := by
  simp only [coeff, div_mul_eq_mul_div, Finset.sum_div]

theorem suffixP_eq (hp : P.Strict) (v : ℝ) :
    t.suffixP v = (∑ f with t.right ≤ f, t.weight f * P.b v f) / sin t.i := by
  rw [t.sum_weight_mul, right, ← hp.width_mul_suffixP]
  change t.suffixP v = t.leftWeight * sin t.i * t.suffixP v / t.leftWeight / sin t.i
  rw [mul_assoc, mul_div_cancel_left₀ _ (t.leftWeight_pos hp).ne',
    mul_div_cancel_left₀ _ (t.sines hp).1.ne']

theorem split_faces (g : Fin (m + 1) → ℝ) :
    ∑ f, g f = (∑ f with f ≤ t.left, g f) + ∑ f with t.right ≤ f, g f := by
  simpa only [left, right, not_le, Fin.castSucc_lt_iff_succ_le] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ t.left) g).symm

theorem split_directions (g : Fin (m + 2) → ℝ) :
    ∑ d, g d = (∑ d with d < t.slot, g d) + g t.slot + ∑ d with t.slot < d, g d := by
  simpa only [not_lt, sum_from_eq g t.slot, add_assoc] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· < t.slot) g).symm

def DL := ∑ f with f ≤ t.left, t.weight f * (P.A f - P.B f)
def DR := ∑ f with t.right ≤ f, t.weight f * (P.A f - P.B f)

def 𝒜 (v : ℝ) := ∑ d with d < t.slot, t.coeff d * SaturatedTrials.Q v (P.φ d)
def ℬ (v : ℝ) := ∑ d with t.slot < d, t.coeff d * SaturatedTrials.Q v (P.φ d)
def W (v : ℝ) := v * P.X / t.leftWeight

theorem DL_add_DR : t.DL + t.DR = P.D / t.leftWeight := by
  rw [DL, DR, ← t.split_faces, t.sum_weight_mul]
  rfl

theorem W_eq_sum (v : ℝ) : t.W v = ∑ d, t.coeff d * SaturatedTrials.Q v (P.φ d) := by
  rw [W, ← P.sin_sum, t.sum_coeff_mul, Finset.mul_sum]
  simp only [SaturatedTrials.Q, mul_left_comm v]

theorem W_eq_directions (v : ℝ) : t.W v = t.𝒜 v + t.Q v * t.μ + t.ℬ v := by
  rw [t.W_eq_sum, t.split_directions, mul_comm (t.coeff t.slot)]
  rfl

theorem coeff_Q_pos (hp : P.Strict) {v : ℝ} (hv : 0 < v) (d : Fin (m + 2)) :
    0 < t.coeff d * SaturatedTrials.Q v (P.φ d) :=
  mul_pos (t.coeff_pos hp d) (mul_pos hv (sin_pos_of_mem_Ioo (hp.direction_mem d)))

theorem 𝒜_pos (hp : P.Strict) {v : ℝ} (hv : 0 < v) : 0 < t.𝒜 v :=
  Finset.sum_pos (fun d _ => t.coeff_Q_pos hp hv d)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos t.left⟩⟩

theorem ℬ_pos (hp : P.Strict) {v : ℝ} (hv : 0 < v) : 0 < t.ℬ v := by
  have he : t.slot < Fin.last (m + 1) := by
    rw [← t.right_slot]
    exact Fin.castSucc_lt_last _
  exact Finset.sum_pos (fun d _ => t.coeff_Q_pos hp hv d)
    ⟨Fin.last (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩

theorem W_pos (hp : P.Strict) {v : ℝ} (hv : 0 < v) : 0 < t.W v :=
  div_pos (mul_pos hv hp.X_pos) (t.leftWeight_pos hp)

end Pattern.FreeTrial

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {U : PhysWord}
  (h : Attainment V k v P U) (t : P.FreeTrial)
include h

theorem trial_bounds (lo : 159 / 100 ≤ V) :
    |t.β v| < t.Q v ∧ 0 < t.𝒜 v ∧ 0 < t.ℬ v ∧ 0 < t.W v := by
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  exact ⟨t.abs_β_lt h.strict hv, t.𝒜_pos h.strict hv, t.ℬ_pos h.strict hv, t.W_pos h.strict hv⟩

theorem trial_split :
    t.W v = t.DL + t.DR ∧ t.W v = t.𝒜 v + t.Q v * t.μ + t.ℬ v := by
  rw [t.DL_add_DR, h.total]
  exact ⟨rfl, t.W_eq_directions v⟩

end Attainment

end

end DelaunayDirect.SaturatedTrials
