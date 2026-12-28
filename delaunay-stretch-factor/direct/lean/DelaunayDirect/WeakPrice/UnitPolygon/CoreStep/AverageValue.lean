module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ValueReversal

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Set Core

variable {b : ℕ} {f g : ℕ → ℝ} {c d : ℝ}

def stepMean (b : ℕ) (f : ℕ → ℝ) : ℝ := (∑ j ∈ Finset.range (stepLimit b), f j) / H₀ b

theorem stepMean_const (b : ℕ) (c : ℝ) : stepMean b (fun _ => c) = c := by
  rw [stepMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cast_stepLimit,
    mul_div_cancel_left₀ _ (H₀_pos b).ne']

theorem stepMean_add (b : ℕ) (f g : ℕ → ℝ) :
    stepMean b (fun j => f j + g j) = stepMean b f + stepMean b g := by
  rw [stepMean, Finset.sum_add_distrib, add_div]
  rfl

theorem stepMean_sub (b : ℕ) (f g : ℕ → ℝ) :
    stepMean b (fun j => f j - g j) = stepMean b f - stepMean b g := by
  rw [stepMean, Finset.sum_sub_distrib, sub_div]
  rfl

theorem stepMean_congr (h : ∀ j, j < stepLimit b → f j = g j) :
    stepMean b f = stepMean b g :=
  congrArg (· / H₀ b) (Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj))

theorem stepMean_mono (h : ∀ j, j < stepLimit b → f j ≤ g j) :
    stepMean b f ≤ stepMean b g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj))
    (H₀_pos b).le

theorem stepMean_mem_Icc (h : ∀ j, j < stepLimit b → f j ∈ Icc c d) :
    stepMean b f ∈ Icc c d :=
  ⟨(stepMean_const b c).symm.trans_le (stepMean_mono fun j hj => (h j hj).1),
    (stepMean_mono fun j hj => (h j hj).2).trans_eq (stepMean_const b d)⟩

theorem abs_stepMean_le (h : ∀ j, j < stepLimit b → |f j| ≤ c) :
    |stepMean b f| ≤ c :=
  abs_le.mpr (stepMean_mem_Icc fun j hj => abs_le.mp (h j hj))

def coreValue (b : ℕ) (V σ t k z : ℝ) : ℝ :=
  stepMean b fun j => Qj b V j σ t k z

variable {σ t k z V k₁ k₂ z₁ z₂ : ℝ} (hb : 32 ≤ b)
include hb

theorem measurable_coreValue (V : ℝ) :
    Measurable (fun p : valueBox b => valueAt (coreValue b V) p.val) :=
  (Finset.measurable_fun_sum (f := fun j (p : valueBox b) => valueAt (Qj b V j) p.val)
    (Finset.range (stepLimit b)) fun _ hj =>
      measurable_Qj hb (Finset.mem_range.mp hj).le V).div_const (H₀ b)

theorem coreValue_mono_t (V : ℝ) (hσ : σ ∈ σRange b) (hk : k ∈ Icc (-1) 1)
    (hz : z ∈ Icc 0 1) : MonotoneOn (fun t => coreValue b V σ t k z) (Icc 0 1) := by
  intro _ ht₁ _ ht₂ h
  exact stepMean_mono fun _ hj => Qj_mono_t hb hj.le V hσ hk hz ht₁ ht₂ h

theorem coreValue_k_secant (V : ℝ) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk₁ : k₁ ∈ Icc (-1) 1) (hk₂ : k₂ ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) (h : k₁ ≤ k₂) :
    coreValue b V σ t k₂ z - coreValue b V σ t k₁ z ∈ Icc 0 (k₂ - k₁) := by
  unfold coreValue
  rw [← stepMean_sub]
  exact stepMean_mem_Icc fun _ hj => Qj_k_secant hb hj.le V hσ ht hk₁ hk₂ hz h

theorem coreValue_z_lipschitz (hV : 0 ≤ V) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz₁ : z₁ ∈ Icc 0 1) (hz₂ : z₂ ∈ Icc 0 1) :
    |coreValue b V σ t k z₂ - coreValue b V σ t k z₁| ≤ V * |z₂ - z₁| := by
  unfold coreValue
  rw [← stepMean_sub]
  exact abs_stepMean_le fun _ hj => Qj_z_lipschitz hb hj.le hV hσ ht hk hz₁ hz₂

theorem coreValue_reverse (V : ℝ) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    coreValue b V σ t k z = k + coreValue b V σ t (-k) (1 - z) := by
  calc
    _ = stepMean b (fun j => k + Qj b V j σ t (-k) (1 - z)) :=
      stepMean_congr fun _ hj => Qj_reverse hb hj.le V hσ ht hk hz
    _ = _ := by
      rw [stepMean_add b (fun _ => k), stepMean_const]
      rfl

variable (bound : LiftBound b) (scores : CappedScoreBound b V)
include bound scores

theorem coreValue_endpoints (hV : 3 / 2 ≤ V) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    |coreValue b V σ t k z| ≤ V * z ∧ |coreValue b V σ t k z - k| ≤ V * (1 - z) := by
  have ends (j) (hj : j < stepLimit b) := Qj_endpoints hb hj.le bound scores hV hσ ht hk hz
  refine ⟨abs_stepMean_le fun j hj => (ends j hj).1, ?_⟩
  have h := abs_stepMean_le (b := b) (f := fun j => Qj b V j σ t k z - k)
    (fun j hj => (ends j hj).2)
  rwa [stepMean_sub b _ (fun _ => k), stepMean_const] at h

theorem coreValue_bound (hV : V ∈ Icc (3 / 2) (8 / 5)) (hσ : σ ∈ σRange b)
    (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    |coreValue b V σ t k z| ≤ 2 :=
  abs_stepMean_le fun _ hj => Qj_bound hb hj.le bound scores hV hσ ht hk hz

end DelaunayDirect.WeakPrice.UnitPolygon
