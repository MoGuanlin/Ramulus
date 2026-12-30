module

public import DelaunayDirect.WeakPrice.Repair.AveragingCubes
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p W k U : ℝ} {X Y : Triple}

namespace Level

def cubeMean (l : Level) (g : Triple → ℝ) (X : Triple) : ℝ :=
  ⨍ y in l.averagingCube X, g y

theorem cubeMean_eq_div (l : Level) (g : Triple → ℝ) (X : Triple) :
    l.cubeMean g X = (∫ y in l.averagingCube X, g y) / volume.real (l.averagingCube X) := by
  rw [cubeMean, setAverage_eq, smul_eq_mul, inv_mul_eq_div]

theorem cubeMean_const (l : Level) (c : ℝ) (X : Triple) :
    l.cubeMean (fun _ => c) X = c :=
  setAverage_const (l.volume_averagingCube_pos X).ne' (l.volume_averagingCube_lt_top X).ne c

theorem cubeMean_congr (l : Level) {g g' : Triple → ℝ} (h : EqOn g g' (l.averagingCube X)) :
    l.cubeMean g X = l.cubeMean g' X :=
  average_congr ((ae_restrict_mem (l.measurableSet_averagingCube X)).mono fun _ hy => h hy)

theorem cubeMean_mono_ae (l : Level) {g g' : Triple → ℝ}
    (hg : IntegrableOn g (l.averagingCube X)) (hg' : IntegrableOn g' (l.averagingCube X))
    (h : g ≤ᵐ[volume.restrict (l.averagingCube X)] g') :
    l.cubeMean g X ≤ l.cubeMean g' X := by
  rw [l.cubeMean_eq_div, l.cubeMean_eq_div]
  exact div_le_div_of_nonneg_right (integral_mono_ae hg hg' h)
    (l.volume_real_averagingCube_pos X).le

theorem abs_cubeMean_le (l : Level) {g : Triple → ℝ} {C : ℝ}
    (h : ∀ y ∈ l.averagingCube X, |g y| ≤ C) : |l.cubeMean g X| ≤ C := by
  have hv := l.volume_real_averagingCube_pos X
  rw [l.cubeMean_eq_div, abs_div, abs_of_pos hv, div_le_iff₀ hv, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (l.volume_averagingCube_lt_top X)
    fun y hy => (Real.norm_eq_abs _).trans_le (h y hy)

theorem cubeMean_eq_comp (l : Level) {σ : Triple → Triple} (hσ : Isometry σ)
    (hm : MeasurePreserving σ (volume.restrict (l.averagingCube X))
      (volume.restrict (l.averagingCube Y))) (g : Triple → ℝ) :
    l.cubeMean g Y = l.cubeMean (g ∘ σ) X := by
  rw [l.cubeMean_eq_div, l.cubeMean_eq_div, l.volume_real_averagingCube,
    l.volume_real_averagingCube]
  exact congrArg (· / (l.α ^ 3 / 8))
    (hm.integral_comp hσ.isClosedEmbedding.measurableEmbedding g).symm

theorem cubeMean_translate (l : Level) (g : Triple → ℝ) (X Y : Triple) :
    l.cubeMean g Y = l.cubeMean (fun y => g (l.Φ Y - l.Φ X + y)) X := by
  have := volume_triple_isAddHaarMeasure
  have hi : Isometry (fun y => l.Φ Y - l.Φ X + y) := Isometry.of_dist_eq (dist_add_left _)
  apply l.cubeMean_eq_comp hi _ g
  have hm := (measurePreserving_add_left volume (l.Φ Y - l.Φ X)).restrict_preimage
    (l.measurableSet_averagingCube Y)
  have he := hi.preimage_closedBall (l.Φ X) (l.α / 4)
  simp only [sub_add_cancel] at he
  rwa [averagingCube, he] at hm

def θ (l : Level) : ℝ := l.ε ^ 500 / l.α ^ 3

theorem θ_eq_ε_pow (l : Level) : l.θ = l.ε ^ 437 := by
  rw [θ, α, ← pow_mul, div_eq_mul_inv, ← pow_sub₀ _ l.ε_pos.ne' (by decide : 21 * 3 ≤ 500)]

theorem θ_pos (l : Level) : 0 < l.θ := by
  rw [l.θ_eq_ε_pow]
  exact pow_pos l.ε_pos _

theorem ρ_pos (l : Level) : 0 < l.ρ := pow_pos l.ε_pos 7

theorem ρ_lt_one (l : Level) : l.ρ < 1 :=
  pow_lt_one₀ l.ε_pos.le (by linarith only [l.ε_lt_half]) (by decide : 7 ≠ 0)

theorem eight_mul_θ_lt (l : Level) : 8 * l.θ < l.ρ / 1000 := by
  have he : l.ε ^ 430 ≤ l.ε :=
    pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half]) (by decide)
  have h : 8 * l.ε ^ 430 < 1 / 1000 := by linarith only [he, l.ε_le]
  rw [show l.θ = l.ε ^ 430 * l.ρ by rw [l.θ_eq_ε_pow, ρ, ← pow_add], ← mul_assoc]
  exact (mul_lt_mul_of_pos_right h l.ρ_pos).trans_eq (by ring)

def meanP (l : Level) (f : Reading) : Reading := fun W k U =>
  l.cubeMean (onTriple (extendedP f)) (W, k, U)

def tiltedP (l : Level) (f : Reading) : Reading := fun W k U =>
  l.meanP f W k U + l.ρ / 1000 * (1 - W)

theorem meanP_reflect (l : Level) (f : Reading) (W k U : ℝ) :
    l.meanP f (2 - W) (-k) U = -l.meanP f W k U := by
  have hm := l.measurePreserving_rightAnglePoint_averagingCube (W, k, U)
  refine (l.cubeMean_eq_comp rightAnglePoint_isometry hm (onTriple (extendedP f))).trans ?_
  simp only [cubeMean, Function.comp_apply, extendedP_rightAnglePoint, average_fun_neg, meanP]

theorem meanP_odd (l : Level) (f : Reading) (k U : ℝ) :
    l.meanP f 1 (-k) U = -l.meanP f 1 k U := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using l.meanP_reflect f 1 k U

theorem tiltedP_one (l : Level) (f : Reading) (k U : ℝ) :
    l.tiltedP f 1 k U = l.meanP f 1 k U := by
  simp [tiltedP]

theorem tiltedP_odd (l : Level) (f : Reading) (k U : ℝ) :
    l.tiltedP f 1 (-k) U = -l.tiltedP f 1 k U := by
  rw [l.tiltedP_one, l.tiltedP_one, l.meanP_odd]

theorem abs_tilt_le (l : Level) (hW : W ∈ Icc l.s 1) :
    |l.ρ / 1000 * (1 - W)| ≤ l.ρ / 1000 := by
  have h := div_pos l.ρ_pos (by norm_num : (0 : ℝ) < 1000)
  rw [abs_mul, abs_of_pos h, abs_of_nonneg (sub_nonneg.mpr hW.2)]
  exact mul_le_of_le_one_right h.le (sub_le_self _ (l.s_pos.le.trans hW.1))

theorem three_add_ρ_div_lt_four (l : Level) : 3 + l.ρ / 1000 < 4 := by
  linarith only [l.ρ_lt_one]

end Level

theorem Input.integrableOn_extendedP (hf : Input f p) (l : Level) :
    IntegrableOn (onTriple (extendedP f)) l.extendedBox := by
  obtain ⟨_, hK⟩ := hf.exists_lipschitzOnWith_extendedP l
  exact hK.continuousOn.integrableOn_compact l.isCompact_extendedBox

theorem Input.meanP_reverse (hf : Input f p) (l : Level) (hX : (W, k, U) ∈ l.programBox) :
    l.meanP f W (-k) (-U) = l.meanP f W k U := by
  have hm := l.measurePreserving_reversalPoint_averagingCube (W, k, U)
  refine (l.cubeMean_eq_comp reversalPoint_isometry hm (onTriple (extendedP f))).trans ?_
  exact l.cubeMean_congr fun _ hy =>
    hf.extendedP_reversalPoint l (l.averagingCube_subset_extendedBox hX hy)

theorem Input.tiltedP_reverse (hf : Input f p) (l : Level) (hX : (W, k, U) ∈ l.programBox) :
    l.tiltedP f W (-k) (-U) = l.tiltedP f W k U := by
  rw [Level.tiltedP, Level.tiltedP, hf.meanP_reverse l hX]

theorem Input.abs_meanP_le_three (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    |onTriple (l.meanP f) X| ≤ 3 :=
  l.abs_cubeMean_le (X := X) fun _ hy =>
    hf.abs_extendedP_le_three l (l.averagingCube_subset_extendedBox hX hy)

theorem Input.abs_tiltedP_le (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    |onTriple (l.tiltedP f) X| ≤ 3 + l.ρ / 1000 :=
  (abs_add_le _ _).trans (add_le_add (hf.abs_meanP_le_three l hX) (l.abs_tilt_le hX.1))

theorem Input.abs_tiltedP_lt_four (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    |onTriple (l.tiltedP f) X| < 4 :=
  (hf.abs_tiltedP_le l hX).trans_lt l.three_add_ρ_div_lt_four

theorem Input.cubeMean_extendedD_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    l.cubeMean (extendedD f p) X ≤ 8 * l.θ := by
  rw [l.cubeMean_eq_div]
  refine (div_le_div_of_nonneg_right
    (hf.integral_extendedD_le_of_subset l hA (l.averagingCube_subset_extendedBox hX))
    (l.volume_real_averagingCube_pos X).le).trans_eq ?_
  rw [l.volume_real_averagingCube, div_div_eq_mul_div, mul_comm, mul_div_assoc, Level.θ]

end DelaunayDirect.WeakPrice.Repair
