module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingCubeDerivatives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Metric MeasureTheory

variable {b : ℕ} {V τ l₁ l₂ : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
  {p c d : StripPoint} {a : RowCoords} {D E : RowData}

theorem programBox_subset_foldedBox (b : ℕ) : programBox b ⊆ foldedBox b := by
  intro p hp
  refine ⟨⟨hp.1.1, ?_⟩, hp.2.1, ?_, ?_⟩
  · linarith only [hp.1.2, s_le_one b]
  · linarith only [hp.2.2.1]
  · linarith only [hp.2.2.2]

theorem norm_trueRowCoords_sub_le (p q : StripPoint) :
    ‖trueRowCoords p - trueRowCoords q‖ ≤ ‖p - q‖ := by
  have hd (u : ℝ) : ‖d_r (tanh u)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (d_r_tanh_pos u).le]
    exact sub_le_self _ (sq_nonneg _)
  have hu := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_tanh_d_r x).hasDerivWithinAt) (fun x _ => hd x)
    (mem_univ q.2.2) (mem_univ p.2.2)
  rw [one_mul] at hu
  simp only [trueRowCoords, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le_max le_rfl (max_le_max le_rfl hu)

theorem norm_cubeCenter_sub_self_le (hp : p ∈ programBox b) :
    ‖cubeCenter b p - p‖ ≤ α b := by
  have he : cubeCenter b p - p = α b • ((1 - p.1, -p.2.1, 0) : StripPoint) := by
    ext <;> simp [cubeCenter] <;> ring
  rw [he, norm_smul, Real.norm_of_nonneg (α_pos b).le]
  apply mul_le_of_le_one_right (α_pos b).le
  simp only [norm_prod_le_iff, Real.norm_eq_abs, abs_neg, abs_zero,
    abs_of_nonneg (sub_nonneg.mpr hp.1.2)]
  exact ⟨sub_le_self _ ((s_pos b).le.trans hp.1.1), abs_le.mpr hp.2.1, zero_le_one⟩

theorem norm_trueRowCoords_sub_cube_le (hp : p ∈ programBox b) (hd : d ∈ cubeOffsets b) :
    ‖trueRowCoords p - trueRowCoords (cubeCenter b p + d)‖ ≤ 2 * α b := by
  rw [norm_sub_rev]
  refine (norm_trueRowCoords_sub_le _ _).trans ?_
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  linarith only [norm_cubeCenter_sub_self_le hp, mem_closedBall_zero_iff.mp hd, α_pos b]

theorem samplingRows_affine {x y : ℝ} (hxy : x + y = 1) :
    samplingRows V τ l₁ l₂ a (x • D + y • E) =
      x • samplingRows V τ l₁ l₂ a D + y • samplingRows V τ l₁ l₂ a E := by
  rw [eq_sub_of_add_eq' hxy]
  ext <;> simp only [samplingRows, rowC, rowG, rowV, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem samplingRows_cubeMean_le {F : StripPoint → RowData} {L : ℝ × ℝ}
    (hi : IntegrableOn (fun d => F (c + d)) (cubeOffsets b))
    (h : ∀ d ∈ cubeOffsets b, samplingRows V τ l₁ l₂ a (F (c + d)) ≤ L) :
    samplingRows V τ l₁ l₂ a (cubeMean b F c) ≤ L := by
  have hc : Continuous (samplingRows V τ l₁ l₂ a) := by
    unfold samplingRows rowC rowG rowV
    fun_prop
  have hs : Convex ℝ (samplingRows V τ l₁ l₂ a ⁻¹' Iic L) := by
    intro D hD E hE x y hx hy hxy
    rw [mem_preimage, samplingRows_affine hxy]
    exact ((convex_Iic L.1).prod (convex_Iic L.2)) hD hE hx hy hxy
  have hm := isCompact_cubeOffsets b
  exact hs.set_average_mem (isClosed_Iic.preimage hc)
    (ENNReal.toReal_pos_iff.mp (volume_real_cubeOffsets_pos b)).1.ne' hm.measure_lt_top.ne
    ((ae_restrict_mem hm.measurableSet).mono h) hi

theorem samplingRows_cubeMean_foldedData_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    let L := ε b ^ 9 + 100 * B b * α b
    samplingRows V τ l₁ l₂ (trueRowCoords p)
      (cubeMean b (foldedData b Q) (cubeCenter b p)) ≤ (L, L) := by
  have hc := cubeCenter_mem_cubeDomain hb hp
  have ha := trueRowCoords_mem_rowBox (programBox_subset_foldedBox b hp)
  refine samplingRows_cubeMean_le (cubeMean_foldedData hq hb hV₀ hV hc).1 ?_
  intro d hd
  simpa only [show 50 * B b * (2 * α b) = 100 * B b * α b by ring] using
    samplingRows_foldedData_le_of_near hq hb hV₀ hV (interior_subset (hc d hd)) ha
      (norm_trueRowCoords_sub_cube_le hp hd) hτ hl hl₂

theorem norm_contractData_sub_le (hD : ‖D‖ ≤ B b) :
    ‖contractData b D - D‖ ≤ B b * α b := by
  have h₀ := mul_nonneg ((norm_nonneg _).trans hD) (α_pos b).le
  have h (x : ℝ) (hx : ‖x‖ ≤ B b) : ‖(1 - α b) * x - x‖ ≤ B b * α b := by
    rw [sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul,
      Real.norm_of_nonneg (α_pos b).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (α_pos b).le
  simp only [norm_prod_le_iff] at hD
  simp only [contractData, norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  exact ⟨h₀, h _ hD.2.1, h _ hD.2.2.1, h₀⟩

theorem samplingRows_contractData_le {L : ℝ} (ha : a ∈ rowBox b) (hD : ‖D‖ ≤ B b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (h : samplingRows V τ l₁ l₂ a D ≤ (L, L)) :
    let L' := L + 20 * B b * α b
    samplingRows V τ l₁ l₂ a (contractData b D) ≤ (L', L') := by
  have hd := norm_prod_le_iff.mp
    (norm_samplingRows_sub_data_le V ha (norm_contractData_sub_le hD) hτ hl)
  have step {x y : ℝ} (hx : x ≤ L) (hy : ‖y - x‖ ≤ 20 * (B b * α b)) :
      y ≤ L + 20 * B b * α b := by
    rw [Real.norm_eq_abs, ← mul_assoc] at hy
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hy)).trans (add_le_add hx le_rfl)
  exact ⟨step h.1 hd.1, step h.2 hd.2⟩

theorem samplingRows_sampledValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    let L := ε b ^ 9 + 120 * B b * α b
    samplingRows V τ l₁ l₂ (trueRowCoords p) (valueSlopes (sampledValue b Q) p) ≤ (L, L) := by
  have ha := trueRowCoords_mem_rowBox (programBox_subset_foldedBox b hp)
  have hD := norm_cubeMean_foldedData_le hq hb hV₀ hV (cubeCenter_mem_cubeDomain hb hp)
  have h := samplingRows_cubeMean_foldedData_le hq hb hV₀ hV hp hτ hl hl₂
  rw [valueSlopes_sampledValue hq hb hV₀ hV hp]
  simpa only [show ε b ^ 9 + 100 * B b * α b + 20 * B b * α b =
    ε b ^ 9 + 120 * B b * α b by ring] using samplingRows_contractData_le ha hD hτ hl h

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
