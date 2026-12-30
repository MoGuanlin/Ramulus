module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingSensitivity
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Metric MeasureTheory

variable {b : ℕ} {V w k u : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p c a : StripPoint}

def programBox (b : ℕ) : Set StripPoint :=
  Icc (s b) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-T b) (T b)

def cubeCenter (b : ℕ) (p : StripPoint) : StripPoint :=
  (α b + (1 - α b) * p.1, (1 - α b) * p.2.1, p.2.2)

def cubeOffsets (b : ℕ) : Set StripPoint := closedBall 0 (α b / 4)

def cubeDomain (b : ℕ) : Set StripPoint :=
  {c | ∀ a ∈ cubeOffsets b, c + a ∈ interior (foldedBox b)}

theorem α_pos (b : ℕ) : 0 < α b := pow_pos (ε_pos b) _

theorem α_le_one (b : ℕ) : α b ≤ 1 := pow_le_one₀ (ε_pos b).le (ε_le_one b)

theorem isCompact_cubeOffsets (b : ℕ) : IsCompact (cubeOffsets b) := isCompact_closedBall _ _

theorem isOpen_cubeDomain (b : ℕ) : IsOpen (cubeDomain b) := by
  refine isOpen_iff_forall_mem_open.mpr fun c hc => ?_
  have hs : {c} ×ˢ cubeOffsets b ⊆ (fun z : StripPoint × StripPoint => z.1 + z.2) ⁻¹'
      interior (foldedBox b) := by
    rintro ⟨x, a⟩ ⟨hx, ha⟩
    change x = c at hx
    subst x
    exact hc a ha
  obtain ⟨U, W, hU, _, hu, hw, h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_cubeOffsets b) (isOpen_interior.preimage (continuous_fst.add continuous_snd)) hs
  exact ⟨U, fun x hx a ha => h (show (x, a) ∈ U ×ˢ W from ⟨hx, hw ha⟩), hU, hu rfl⟩

theorem cubeCenter_mem_cubeDomain (hb : 32 ≤ b) (hp : p ∈ programBox b) :
    cubeCenter b p ∈ cubeDomain b := by
  have hs : s b ≤ 1 / 2 := by
    rw [s, ε_eq_inv_pow, inv_pow, ← pow_mul, one_div]
    exact (inv_le_inv₀ (by positivity) zero_lt_two).mpr
      (le_self_pow₀ one_le_two (by omega))
  have hα := α_pos b
  have h₁ := α_le_one b
  have hm := sub_nonneg.mpr h₁
  have hw := mul_le_mul_of_nonneg_left hp.1.1 hm
  have hw' := mul_le_mul_of_nonneg_left hp.1.2 hm
  have hk := mul_le_mul_of_nonneg_left hp.2.1.1 hm
  have hk' := mul_le_mul_of_nonneg_left hp.2.1.2 hm
  intro a ha
  simp only [cubeOffsets, mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs, abs_le] at ha
  simp only [foldedBox, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo, cubeCenter,
    Prod.fst_add, Prod.snd_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hw, mul_le_mul_of_nonneg_left hs hα.le, hα, ha.1.1]
  · linarith only [hw', hs, h₁, ha.1.2]
  · linarith only [hk, hα, ha.2.1.1]
  · linarith only [hk', hα, ha.2.1.2]
  · linarith only [hp.2.2.1, h₁, ha.2.2.1]
  · linarith only [hp.2.2.2, h₁, ha.2.2.2]

theorem samplingCube_subset_interior (hb : 32 ≤ b) (hp : p ∈ programBox b) :
    closedBall (cubeCenter b p) (α b / 4) ⊆ interior (foldedBox b) := by
  intro q hq
  rw [mem_closedBall, dist_eq_norm] at hq
  simpa only [add_sub_cancel] using
    cubeCenter_mem_cubeDomain hb hp _ (mem_closedBall_zero_iff.mpr hq)

theorem volume_real_cube (b : ℕ) (c : StripPoint) :
    volume.real (closedBall c (α b / 4)) = (α b / 2) ^ 3 := by
  obtain ⟨w, k, u⟩ := c
  have hα := α_pos b
  have h (x : ℝ) : volume.real (closedBall x (α b / 4)) = α b / 2 := by
    rw [Real.closedBall_eq_Icc, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [← closedBall_prod_same, ← closedBall_prod_same, Measure.volume_eq_prod,
    measureReal_prod_prod, Measure.volume_eq_prod, measureReal_prod_prod, h, h, h]
  ring

theorem volume_real_cubeOffsets_pos (b : ℕ) : 0 < volume.real (cubeOffsets b) := by
  rw [cubeOffsets, volume_real_cube]
  have := α_pos b
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cubeMean (b : ℕ) (F : StripPoint → E) (c : StripPoint) : E :=
  ⨍ a in cubeOffsets b, F (c + a)

theorem cubeMean_eq_setAverage (b : ℕ) (F : StripPoint → E) (c : StripPoint) :
    cubeMean b F c = ⨍ x in closedBall c (α b / 4), F x := by
  have : Measure.IsAddHaarMeasure (volume : Measure StripPoint) := by
    simp only [StripPoint, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  have h := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) F (closedBall c (α b / 4))
  rw [preimage_add_left_closedBall, neg_add_cancel] at h
  rw [cubeMean, cubeOffsets, setAverage_eq, setAverage_eq, volume_real_cube, volume_real_cube, h]

theorem norm_cubeMean_le {F : StripPoint → E} {C : ℝ}
    (h : ∀ a ∈ cubeOffsets b, ‖F (c + a)‖ ≤ C) : ‖cubeMean b F c‖ ≤ C := by
  have hv := volume_real_cubeOffsets_pos b
  rw [cubeMean, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv).le,
    inv_mul_le_iff₀ hv, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_cubeOffsets b).measure_lt_top h

def sampledValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) : ℝ :=
  cubeMean b (foldedValue b Q) (cubeCenter b p)

theorem abs_sampledValue_le_three (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    |sampledValue b Q p| ≤ 3 := by
  rw [← Real.norm_eq_abs, sampledValue]
  apply norm_cubeMean_le
  intro a ha
  rw [Real.norm_eq_abs]
  exact abs_foldedValue_le_three hq hb hV₀ hV (interior_subset (cubeCenter_mem_cubeDomain hb hp a ha))

private theorem average_offsets_comp (b : ℕ) {g : StripPoint → StripPoint}
    (hm : MeasurePreserving g volume volume) (he : MeasurableEmbedding g)
    (hn : ∀ a, ‖g a‖ = ‖a‖) (F : StripPoint → ℝ) :
    (⨍ a in cubeOffsets b, F a) = ⨍ a in cubeOffsets b, F (g a) := by
  have hs : g ⁻¹' cubeOffsets b = cubeOffsets b := by
    ext a
    simp only [mem_preimage, cubeOffsets, mem_closedBall_zero_iff, hn]
  rw [setAverage_eq, setAverage_eq, ← hm.setIntegral_preimage_emb he F, hs]

theorem sampledValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (w, k, u) ∈ programBox b) :
    sampledValue b Q (w, -k, -u) = sampledValue b Q (w, k, u) := by
  let g (a : StripPoint) : StripPoint := (a.1, -a.2.1, -a.2.2)
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hm : MeasurePreserving g volume volume := by
    simp only [StripPoint, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (hn.prod hn)
  have he : MeasurableEmbedding g :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_neg.prodMap measurableEmbedding_neg)
  unfold sampledValue cubeMean
  rw [average_offsets_comp b hm he (by intro a; simp [g, Prod.norm_def])]
  apply setAverage_congr_fun (isCompact_cubeOffsets b).measurableSet
  filter_upwards with a ha
  have hx := interior_subset (cubeCenter_mem_cubeDomain hb hp a ha)
  obtain ⟨x, y, z⟩ := a
  simp only [cubeCenter, g, Prod.mk_add_mk, mul_neg] at hx ⊢
  simpa only [neg_add] using foldedValue_reverse hq hb hx

theorem sampledValue_reflect_one (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (k u : ℝ) :
    sampledValue b Q (1, -k, u) = -sampledValue b Q (1, k, u) := by
  let g (a : StripPoint) : StripPoint := (-a.1, -a.2.1, a.2.2)
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hm : MeasurePreserving g volume volume := by
    simp only [StripPoint, Measure.volume_eq_prod]
    exact hn.prod (hn.prod (MeasurePreserving.id _))
  have he : MeasurableEmbedding g :=
    measurableEmbedding_neg.prodMap (measurableEmbedding_neg.prodMap MeasurableEmbedding.id)
  unfold sampledValue cubeMean
  rw [average_offsets_comp b hm he (by intro a; simp [g, Prod.norm_def]), ← average_neg]
  apply setAverage_congr_fun (isCompact_cubeOffsets b).measurableSet
  filter_upwards with a _
  change foldedValue _ _ _ = -foldedValue _ _ _
  rw [← foldedValue_reflect]
  congr 1
  ext <;> simp [cubeCenter, g, reflectStrip] <;> ring

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
