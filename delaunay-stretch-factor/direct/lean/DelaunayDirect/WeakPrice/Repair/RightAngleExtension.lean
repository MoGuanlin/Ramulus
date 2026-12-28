module

public import DelaunayDirect.WeakPrice.Repair.NormalizedTransport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped NNReal

variable {f : Reading} {p W k : ℝ}

theorem Level.convex_box (l : Level) : Convex ℝ l.box :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

private theorem contDiff_tanh : ContDiff ℝ 1 tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh fun U => (cosh_pos U).ne'

theorem contDiffOn_signedChart (l : Level) (τ : ℝ) :
    ContDiffOn ℝ 1 (signedChart τ) l.box := by
  have ht : ContDiffOn ℝ 1 (fun y : Triple => t y.1) l.box := by
    unfold t
    fun_prop (disch := exact fun y hy => (add_pos one_pos (l.w_pos_of_mem_box hy)).ne')
  have hr : ContDiffOn ℝ 1 (fun y : Triple => tanh y.2.2) l.box :=
    (contDiff_tanh.comp (f := fun y : Triple => y.2.2) (by fun_prop)).contDiffOn
  unfold signedChart z
  exact ht.prodMk (ContDiffOn.prodMk (by fun_prop) (by fun_prop))

private def normalizedValue (q : Triple) : ℝ :=
  (2 * q.1 - q.2.1 - tanh q.2.2 * q.2.1) / d (tanh q.2.2)

private theorem contDiff_normalizedValue : ContDiff ℝ 1 normalizedValue := by
  have hr : ContDiff ℝ 1 (fun q : Triple => tanh q.2.2) :=
    contDiff_tanh.comp (f := fun q : Triple => q.2.2) (by fun_prop)
  have hd : ContDiff ℝ 1 (fun q : Triple => d (tanh q.2.2)) := by unfold d; fun_prop
  unfold normalizedValue
  fun_prop (disch := exact fun q => (d_pos (abs_tanh_lt_one q.2.2)).ne')

theorem Input.exists_lipschitzOnWith_P (hf : Input f p) (l : Level) :
    ∃ K, LipschitzOnWith K (onTriple (P f)) l.box := by
  obtain ⟨K, hK⟩ := (contDiffOn_signedChart l (-1)).exists_lipschitzOnWith
    one_ne_zero l.convex_box l.isCompact_box
  rw [funext signedChart_neg_one] at hK
  have hc := l.isCompact_box.image_of_continuousOn hK.continuousOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (hf.regular.mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨t_mem (l.w_pos_of_mem_box hy), hy.2.1, z_mem (abs_tanh_lt_one _).le⟩))
  have hdata := (hL.comp hK (mapsTo_image _ _)).prodMk LipschitzWith.prod_snd.lipschitzOnWith
  obtain ⟨M, hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (l.isCompact_box.image_of_continuousOn hdata.continuousOn)
    contDiff_normalizedValue.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, hM.comp hdata (mapsTo_image _ _)⟩

def Level.extendedBox (l : Level) : Set Triple :=
  Icc l.s (2 - l.s) ×ˢ Icc (-1) 1 ×ˢ Icc (-l.T - 1) (l.T + 1)

theorem Level.isCompact_extendedBox (l : Level) : IsCompact l.extendedBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem Level.measurableSet_extendedBox (l : Level) : MeasurableSet l.extendedBox :=
  l.isCompact_extendedBox.measurableSet

theorem Level.convex_extendedBox (l : Level) : Convex ℝ l.extendedBox :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

def rightAnglePoint (y : Triple) : Triple := (2 - y.1, -y.2.1, y.2.2)

def reversalPoint (y : Triple) : Triple := (y.1, -y.2.1, -y.2.2)

theorem rightAnglePoint_involutive : Function.Involutive rightAnglePoint := by
  intro y
  simp [rightAnglePoint]

theorem rightAnglePoint_isometry : Isometry rightAnglePoint := by
  refine Isometry.of_dist_eq fun y y' => ?_
  simp only [rightAnglePoint, Prod.dist_eq, dist_sub_left, dist_neg_neg]

theorem reversalPoint_isometry : Isometry reversalPoint := by
  refine Isometry.of_dist_eq fun y y' => ?_
  simp only [reversalPoint, Prod.dist_eq, dist_neg_neg]

theorem Level.rightAnglePoint_mapsTo_extendedBox (l : Level) :
    MapsTo rightAnglePoint l.extendedBox l.extendedBox :=
  fun _ hy => ⟨⟨le_sub_comm.mp hy.1.2, sub_le_sub_left hy.1.1 _⟩,
    abs_le.mp ((abs_neg _).trans_le (abs_le.mpr hy.2.1)), hy.2.2⟩

theorem Level.box_subset_extendedBox (l : Level) : l.box ⊆ l.extendedBox := by
  intro y hy
  exact ⟨⟨hy.1.1, by linarith only [hy.1.1, hy.1.2]⟩, hy.2⟩

theorem Level.mem_box_of_le (l : Level) {y : Triple} (hy : y ∈ l.extendedBox) (h : y.1 ≤ 1) :
    y ∈ l.box := ⟨⟨hy.1.1, h⟩, hy.2⟩

theorem Level.rightAnglePoint_mem_box (l : Level) {y : Triple} (hy : y ∈ l.extendedBox)
    (h : 1 ≤ y.1) : rightAnglePoint y ∈ l.box :=
  l.mem_box_of_le (l.rightAnglePoint_mapsTo_extendedBox hy) (show 2 - y.1 ≤ 1 by linarith)

theorem Level.extendedBox_eq_union (l : Level) :
    l.extendedBox = l.box ∪ rightAnglePoint ⁻¹' l.box := by
  ext y
  constructor
  · intro hy
    exact (le_total y.1 1).imp (l.mem_box_of_le hy) (l.rightAnglePoint_mem_box hy)
  · rintro (hy | hy)
    · exact l.box_subset_extendedBox hy
    · have h := l.rightAnglePoint_mapsTo_extendedBox (l.box_subset_extendedBox
        (show rightAnglePoint y ∈ l.box from hy))
      rwa [rightAnglePoint_involutive y] at h

def extendedP (f : Reading) : Reading := fun W k U =>
  if W ≤ 1 then P (symmReading f) W k U else -P (symmReading f) (2 - W) (-k) U

theorem extendedP_of_le (f : Reading) (h : W ≤ 1) (k U : ℝ) :
    extendedP f W k U = P (symmReading f) W k U := ite_eq_left h

theorem extendedP_of_ge (f : Reading) (h : 1 ≤ W) (k U : ℝ) :
    extendedP f W k U = -P (symmReading f) (2 - W) (-k) U := by
  rcases h.eq_or_lt with rfl | h
  · rw [extendedP_of_le f le_rfl, show (2 : ℝ) - 1 = 1 by norm_num, P_symm_odd, neg_neg]
  · exact ite_eq_right h.not_ge

theorem extendedP_eqOn_box (f : Reading) (l : Level) :
    EqOn (onTriple (extendedP f)) (onTriple (P (symmReading f))) l.box :=
  fun _ hy => extendedP_of_le f hy.1.2 _ _

theorem extendedP_reflect (f : Reading) (W k U : ℝ) :
    extendedP f (2 - W) (-k) U = -extendedP f W k U := by
  rcases le_total W 1 with h | h
  · rw [extendedP_of_ge f (show 1 ≤ 2 - W by linarith), sub_sub_cancel, neg_neg,
      extendedP_of_le f h]
  · rw [extendedP_of_le f (show 2 - W ≤ 1 by linarith), extendedP_of_ge f h, neg_neg]

theorem extendedP_rightAnglePoint (f : Reading) (y : Triple) :
    onTriple (extendedP f) (rightAnglePoint y) = -onTriple (extendedP f) y :=
  extendedP_reflect f y.1 y.2.1 y.2.2

theorem Input.extendedP_reverse (hf : Input f p) (hW : W ∈ Ioo (0 : ℝ) 2) (hk : |k| ≤ 1)
    (U : ℝ) : extendedP f W (-k) (-U) = extendedP f W k U := by
  rcases le_total W 1 with h | h
  · rw [extendedP_of_le f h, extendedP_of_le f h]
    exact hf.symmReading.P_reverse hW.1 hk U
  · rw [extendedP_of_ge f h, extendedP_of_ge f h]
    exact congrArg Neg.neg (hf.symmReading.P_reverse (sub_pos.mpr hW.2)
      ((abs_neg k).trans_le hk) U)

theorem Input.extendedP_reversalPoint (hf : Input f p) (l : Level) {y : Triple}
    (hy : y ∈ l.extendedBox) :
    onTriple (extendedP f) (reversalPoint y) = onTriple (extendedP f) y :=
  hf.extendedP_reverse ⟨l.s_pos.trans_le hy.1.1, hy.1.2.trans_lt (sub_lt_self _ l.s_pos)⟩
    (abs_le.mpr hy.2.1) y.2.2

theorem Input.abs_extendedP_le_three (hf : Input f p) (l : Level) {y : Triple}
    (hy : y ∈ l.extendedBox) : |onTriple (extendedP f) y| ≤ 3 := by
  have h (q : Triple) (hq : q ∈ l.box) : |onTriple (extendedP f) q| ≤ 3 := by
    rw [extendedP_eqOn_box f l hq]
    exact hf.symmReading.abs_P_le_three (l.w_pos_of_mem_box hq) (abs_le.mpr hq.2.1) q.2.2
  rw [l.extendedBox_eq_union] at hy
  rcases hy with hy | hy
  · exact h y hy
  · simpa only [extendedP_rightAnglePoint, abs_neg] using h (rightAnglePoint y) hy

theorem lipschitzOnWith_of_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {g F : X → ℝ} {K : ℝ≥0} (hS : Convex ℝ S) (hg : ContinuousOn g S) (a : ℝ)
    (h₁ : LipschitzOnWith K F (S ∩ {y | g y ≤ a}))
    (h₂ : LipschitzOnWith K F (S ∩ {y | a ≤ g y})) : LipschitzOnWith K F S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  wlog hyz : g y ≤ g z generalizing y z
  · rw [dist_comm, dist_comm y z]
    exact this z hz y hy (le_of_not_ge hyz)
  rcases le_or_gt (g z) a with h | h
  · exact h₁.dist_le_mul y ⟨hy, hyz.trans h⟩ z ⟨hz, h⟩
  rcases le_or_gt a (g y) with h' | h'
  · exact h₂.dist_le_mul y ⟨hy, h'⟩ z ⟨hz, h'.trans hyz⟩
  have hsub := hS.segment_subset hy hz
  obtain ⟨q, hq, he⟩ := (convex_segment y z).isPreconnected.intermediate_value
    (left_mem_segment ℝ y z) (right_mem_segment ℝ y z) (hg.mono hsub)
    (show a ∈ Icc (g y) (g z) from ⟨h'.le, h.le⟩)
  calc
    dist (F y) (F z) ≤ dist (F y) (F q) + dist (F q) (F z) := dist_triangle _ _ _
    _ ≤ K * dist y q + K * dist q z :=
      add_le_add (h₁.dist_le_mul y ⟨hy, h'.le⟩ q ⟨hsub hq, he.le⟩)
        (h₂.dist_le_mul q ⟨hsub hq, he.ge⟩ z ⟨hz, h.le⟩)
    _ = K * dist y z := by rw [← mul_add, dist_add_dist_of_mem_segment hq]

theorem lipschitzOnWith_extendedP (l : Level) {K : ℝ≥0}
    (hK : LipschitzOnWith K (onTriple (P (symmReading f))) l.box) :
    LipschitzOnWith K (onTriple (extendedP f)) l.extendedBox := by
  have hleft : LipschitzOnWith K (onTriple (extendedP f)) l.box := by
    intro y hy z hz
    rw [extendedP_eqOn_box f l hy, extendedP_eqOn_box f l hz]
    exact hK hy hz
  apply lipschitzOnWith_of_split l.convex_extendedBox continuous_fst.continuousOn 1
  · exact hleft.mono fun _ hy => l.mem_box_of_le hy.1 hy.2
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have h := hleft.dist_le_mul _ (l.rightAnglePoint_mem_box hy.1 hy.2)
      _ (l.rightAnglePoint_mem_box hz.1 hz.2)
    simpa only [extendedP_rightAnglePoint, dist_neg_neg, rightAnglePoint_isometry.dist_eq] using h

theorem Input.exists_lipschitzOnWith_extendedP (hf : Input f p) (l : Level) :
    ∃ K, LipschitzOnWith K (onTriple (extendedP f)) l.extendedBox := by
  obtain ⟨K, hK⟩ := hf.symmReading.exists_lipschitzOnWith_P l
  exact ⟨K, lipschitzOnWith_extendedP l hK⟩

end DelaunayDirect.WeakPrice.Repair
