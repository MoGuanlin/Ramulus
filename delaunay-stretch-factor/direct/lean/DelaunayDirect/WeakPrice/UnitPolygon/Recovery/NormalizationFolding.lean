module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.NormalizationBounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {V w k u : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p q : StripPoint}

private theorem abs_sub_le_of_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {g F : E → ℝ} {L : ℝ} (hs : Convex ℝ S) (hg : Continuous g)
    (hl : ∀ ⦃x y⦄, x ∈ S → y ∈ S → g x ≤ 1 → g y ≤ 1 → |F x - F y| ≤ L * ‖x - y‖)
    (hr : ∀ ⦃x y⦄, x ∈ S → y ∈ S → 1 ≤ g x → 1 ≤ g y → |F x - F y| ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : |F x - F y| ≤ L * ‖x - y‖ := by
  wlog hxy : g x ≤ g y generalizing x y
  · rw [abs_sub_comm, norm_sub_rev]
    exact this hy hx (le_of_not_ge hxy)
  rcases le_total (g y) 1 with hy' | hy'
  · exact hl hx hy (hxy.trans hy') hy'
  rcases le_total 1 (g x) with hx' | hx'
  · exact hr hx hy hx' (hx'.trans hxy)
  obtain ⟨z, hz, he⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hg.continuousOn
    (show 1 ∈ Icc (g x) (g y) from ⟨hx', hy'⟩)
  have hz' := hs.segment_subset hx hy hz
  have hd := dist_add_dist_of_mem_segment hz
  simp only [dist_eq_norm] at hd
  refine (abs_sub_le _ (F z) _).trans ?_
  rw [← hd, mul_add]
  exact add_le_add (hl hx hz' hx' he.le) (hr hz' hy he.ge hy')

def β₀ (w : ℝ) : ℝ := 1 - |w - 1|

def foldedX (w : ℝ) : ℝ := stripX (β₀ w)

def foldedC (w : ℝ) : ℝ := if w ≤ 1 then stripC (β₀ w) else -stripC (β₀ w)

theorem β₀_of_le (hw : w ≤ 1) : β₀ w = w := by
  rw [β₀, abs_of_nonpos (sub_nonpos.mpr hw)]
  ring

theorem β₀_of_ge (hw : 1 ≤ w) : β₀ w = 2 - w := by
  rw [β₀, abs_of_nonneg (sub_nonneg.mpr hw)]
  ring

theorem foldedC_of_le (hw : w ≤ 1) : foldedC w = stripC w := by
  rw [foldedC, ite_eq_left hw, β₀_of_le hw]

theorem foldedC_of_ge (hw : 1 ≤ w) : foldedC w = -stripC (2 - w) := by
  rcases hw.eq_or_lt with rfl | h
  · norm_num [foldedC_of_le le_rfl, stripC]
  · rw [foldedC, ite_eq_right h.not_ge, β₀_of_ge h.le]

theorem β₀_mem_Icc (hw : w ∈ Icc (s b) (2 - s b)) : β₀ w ∈ Icc (s b) 1 := by
  refine ⟨?_, sub_le_self _ (abs_nonneg _)⟩
  rw [β₀, le_sub_comm, abs_le]
  constructor <;> linarith only [hw.1, hw.2]

theorem foldedX_mem_Icc (hw : w ∈ Icc (s b) (2 - s b)) : foldedX w ∈ Icc 0 1 :=
  stripX_mem_Icc (β₀_mem_Icc hw)

theorem abs_foldedC_le_one (hw : w ∈ Icc (s b) (2 - s b)) : |foldedC w| ≤ 1 := by
  have hc := stripC_mem_Icc (β₀_mem_Icc hw)
  unfold foldedC
  split <;> simp only [abs_neg, abs_of_nonneg hc.1, hc.2]

theorem abs_β₀_sub_le (v w : ℝ) : |β₀ v - β₀ w| ≤ |v - w| := by
  rw [β₀, β₀, sub_sub_sub_cancel_left, abs_sub_comm]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (v - 1) (w - 1)

theorem stripX_stripC_lipschitz (v w : ℝ) :
    |stripX v - stripX w| ≤ 2 * |v - w| ∧ |stripC v - stripC w| ≤ 2 * |v - w| := by
  have h : (stripX v - stripX w) ^ 2 + (stripC v - stripC w) ^ 2 ≤ (2 * |v - w|) ^ 2 := by
    calc
      _ = (2 * |v - w|) ^ 2 / ((1 + v ^ 2) * (1 + w ^ 2)) := by
        rw [mul_pow, sq_abs]
        unfold stripX stripC
        field_simp
        ring
      _ ≤ _ := div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) (by positivity),
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (by positivity)⟩

theorem abs_foldedX_sub_le (v w : ℝ) : |foldedX v - foldedX w| ≤ 2 * |v - w| :=
  (stripX_stripC_lipschitz _ _).1.trans (mul_le_mul_of_nonneg_left (abs_β₀_sub_le v w) zero_le_two)

theorem abs_foldedC_sub_le (v w : ℝ) : |foldedC v - foldedC w| ≤ 2 * |v - w| := by
  rw [← Real.norm_eq_abs (v - w)]
  refine abs_sub_le_of_split (g := fun x : ℝ => x) convex_univ continuous_id ?_ ?_
    (mem_univ v) (mem_univ w)
  · intro x y _ _ hx hy
    rw [foldedC_of_le hx, foldedC_of_le hy, Real.norm_eq_abs]
    exact (stripX_stripC_lipschitz x y).2
  · intro x y _ _ hx hy
    rw [foldedC_of_ge hx, foldedC_of_ge hy, neg_sub_neg, Real.norm_eq_abs]
    simpa only [sub_sub_sub_cancel_left] using (stripX_stripC_lipschitz (2 - y) (2 - x)).2

def foldedBox (b : ℕ) : Set StripPoint :=
  Icc (s b) (2 - s b) ×ˢ Icc (-1) 1 ×ˢ Icc (-(T b + 1)) (T b + 1)

def reflectStrip (p : StripPoint) : StripPoint := (2 - p.1, -p.2.1, p.2.2)

def reflectedValue (P : StripPoint → ℝ) (p : StripPoint) : ℝ := -P (reflectStrip p)

def foldedValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) : ℝ :=
  if p.1 ≤ 1 then normalizedValue b Q p else reflectedValue (normalizedValue b Q) p

@[simp] theorem reflectStrip_reflectStrip (p : StripPoint) : reflectStrip (reflectStrip p) = p := by
  simp [reflectStrip]

theorem norm_reflectStrip_sub (p q : StripPoint) : ‖reflectStrip p - reflectStrip q‖ = ‖p - q‖ := by
  simp only [reflectStrip, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_left,
    neg_sub_neg, norm_sub_rev q.1, norm_sub_rev q.2.1]

theorem mem_stripBox_of_le (hp : p ∈ foldedBox b) (hw : p.1 ≤ 1) : p ∈ stripBox b :=
  ⟨⟨hp.1.1, hw⟩, hp.2⟩

theorem reflectStrip_mem_stripBox (hp : p ∈ foldedBox b) (hw : 1 ≤ p.1) :
    reflectStrip p ∈ stripBox b := by
  change (2 - p.1, -p.2.1, p.2.2) ∈ stripBox b
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hp.2.2⟩ <;> linarith only [hp.1.2, hw, hp.2.1.1, hp.2.1.2]

theorem foldedValue_of_le (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (hw : p.1 ≤ 1) :
    foldedValue b Q p = normalizedValue b Q p := ite_eq_left hw

theorem foldedValue_of_ge (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (hw : 1 ≤ p.1) :
    foldedValue b Q p = reflectedValue (normalizedValue b Q) p := by
  rcases p with ⟨w, k, u⟩
  change 1 ≤ w at hw
  rcases hw.eq_or_lt with rfl | h
  · norm_num [foldedValue, reflectedValue, reflectStrip, normalizedValue_reflect_one]
  · exact ite_eq_right h.not_ge

theorem foldedValue_reflect (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) :
    foldedValue b Q (reflectStrip p) = -foldedValue b Q p := by
  rcases le_total p.1 1 with hw | hw
  · have hr : 1 ≤ (reflectStrip p).1 := by change 1 ≤ 2 - p.1; linarith
    rw [foldedValue_of_ge b Q hr, foldedValue_of_le b Q hw, reflectedValue, reflectStrip_reflectStrip]
  · have hr : (reflectStrip p).1 ≤ 1 := by change 2 - p.1 ≤ 1; linarith
    rw [foldedValue_of_le b Q hr, foldedValue_of_ge b Q hw, reflectedValue, neg_neg]

theorem foldedValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (w, k, u) ∈ foldedBox b) :
    foldedValue b Q (w, -k, -u) = foldedValue b Q (w, k, u) := by
  by_cases hw : w ≤ 1
  · simp only [foldedValue, ite_eq_left hw]
    exact normalizedValue_reverse hq hb (mem_stripBox_of_le hp hw)
  · have hr : (2 - w, -k, u) ∈ stripBox b := reflectStrip_mem_stripBox hp (le_of_not_ge hw)
    simpa only [foldedValue, ite_eq_right hw, reflectedValue, reflectStrip] using
      congrArg Neg.neg (normalizedValue_reverse hq hb hr)

theorem B_pos (b : ℕ) : 0 < B b := pow_pos (inv_pos.mpr (ε_pos b)) _

theorem norm_fderiv_normalizedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    ‖fderiv ℝ (normalizedValue b Q) p‖ ≤ 3 * B b := by
  have h := (norm_valueSlopes_normalizedValue_lt_B hq hb hV₀ hV hp).le
  simp only [valueSlopes, norm_prod_le_iff] at h
  have hB := B_pos b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : v.1 • ((1, 0, 0) : StripPoint) + v.2.1 • ((0, 1, 0) : StripPoint) +
      v.2.2 • ((0, 0, 1) : StripPoint) = v := by ext <;> simp
  have hc {a t : ℝ} (ha : ‖a‖ ≤ ‖v‖) (ht : ‖t‖ ≤ B b) : ‖a • t‖ ≤ ‖v‖ * B b := by
    rw [norm_smul]
    exact mul_le_mul ha ht (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [← he, map_add, map_add, map_smul, map_smul, map_smul]
  refine (norm_add_le_of_le (norm_add_le_of_le (hc (norm_fst_le v) h.2.1)
    (hc ((norm_fst_le v.2).trans (norm_snd_le v)) h.2.2.1))
    (hc ((norm_snd_le v.2).trans (norm_snd_le v)) h.2.2.2)).trans_eq ?_
  ring

theorem abs_normalizedValue_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) (hq' : q ∈ stripBox b) :
    |normalizedValue b Q p - normalizedValue b Q q| ≤ 3 * B b * ‖p - q‖ := by
  have hs : Convex ℝ (stripBox b) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  rw [← Real.norm_eq_abs]
  exact hs.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx => (contDiffAt_normalizedValue hq hx).differentiableAt (by norm_num))
    (fun _ hx => norm_fderiv_normalizedValue_le hq hb hV₀ hV hx) hq' hp

theorem abs_foldedValue_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b) (hq' : q ∈ foldedBox b) :
    |foldedValue b Q p - foldedValue b Q q| ≤ 3 * B b * ‖p - q‖ := by
  have hs : Convex ℝ (foldedBox b) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  refine abs_sub_le_of_split hs continuous_fst ?_ ?_ hp hq'
  · intro x y hx hy hx' hy'
    rw [foldedValue_of_le b Q hx', foldedValue_of_le b Q hy']
    exact abs_normalizedValue_sub_le hq hb hV₀ hV
      (mem_stripBox_of_le hx hx') (mem_stripBox_of_le hy hy')
  · intro x y hx hy hx' hy'
    rw [foldedValue_of_ge b Q hx', foldedValue_of_ge b Q hy', reflectedValue, reflectedValue,
      neg_sub_neg, abs_sub_comm, ← norm_reflectStrip_sub x y]
    exact abs_normalizedValue_sub_le hq hb hV₀ hV
      (reflectStrip_mem_stripBox hx hx') (reflectStrip_mem_stripBox hy hy')

theorem lipschitzOnWith_foldedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) :
    LipschitzOnWith (3 * B b).toNNReal (foldedValue b Q) (foldedBox b) := by
  have hB := B_pos b
  rw [lipschitzOnWith_iff_norm_sub_le, coe_toNNReal _ (by positivity)]
  intro x hx y hy
  rw [Real.norm_eq_abs]
  exact abs_foldedValue_sub_le hq hb hV₀ hV hx hy

def reflectData (D : RowData) : RowData := (-D.1, D.2.1, D.2.2.1, -D.2.2.2)

theorem contDiffAt_reflectedValue (hq : CoreValueSpec b V Q) (hp : reflectStrip p ∈ stripBox b) :
    ContDiffAt ℝ 2 (reflectedValue (normalizedValue b Q)) p := by
  have hr : ContDiff ℝ 2 reflectStrip := by unfold reflectStrip; fun_prop
  exact ((contDiffAt_normalizedValue hq hp).comp p hr.contDiffAt).neg

theorem valueSlopes_reflectedValue {P : StripPoint → ℝ}
    (hd : DifferentiableAt ℝ P (reflectStrip p)) :
    valueSlopes (reflectedValue P) p = reflectData (valueSlopes P (reflectStrip p)) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hr := (hi.fst.const_sub 2).prodMk (hi.snd.fst.neg.prodMk hi.snd.snd)
  change HasFDerivAt reflectStrip _ p at hr
  have hf := (hd.hasFDerivAt.comp p hr).neg
  change HasFDerivAt (reflectedValue P) _ p at hf
  have he (v : StripPoint) : fderiv ℝ (reflectedValue P) p v =
      fderiv ℝ P (reflectStrip p) (v.1, v.2.1, -v.2.2) := by
    rw [hf.fderiv]
    change -fderiv ℝ P (reflectStrip p) (-v.1, -v.2.1, v.2.2) = _
    rw [← map_neg]
    simp
  have hu : ((0, 0, -1) : StripPoint) = -((0, 0, 1) : StripPoint) := by ext <;> simp
  simp only [valueSlopes, he, neg_zero, hu, map_neg, reflectData, reflectedValue]

theorem norm_reflectData (D : RowData) : ‖reflectData D‖ = ‖D‖ := by
  simp only [reflectData, Prod.norm_def, norm_neg]

theorem rowV_reflectData (k r : ℝ) (D : RowData) :
    rowV k r (reflectData D) = -rowV (-k) r D := by
  simp only [rowV, reflectData]
  ring

theorem rowG_reflectData (τ r : ℝ) (D : RowData) :
    rowG τ r (reflectData D) = rowG τ r D := rfl

theorem rowC_reflectData (τ w c k r : ℝ) (D : RowData) :
    rowC τ w (-c) k r (reflectData D) = rowC τ w c (-k) r D := by
  rw [rowC, rowC, rowG_reflectData, rowV_reflectData]
  simp only [reflectData]
  ring

structure StripRowBounds (b : ℕ) (V w c k r : ℝ) (D : RowData) : Prop where
  value_le : |D.1| ≤ (V + 1) / (1 + |r|)
  value_le_three : |D.1| ≤ 3
  norm_le : ‖D‖ ≤ 20 / s b ^ 2
  wk_le : |D.2.1| ≤ 12 / s b ∧ |D.2.2.1| ≤ 10 / s b ^ 2
  u_le : |D.2.2.2| ≤ 9
  w_nonpos : D.2.1 ≤ 0
  abs_rowV_le : |rowV k r D| ≤ V
  rowG_nonneg : ∀ {τ : ℝ}, |τ| = 1 → 0 ≤ rowG τ r D
  excess_le : ∀ {τ : ℝ}, |τ| = 1 →
    max (𝒩 (stripX w * rowV k r D) (rowC τ w c k r D) - stripX w * V) 0 ≤ ε b ^ 9

variable {c r : ℝ} {D : RowData}

theorem StripRowBounds.norm_lt_B (h : StripRowBounds b V w c k r D) (hb : 32 ≤ b) :
    ‖D‖ < B b := h.norm_le.trans_lt (twenty_div_s_sq_lt_B hb)

theorem StripRowBounds.reflect (h : StripRowBounds b V w c (-k) r D) :
    StripRowBounds b V w (-c) k r (reflectData D) where
  value_le := by simpa only [reflectData, abs_neg] using h.value_le
  value_le_three := by simpa only [reflectData, abs_neg] using h.value_le_three
  norm_le := (norm_reflectData D).trans_le h.norm_le
  wk_le := h.wk_le
  u_le := by simpa only [reflectData, abs_neg] using h.u_le
  w_nonpos := h.w_nonpos
  abs_rowV_le := by rw [rowV_reflectData, abs_neg]; exact h.abs_rowV_le
  rowG_nonneg hτ := h.rowG_nonneg hτ
  excess_le hτ := by
    rw [rowV_reflectData, mul_neg, 𝒩_neg_left, rowC_reflectData]
    exact h.excess_le hτ

theorem stripRowBounds_normalizedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    StripRowBounds b V p.1 (stripC p.1) p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) where
  value_le := abs_normalizedValue_le hq hb hV₀ hp
  value_le_three := abs_normalizedValue_le_three hq hb hV₀ hV hp
  norm_le := norm_valueSlopes_normalizedValue_le hq hb hV₀ hV hp
  wk_le := abs_fderiv_normalizedValue_wk_le hq hb hV₀ hV hp
  u_le := abs_fderiv_normalizedValue_u_le hq hb hV₀ hV hp
  w_nonpos := fderiv_normalizedValue_w_nonpos hq hb hp
  abs_rowV_le := abs_rowV_normalizedValue_le hq hb hV₀ hp
  rowG_nonneg hτ := rowG_normalizedValue_nonneg hq hb hp hτ
  excess_le hτ := normalizedExcess_le hq hb hV₀ hV hp hτ

def IncidentData (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) (D : RowData) : Prop :=
  (p.1 ≤ 1 ∧ D = valueSlopes (normalizedValue b Q) p) ∨
    (1 ≤ p.1 ∧ D = valueSlopes (reflectedValue (normalizedValue b Q)) p)

theorem IncidentData.value_eq (hi : IncidentData b Q p D) : D.1 = foldedValue b Q p := by
  rcases hi with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · exact (foldedValue_of_le b Q hw).symm
  · exact (foldedValue_of_ge b Q hw).symm

theorem IncidentData.bounds (hi : IncidentData b Q p D) (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b) :
    StripRowBounds b V (β₀ p.1) (foldedC p.1) p.2.1 (tanh p.2.2) D := by
  rcases hi with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · rw [β₀_of_le hw, foldedC_of_le hw]
    exact stripRowBounds_normalizedValue hq hb hV₀ hV (mem_stripBox_of_le hp hw)
  · have hr := reflectStrip_mem_stripBox hp hw
    have hd := (contDiffAt_normalizedValue hq hr).differentiableAt (by norm_num)
    rw [β₀_of_ge hw, foldedC_of_ge hw, valueSlopes_reflectedValue hd]
    apply StripRowBounds.reflect
    exact stripRowBounds_normalizedValue hq hb hV₀ hV hr

def foldedData (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) : RowData :=
  if p.1 ≤ 1 then valueSlopes (normalizedValue b Q) p
  else valueSlopes (reflectedValue (normalizedValue b Q)) p

theorem foldedData_incident (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) :
    IncidentData b Q p (foldedData b Q p) := by
  unfold foldedData
  split <;> rename_i hw
  · exact Or.inl ⟨hw, rfl⟩
  · exact Or.inr ⟨le_of_not_ge hw, rfl⟩

theorem foldedData_bounds (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b) :
    StripRowBounds b V (β₀ p.1) (foldedC p.1) p.2.1 (tanh p.2.2) (foldedData b Q p) :=
  (foldedData_incident b Q p).bounds hq hb hV₀ hV hp

theorem abs_foldedValue_le_three (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b) : |foldedValue b Q p| ≤ 3 := by
  rw [← (foldedData_incident b Q p).value_eq]
  exact (foldedData_bounds hq hb hV₀ hV hp).value_le_three

open scoped Topology in
theorem foldedValue_off_trace (hq : CoreValueSpec b V Q) (hp : p ∈ foldedBox b) (hw : p.1 ≠ 1) :
    ContDiffAt ℝ 2 (foldedValue b Q) p ∧ valueSlopes (foldedValue b Q) p = foldedData b Q p := by
  have hc : ContinuousAt Prod.fst p := continuous_fst.continuousAt
  rcases hw.lt_or_gt with hl | hr
  · have he : foldedValue b Q =ᶠ[𝓝 p] normalizedValue b Q :=
      (hc.tendsto.eventually_lt_const hl).mono fun _ hx => foldedValue_of_le b Q hx.le
    refine ⟨(contDiffAt_normalizedValue hq (mem_stripBox_of_le hp hl.le)).congr_of_eventuallyEq he, ?_⟩
    rw [foldedData, ite_eq_left hl.le, valueSlopes, valueSlopes, he.eq_of_nhds, he.fderiv_eq]
  · have he : foldedValue b Q =ᶠ[𝓝 p] reflectedValue (normalizedValue b Q) :=
      (hc.tendsto.eventually_const_lt hr).mono fun _ hx => foldedValue_of_ge b Q hx.le
    have hd := contDiffAt_reflectedValue hq (reflectStrip_mem_stripBox hp hr.le)
    refine ⟨hd.congr_of_eventuallyEq he, ?_⟩
    rw [foldedData, ite_eq_right hr.not_ge, valueSlopes, valueSlopes, he.eq_of_nhds, he.fderiv_eq]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
