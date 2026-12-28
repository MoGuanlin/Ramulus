module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.NormalizationFolding

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

abbrev RowCoords := ℝ × ℝ × ℝ

def rowBox (b : ℕ) : Set RowCoords :=
  Icc (s b) (2 - s b) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

def trueRowCoords (p : StripPoint) : RowCoords := (p.1, p.2.1, tanh p.2.2)

def samplingRows (V τ l₁ l₂ : ℝ) (a : RowCoords) (D : RowData) : ℝ × ℝ :=
  (-rowG τ a.2.2 D,
    l₁ * (foldedX a.1 * rowV a.2.1 a.2.2 D) +
      l₂ * rowC τ (β₀ a.1) (foldedC a.1) a.2.1 a.2.2 D - foldedX a.1 * V)

variable {b : ℕ} {V τ l₁ l₂ δ δ' : ℝ} {a a' : RowCoords} {D D' : RowData}
  {p : StripPoint} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem trueRowCoords_mem_rowBox (hp : p ∈ foldedBox b) : trueRowCoords p ∈ rowBox b :=
  ⟨hp.1, hp.2.1, abs_le.mp (abs_tanh_lt_one _).le⟩

theorem samplingRows_of_le {w : ℝ} (hw : w ≤ 1) (k r : ℝ) (D : RowData) :
    samplingRows V τ l₁ l₂ (w, k, r) D =
      (-rowG τ r D, l₁ * stripX w * rowV k r D +
        l₂ * rowC τ w (stripC w) k r D - stripX w * V) := by
  simp only [samplingRows, foldedX, β₀_of_le hw, foldedC_of_le hw, mul_assoc]

theorem one_le_B (b : ℕ) : 1 ≤ B b := by
  rw [B, ε_eq_inv_pow, inv_inv]
  exact one_le_pow₀ (one_le_pow₀ one_le_two)

private structure Variation (x y A d : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  change : |x - y| ≤ d

namespace Variation

variable {x y u v A C d e : ℝ}

private theorem const (hx : |x| ≤ A) : Variation x x A 0 :=
  ⟨hx, hx, by simp⟩

private theorem mono (h : Variation x y A d) (hA : A ≤ C) (hd : d ≤ e) : Variation x y C e :=
  ⟨h.left.trans hA, h.right.trans hA, h.change.trans hd⟩

private theorem add (h : Variation x y A d) (k : Variation u v C e) :
    Variation (x + u) (y + v) (A + C) (d + e) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left k.left),
    (abs_add_le _ _).trans (add_le_add h.right k.right), ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h.change k.change)

private theorem sub (h : Variation x y A d) (k : Variation u v C e) :
    Variation (x - u) (y - v) (A + C) (d + e) := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.left k.left),
    (abs_sub _ _).trans (add_le_add h.right k.right), ?_⟩
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h.change k.change)

private theorem mul (h : Variation x y A d) (k : Variation u v C e) :
    Variation (x * u) (y * v) (A * C) (A * e + d * C) := by
  refine ⟨abs_mul_bound h.left k.left, abs_mul_bound h.right k.right, ?_⟩
  refine (abs_sub_le _ (x * v) _).trans ?_
  rw [← mul_sub, ← sub_mul]
  exact add_le_add (abs_mul_bound h.left k.change) (abs_mul_bound h.change k.right)

end Variation

private theorem coefficient_variation (ha : a ∈ rowBox b) (ha' : a' ∈ rowBox b)
    (hd : ‖a - a'‖ ≤ δ) :
    Variation (β₀ a.1) (β₀ a'.1) 1 δ ∧
    Variation (foldedX a.1) (foldedX a'.1) 1 (2 * δ) ∧
    Variation (foldedC a.1) (foldedC a'.1) 1 (2 * δ) ∧
    Variation a.2.1 a'.2.1 1 δ ∧ Variation a.2.2 a'.2.2 1 δ := by
  simp only [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hd
  have hβ {w : ℝ} (hw : w ∈ Icc (s b) (2 - s b)) : |β₀ w| ≤ 1 := by
    have h := β₀_mem_Icc hw
    exact (abs_of_nonneg ((s_pos b).le.trans h.1)).trans_le h.2
  have hx {w : ℝ} (hw : w ∈ Icc (s b) (2 - s b)) : |foldedX w| ≤ 1 := by
    have h := foldedX_mem_Icc hw
    exact (abs_of_nonneg h.1).trans_le h.2
  have hw := mul_le_mul_of_nonneg_left hd.1 zero_le_two
  exact ⟨⟨hβ ha.1, hβ ha'.1, (abs_β₀_sub_le _ _).trans hd.1⟩,
    ⟨hx ha.1, hx ha'.1, (abs_foldedX_sub_le _ _).trans hw⟩,
    ⟨abs_foldedC_le_one ha.1, abs_foldedC_le_one ha'.1, (abs_foldedC_sub_le _ _).trans hw⟩,
    ⟨abs_le.mpr ha.2.1, abs_le.mpr ha'.2.1, hd.2.1⟩,
    ⟨abs_le.mpr ha.2.2, abs_le.mpr ha'.2.2, hd.2.2⟩⟩

private theorem data_variation {A : ℝ} (hD : ‖D‖ ≤ A) (hD' : ‖D'‖ ≤ A)
    (hd : ‖D - D'‖ ≤ δ') :
    Variation D.1 D'.1 A δ' ∧ Variation D.2.1 D'.2.1 A δ' ∧
    Variation D.2.2.1 D'.2.2.1 A δ' ∧ Variation D.2.2.2 D'.2.2.2 A δ' := by
  simp only [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hD hD' hd
  exact ⟨⟨hD.1, hD'.1, hd.1⟩, ⟨hD.2.1, hD'.2.1, hd.2.1⟩,
    ⟨hD.2.2.1, hD'.2.2.1, hd.2.2.1⟩, ⟨hD.2.2.2, hD'.2.2.2, hd.2.2.2⟩⟩

private theorem norm_samplingRows_sub_aux {A : ℝ} (hA : 1 ≤ A)
    (ha : a ∈ rowBox b) (ha' : a' ∈ rowBox b) (hD : ‖D‖ ≤ A) (hD' : ‖D'‖ ≤ A)
    (hd : ‖a - a'‖ ≤ δ) (hd' : ‖D - D'‖ ≤ δ') (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) :
    ‖samplingRows V τ l₁ l₂ a D - samplingRows V τ l₁ l₂ a' D'‖ ≤
      38 * A * δ + 14 * δ' + 2 * δ * |V| := by
  have hδ := (norm_nonneg _).trans hd
  have hδ' := (norm_nonneg _).trans hd'
  have hAδ := mul_le_mul_of_nonneg_right hA hδ
  obtain ⟨hβ, hx, hc, hk, hr⟩ := coefficient_variation ha ha' hd
  obtain ⟨hP, hW, hK, hU⟩ := data_variation hD hD' hd'
  have ht := Variation.const hτ.le
  have h₁ := Variation.const (abs_one (α := ℝ)).le
  have h₂ := Variation.const (abs_two (α := ℝ)).le
  have hf : Variation (1 + τ * a.2.2) (1 + τ * a'.2.2) 2 δ := by
    simpa only [one_mul, zero_mul, add_zero, zero_add, one_add_one_eq_two] using h₁.add (ht.mul hr)
  have hv : Variation (rowV a.2.1 a.2.2 D) (rowV a'.2.1 a'.2.2 D')
      (4 * A) (3 * A * δ + 3 * δ') := by
    exact ((hk.sub ((h₂.mul hr).mul hP)).add hU).mono
      (by linarith only [hA]) (by linarith only [hAδ])
  have hG : Variation (rowG τ a.2.2 D) (rowG τ a'.2.2 D') (3 * A) (A * δ + 2 * δ') := by
    exact (h₁.sub ((ht.mul hf).mul hK)).mono (by linarith only [hA]) (le_of_eq (by ring))
  have hm : Variation
      (foldedC a.1 * (D.1 - a.2.1 * D.2.2.1) + β₀ a.1 * D.2.1)
      (foldedC a'.1 * (D'.1 - a'.2.1 * D'.2.2.1) + β₀ a'.1 * D'.2.1)
      (3 * A) (6 * A * δ + 3 * δ') := by
    refine ((hc.mul (hP.sub (hk.mul hK))).add (hβ.mul hW)).mono ?_ ?_ <;> exact le_of_eq (by ring)
  have hC : Variation
      (rowC τ (β₀ a.1) (foldedC a.1) a.2.1 a.2.2 D)
      (rowC τ (β₀ a'.1) (foldedC a'.1) a'.2.1 a'.2.2 D')
      (13 * A) (27 * A * δ + 11 * δ') := by
    refine ((hG.sub (hf.mul hm)).sub ((ht.mul hc).mul hv)).mono ?_ ?_ <;> exact le_of_eq (by ring)
  have hxv : Variation
      (foldedX a.1 * rowV a.2.1 a.2.2 D) (foldedX a'.1 * rowV a'.2.1 a'.2.2 D')
      (4 * A) (11 * A * δ + 3 * δ') := by
    refine (hx.mul hv).mono ?_ ?_ <;> exact le_of_eq (by ring)
  have hl₁ := Variation.const ((sq_le_one_iff_abs_le_one l₁).mp (by linarith only [hl, sq_nonneg l₂]))
  have hl₂ := Variation.const ((sq_le_one_iff_abs_le_one l₂).mp (by linarith only [hl, sq_nonneg l₁]))
  have hcost := ((hl₁.mul hxv).add (hl₂.mul hC)).sub (hx.mul (Variation.const (le_refl |V|)))
  simp only [samplingRows, norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  constructor
  · rw [neg_sub_neg, abs_sub_comm]
    exact hG.change.trans (by linarith only [hδ, hδ', hAδ, mul_nonneg hδ (abs_nonneg V)])
  · exact hcost.change.trans_eq (by ring)

theorem norm_samplingRows_sub_coords_le (ha : a ∈ rowBox b) (ha' : a' ∈ rowBox b)
    (hD : ‖D‖ ≤ B b) (hd : ‖a - a'‖ ≤ δ) (hV : |V| ≤ 2)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) :
    ‖samplingRows V τ l₁ l₂ a D - samplingRows V τ l₁ l₂ a' D‖ ≤ 50 * B b * δ := by
  have hδ := (norm_nonneg _).trans hd
  refine (norm_samplingRows_sub_aux (V := V) (one_le_B b) ha ha' hD hD hd
    (show ‖D - D‖ ≤ 0 by simp) hτ hl).trans ?_
  linarith only [hδ, mul_le_mul_of_nonneg_right (one_le_B b) hδ, mul_le_mul_of_nonneg_left hV hδ]

theorem norm_samplingRows_sub_data_le (V : ℝ) (ha : a ∈ rowBox b) (hd' : ‖D - D'‖ ≤ δ')
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) :
    ‖samplingRows V τ l₁ l₂ a D - samplingRows V τ l₁ l₂ a D'‖ ≤ 20 * δ' := by
  have hA := le_max_left (1 : ℝ) (max ‖D‖ ‖D'‖)
  have hD := le_max_right (1 : ℝ) (max ‖D‖ ‖D'‖)
  refine (norm_samplingRows_sub_aux (V := V) hA ha ha ((le_max_left _ _).trans hD)
    ((le_max_right _ _).trans hD) (show ‖a - a‖ ≤ 0 by simp) hd' hτ hl).trans ?_
  linarith only [(norm_nonneg _).trans hd']

theorem samplingRows_le_of_near {L : ℝ} (ha : a ∈ rowBox b) (ha' : a' ∈ rowBox b)
    (hD : ‖D‖ ≤ B b) (hd : ‖a' - a‖ ≤ δ) (hd' : ‖D' - D‖ ≤ δ') (hV : |V| ≤ 2)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (h : samplingRows V τ l₁ l₂ a D ≤ (L, L)) :
    let L' := L + 50 * B b * δ + 20 * δ'
    samplingRows V τ l₁ l₂ a' D' ≤ (L', L') := by
  have hc := norm_prod_le_iff.mp (norm_samplingRows_sub_coords_le ha' ha hD hd hV hτ hl)
  have ht := norm_prod_le_iff.mp (norm_samplingRows_sub_data_le V ha' hd' hτ hl)
  have step {x y z : ℝ} (hx : x ≤ L) (hy : ‖y - x‖ ≤ 50 * B b * δ) (hz : ‖z - y‖ ≤ 20 * δ') :
      z ≤ L + 50 * B b * δ + 20 * δ' := by
    rw [Real.norm_eq_abs] at hy hz
    linarith only [hx, (abs_le.mp hy).2, (abs_le.mp hz).2]
  exact ⟨step h.1 hc.1 ht.1, step h.2 hc.2 ht.2⟩

theorem StripRowBounds.samplingRows_le
    (h : StripRowBounds b V (β₀ a.1) (foldedC a.1) a.2.1 a.2.2 D)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    samplingRows V τ l₁ l₂ a D ≤ (0, ε b ^ 9) := by
  refine ⟨neg_nonpos.mpr (h.rowG_nonneg hτ), ?_⟩
  have hex := (le_max_left _ _).trans (h.excess_le hτ)
  exact sub_le_iff_le_add'.mpr (𝒩_le_iff.mp (sub_le_iff_le_add'.mp hex) l₁ l₂ hl hl₂)

theorem samplingRows_foldedData_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    samplingRows V τ l₁ l₂ (trueRowCoords p) (foldedData b Q p) ≤ (ε b ^ 9, ε b ^ 9) := by
  have h := (foldedData_bounds hq hb hV₀ hV hp).samplingRows_le (a := trueRowCoords p) hτ hl hl₂
  exact ⟨h.1.trans (pow_nonneg (ε_pos b).le _), h.2⟩

theorem samplingRows_foldedData_le_of_near (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ foldedBox b)
    (ha : a ∈ rowBox b) (hd : ‖a - trueRowCoords p‖ ≤ δ)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    let L := ε b ^ 9 + 50 * B b * δ
    samplingRows V τ l₁ l₂ a (foldedData b Q p) ≤ (L, L) := by
  have hD := ((foldedData_bounds hq hb hV₀ hV hp).norm_lt_B hb).le
  have hV' : |V| ≤ 2 := abs_le.mpr ⟨by linarith only [hV₀], hV⟩
  simpa only [mul_zero, add_zero] using samplingRows_le_of_near (trueRowCoords_mem_rowBox hp) ha hD
    hd (show ‖foldedData b Q p - foldedData b Q p‖ ≤ 0 by simp) hV' hτ hl
    (samplingRows_foldedData_le hq hb hV₀ hV hp hτ hl hl₂)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
