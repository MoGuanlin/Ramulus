module

public import DelaunayDirect.WeakPrice.Repair.NormalizedTransport

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory

variable {f : Reading} {p W k R τ δ : ℝ} {Y : Jet}

theorem d₁_le_D (f : Reading) (p : ℝ) (y : Triple) :
    (jetAt (P f) y).d₁ ≤ D f p y :=
  (le_max_left _ _).trans
    (le_add_of_nonneg_right (add_nonneg (le_max_right _ _) (le_max_right _ _)))

theorem cone_le_add_D (f : Reading) (p : ℝ) (y : Triple) (hτ : IsSign τ) :
    let Y := jetAt (P f) y
    let R := tanh y.2.2
    cone (x y.1 * v y.2.1 R Y) (C τ y.1 y.2.1 R Y) ≤ x y.1 * p + D f p y := by
  dsimp only
  apply sub_le_iff_le_add'.mp
  refine (le_max_left _ 0).trans (le_trans ?_ (le_add_of_nonneg_left (le_max_right _ _)))
  rcases hτ with rfl | rfl
  · exact le_add_of_nonneg_right (le_max_right _ _)
  · exact le_add_of_nonneg_left (le_max_right _ _)

theorem C_le_add_D (f : Reading) (p : ℝ) (y : Triple) (hτ : IsSign τ) :
    C τ y.1 y.2.1 (tanh y.2.2) (jetAt (P f) y) ≤ x y.1 * p + D f p y := by
  have h : UpperUnit 0 1 := by norm_num [UpperUnit]
  simpa only [zero_mul, one_mul, zero_add] using
    (cone_le_iff_forall.mp (cone_le_add_D f p y hτ) 0 1 h)

theorem x_le_one (W : ℝ) : x W ≤ 1 := by
  rw [x, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (W - 1)]

theorem c_mem_Icc (hW : W ∈ Icc (0 : ℝ) 1) : c W ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_one₀ hW.1 hW.2)) (by positivity), ?_⟩
  rw [c, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg W]

theorem sq_le_one_sub_c (hW : W ∈ Icc (0 : ℝ) 1) : W ^ 2 ≤ 1 - c W := by
  rw [le_sub_comm, c, div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right (sub_nonneg.mpr (pow_le_one₀ hW.1 hW.2))
    (le_add_of_nonneg_right (sq_nonneg W))

theorem IsSign.abs_eq_one (hτ : IsSign τ) : |τ| = 1 := by
  rcases hτ with rfl | rfl <;> simp

theorem exists_sign_mul_nonneg (R : ℝ) : ∃ τ, IsSign τ ∧ 0 ≤ τ * R := by
  rcases le_total 0 R with hr | hr
  · exact ⟨1, isSign_one, by simpa⟩
  · exact ⟨-1, isSign_neg_one, by simpa⟩

theorem abs_d₃_le_nine (hk : |k| ≤ 1) (hR : |R| ≤ 1) (hP : |Y.val| ≤ 3)
    (hv : |v k R Y| ≤ 2) : |Y.d₃| ≤ 9 := by
  have h : |R * Y.val| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hR).trans hP
  unfold v at hv
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp h
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem coupled_derivatives_le (hp : p ∈ Icc 1 2) (hc : c W ∈ Icc (0 : ℝ) 1)
    (hτ : IsSign τ) (hq : 1 + τ * R ∈ Icc (1 : ℝ) 2) (hP : |Y.val| ≤ 3)
    (hv : |v k R Y| ≤ 2) (hδ : 0 ≤ δ) (hC : C τ W k R Y ≤ x W * p + δ) :
    (k * c W - τ) * Y.d₂ - W * Y.d₁ ≤ 10 + δ := by
  have hq₀ := zero_lt_one.trans_le hq.1
  have hx : x W * p ≤ 2 :=
    (mul_le_of_le_one_left (zero_le_one.trans hp.1) (x_le_one W)).trans hp.2
  have hval : (1 + τ * R) * c W * Y.val ≤ 6 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hq₀.le hc.1)]
    exact (mul_le_mul ((mul_le_of_le_one_right hq₀.le hc.2).trans hq.2)
      hP (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  have hvel : τ * c W * v k R Y ≤ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, hτ.abs_eq_one, one_mul, abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hv
  apply le_of_mul_le_mul_left _ hq₀
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq.1)
  unfold C G at hC
  linarith only [hC, hx, hval, hvel]

private theorem label_term_bounds (hW : W ∈ Icc (0 : ℝ) 1) (hk : |k| ≤ 1)
    (hτ : IsSign τ) (hq : 1 ≤ 1 + τ * R) (hG : 0 ≤ G τ R Y) :
    let L := (k * c W - τ) * Y.d₂
    (-2 : ℝ) ≤ L ∧ W ^ 2 * |Y.d₂| ≤ max 1 L := by
  have hc := c_mem_Icc hW
  have hkc : -(c W * |Y.d₂|) ≤ k * c W * Y.d₂ := by
    apply neg_le_of_abs_le
    rw [abs_mul, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc.1 hk) (abs_nonneg _)
  have ha : |τ * Y.d₂| = |Y.d₂| := by rw [abs_mul, hτ.abs_eq_one, one_mul]
  dsimp only
  rcases le_total 0 (τ * Y.d₂) with h | h
  · rw [abs_of_nonneg h] at ha
    have hy : |Y.d₂| ≤ 1 := by
      rw [← ha]
      refine (le_mul_of_one_le_left h hq).trans ?_
      unfold G at hG
      linarith only [hG]
    have hcy := (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hy
    refine ⟨by linarith only [hkc, hcy, ha, hy], le_max_of_le_left ?_⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hW.1 hW.2)).trans hy
  · rw [abs_of_nonpos h] at ha
    have hl : W ^ 2 * |Y.d₂| ≤ (k * c W - τ) * Y.d₂ := by
      refine (mul_le_mul_of_nonneg_right (sq_le_one_sub_c hW) (abs_nonneg _)).trans ?_
      linarith only [hkc, ha]
    exact ⟨le_trans (by norm_num : (-2 : ℝ) ≤ 0) (le_trans (by positivity) hl),
      le_max_of_le_right hl⟩

theorem gradient_bound {s : ℝ} (hs : 0 < s) (hW : W ∈ Icc s 1) (hk : |k| ≤ 1)
    (hR : |R| ≤ 1) (hp : p ∈ Icc 1 2) (hP : |Y.val| ≤ 3) (hv : |v k R Y| ≤ p)
    (hδ : 0 ≤ δ) (hd₁ : Y.d₁ ≤ δ)
    (hrows : ∀ τ, IsSign τ → 0 ≤ G τ R Y ∧ C τ W k R Y ≤ x W * p + δ) :
    max |Y.d₁| (max |Y.d₂| |Y.d₃|) ≤ (20 / s ^ 2) * (1 + δ) := by
  have hw : W ∈ Icc (0 : ℝ) 1 := ⟨hs.le.trans hW.1, hW.2⟩
  have hv₂ := hv.trans hp.2
  have h₃ := abs_d₃_le_nine hk hR hP hv₂
  obtain ⟨τ, hτ, hr⟩ := exists_sign_mul_nonneg R
  have hq : 1 + τ * R ∈ Icc (1 : ℝ) 2 := by
    have ht : τ * R ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, hτ.abs_eq_one, one_mul]
    exact ⟨le_add_of_nonneg_right hr, by linarith only [ht]⟩
  obtain ⟨hG, hC⟩ := hrows τ hτ
  have hrow := coupled_derivatives_le hp (c_mem_Icc hw) hτ hq hP hv₂ hδ hC
  obtain ⟨hlo, hhi⟩ := label_term_bounds hw hk hτ hq.1 hG
  have hd : W * Y.d₁ ≤ δ :=
    (mul_le_mul_of_nonneg_left hd₁ hw.1).trans (mul_le_of_le_one_left hδ hw.2)
  have h₁ : W * |Y.d₁| ≤ 12 + δ := by
    rw [← abs_of_nonneg hw.1, ← abs_mul]
    exact abs_le.mpr ⟨by linarith only [hlo, hrow], by linarith only [hd]⟩
  have h₂ : W ^ 2 * |Y.d₂| ≤ 10 + 2 * δ :=
    hhi.trans (max_le (by linarith only [hδ]) (by linarith only [hrow, hd]))
  have hsq : s ^ 2 ≤ W ^ 2 := (sq_le_sq₀ hs.le hw.1).mpr hW.1
  have hsW : s ^ 2 ≤ W := hsq.trans (by rw [sq]; exact mul_le_of_le_one_right hw.1 hw.2)
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hs),
    mul_max_of_nonneg _ _ (sq_nonneg s), mul_max_of_nonneg _ _ (sq_nonneg s)]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right hsW (abs_nonneg _)).trans (h₁.trans (by linarith only [hδ]))
  · exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans (h₂.trans (by linarith only [hδ]))
  · exact (mul_le_of_le_one_left (abs_nonneg _) (hsW.trans hw.2)).trans
      (h₃.trans (by linarith only [hδ]))

theorem Input.ae_gradient_bound (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.box,
      let Y := jetAt (P f) y
      max |Y.d₁| (max |Y.d₂| |Y.d₃|) ≤ (20 / l.s ^ 2) * (1 + D f p y) := by
  filter_upwards [ae_restrict_mem l.measurableSet_box, hf.ae_normalized_residuals l] with y hy h
  obtain ⟨_, hv, _, hsign⟩ := h
  have hk := abs_le.mpr hy.2.1
  exact gradient_bound l.s_pos hy.1 hk (abs_tanh_lt_one y.2.2).le hf.price
    (hf.abs_P_le_three (l.w_pos_of_mem_box hy) hk y.2.2) hv (D_nonneg f p y) (d₁_le_D f p y)
    (fun τ hτ => ⟨(hsign τ hτ).1, C_le_add_D f p y hτ⟩)

end DelaunayDirect.WeakPrice.Repair
