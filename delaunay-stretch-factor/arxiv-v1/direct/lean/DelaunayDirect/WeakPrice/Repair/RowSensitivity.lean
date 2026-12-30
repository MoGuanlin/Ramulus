module

public import DelaunayDirect.WeakPrice.Repair.ExtendedCoefficients
public import DelaunayDirect.WeakPrice.Repair.GradientBound

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set

variable {W k R W' k' R' τ p l m Δ δ : ℝ} {Y Z : Jet}

structure RowDomain (W k R : ℝ) : Prop where
  angle : W ∈ Icc (0 : ℝ) 2
  label : |k| ≤ 1
  position : |R| ≤ 1

def Jet.entries (Y : Jet) : ℝ × Triple := (Y.val, Y.d₁, Y.d₂, Y.d₃)

def Jet.size (Y : Jet) : ℝ := max 1 ‖Y.entries‖

theorem Jet.size_le_iff {b : ℝ} :
    Y.size ≤ b ↔ 1 ≤ b ∧ |Y.val| ≤ b ∧ |Y.d₁| ≤ b ∧ |Y.d₂| ≤ b ∧ |Y.d₃| ≤ b := by
  simp only [size, entries, Prod.norm_def, Real.norm_eq_abs, max_le_iff]

theorem Jet.one_le_size (Y : Jet) : 1 ≤ Y.size := le_max_left _ _

theorem Jet.dist_entries_le_iff :
    dist Y.entries Z.entries ≤ δ ↔ |Y.val - Z.val| ≤ δ ∧ |Y.d₁ - Z.d₁| ≤ δ ∧
      |Y.d₂ - Z.d₂| ≤ δ ∧ |Y.d₃ - Z.d₃| ≤ δ := by
  simp only [entries, Prod.dist_eq, Real.dist_eq, max_le_iff]

section

variable {a a' b b' A B s t : ℝ}

private theorem abs_product_le (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem dist_const_mul_le (ha : |a| ≤ A) (hb : dist b b' ≤ t) :
    dist (a * b) (a * b') ≤ A * t := by
  rw [Real.dist_eq, ← mul_sub]
  exact abs_product_le ha (Real.dist_eq b b' ▸ hb)

private theorem dist_mul_const_le (ha : dist a a' ≤ s) (hb : |b| ≤ B) :
    dist (a * b) (a' * b) ≤ s * B := by
  rw [Real.dist_eq, ← sub_mul]
  exact abs_product_le (Real.dist_eq a a' ▸ ha) hb

private theorem dist_product_le (ha : dist a a' ≤ s) (hb : |b| ≤ B)
    (ha' : |a'| ≤ A) (hb' : dist b b' ≤ t) :
    dist (a * b) (a' * b') ≤ s * B + A * t :=
  (dist_triangle _ (a' * b) _).trans
    (add_le_add (dist_mul_const_le ha hb) (dist_const_mul_le ha' hb'))

end

private theorem abs_sign_factor (hτ : IsSign τ) (hR : |R| ≤ 1) : |1 + τ * R| ≤ 2 := by
  refine (abs_add_le ..).trans ?_
  rw [abs_one, abs_mul, hτ.abs_eq_one, one_mul]
  linarith only [hR]

private theorem abs_label_term (hk : |k| ≤ 1) (Y : Jet) :
    |Y.val - k * Y.d₂| ≤ 2 * Y.size := by
  obtain ⟨_, h₀, _, h₂, _⟩ := Jet.size_le_iff.mp (le_refl Y.size)
  exact (abs_sub ..).trans ((add_le_add h₀ (abs_product_le hk h₂)).trans_eq (by ring))

theorem RowDomain.term_bounds (h : RowDomain W k R) (hτ : IsSign τ) (Y : Jet) :
    |v k R Y| ≤ 4 * Y.size ∧ |G τ R Y| ≤ 3 * Y.size ∧
    |extendedR W k Y| ≤ 3 * Y.size ∧ |extendedC τ W k R Y| ≤ 13 * Y.size ∧
    |extendedX W * v k R Y| ≤ 4 * Y.size := by
  obtain ⟨hM, h₀, h₁, h₂, h₃⟩ := Jet.size_le_iff.mp (le_refl Y.size)
  have ht := hτ.abs_eq_one.le
  have hq := abs_sign_factor hτ h.position
  have hc := abs_extendedCos_le_one W
  have hv : |v k R Y| ≤ 4 * Y.size := by
    have hr := abs_product_le (abs_product_le (abs_of_nonneg zero_le_two).le h.position) h₀
    refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
      (add_le_add (h.label.trans hM) hr)) h₃).trans_eq ?_)
    ring
  have hG : |G τ R Y| ≤ 3 * Y.size := by
    refine (abs_sub ..).trans ((add_le_add (abs_one.le.trans hM)
      (abs_product_le (abs_product_le ht hq) h₂)).trans_eq ?_)
    ring
  have hR : |extendedR W k Y| ≤ 3 * Y.size := by
    refine (abs_add_le ..).trans ((add_le_add (abs_product_le hc (abs_label_term h.label Y))
      (abs_product_le (abs_β_le_one h.angle) h₁)).trans_eq ?_)
    ring
  have hC : |extendedC τ W k R Y| ≤ 13 * Y.size := by
    have hmid := (abs_sub ..).trans (add_le_add hG (abs_product_le hq hR))
    have hend := abs_product_le (abs_product_le ht hc) hv
    exact (abs_sub ..).trans ((add_le_add hmid hend).trans_eq (by ring))
  exact ⟨hv, hG, hR, hC, by simpa only [one_mul] using abs_product_le (abs_extendedX_le_one W) hv⟩

private theorem dist_angular_le {g : ℝ → ℝ} (hg : LipschitzWith 2 g) (hW : dist W W' ≤ Δ) :
    dist (g W) (g W') ≤ 2 * Δ := by
  have h := hg.dist_le_mul W W'
  rw [NNReal.coe_two] at h
  exact h.trans (mul_le_mul_of_nonneg_left hW zero_le_two)

theorem RowDomain.term_coeff_change (h : RowDomain W k R) (h' : RowDomain W' k' R')
    (hτ : IsSign τ) (Y : Jet) (hΔ : dist (W, k, R) (W', k', R') ≤ Δ) :
    dist (v k R Y) (v k' R' Y) ≤ 3 * Y.size * Δ ∧
    dist (G τ R Y) (G τ R' Y) ≤ Y.size * Δ ∧
    dist (extendedR W k Y) (extendedR W' k' Y) ≤ 6 * Y.size * Δ ∧
    dist (extendedC τ W k R Y) (extendedC τ W' k' R' Y) ≤ 27 * Y.size * Δ ∧
    dist (extendedX W * v k R Y) (extendedX W' * v k' R' Y) ≤ 11 * Y.size * Δ := by
  simp only [Prod.dist_eq, max_le_iff] at hΔ
  obtain ⟨hW, hk, hr⟩ := hΔ
  obtain ⟨hM, h₀, h₁, h₂, _⟩ := Jet.size_le_iff.mp (le_refl Y.size)
  obtain ⟨hv₀, _, hR₀, _, _⟩ := h.term_bounds hτ Y
  have ht := hτ.abs_eq_one.le
  have hc := dist_angular_le lipschitzWith_extendedCos hW
  have hc' := abs_extendedCos_le_one W'
  have hβ : dist (β W) (β W') ≤ Δ := by
    simpa only [NNReal.coe_one, one_mul] using
      (lipschitzWith_β.dist_le_mul W W').trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have hq : dist (1 + τ * R) (1 + τ * R') ≤ Δ := by
    rw [dist_add_left]
    simpa only [one_mul] using dist_const_mul_le ht hr
  have hv : dist (v k R Y) (v k' R' Y) ≤ 3 * Y.size * Δ := by
    rw [v, v, dist_add_right]
    have hprod := dist_mul_const_le (dist_const_mul_le (abs_of_nonneg zero_le_two).le hr) h₀
    refine (dist_sub_sub_le_of_le hk hprod).trans ?_
    linarith only [le_mul_of_one_le_left (dist_nonneg.trans hW) hM]
  have hG : dist (G τ R Y) (G τ R' Y) ≤ Y.size * Δ := by
    rw [G, G, dist_sub_left]
    exact (dist_mul_const_le (dist_const_mul_le ht hq) h₂).trans_eq (by ring)
  have hR : dist (extendedR W k Y) (extendedR W' k' Y) ≤ 6 * Y.size * Δ := by
    have hlabel : dist (Y.val - k * Y.d₂) (Y.val - k' * Y.d₂) ≤ Δ * Y.size := by
      rw [dist_sub_left]
      exact dist_mul_const_le hk h₂
    exact (dist_add_add_le_of_le (dist_product_le hc (abs_label_term h.label Y) hc' hlabel)
      (dist_mul_const_le hβ h₁)).trans_eq (by ring)
  have hC : dist (extendedC τ W k R Y) (extendedC τ W' k' R' Y) ≤ 27 * Y.size * Δ := by
    have hmid := dist_product_le hq hR₀ (abs_sign_factor hτ h'.position) hR
    have hend := dist_product_le (dist_const_mul_le ht hc) hv₀ (abs_product_le ht hc') hv
    exact (dist_sub_sub_le_of_le (dist_sub_sub_le_of_le hG hmid) hend).trans_eq (by ring)
  refine ⟨hv, hG, hR, hC, ?_⟩
  exact (dist_product_le (dist_angular_le lipschitzWith_extendedX hW) hv₀
    (abs_extendedX_le_one W') hv).trans_eq (by ring)

theorem RowDomain.term_data_change (h : RowDomain W k R) (hτ : IsSign τ)
    (hδ : dist Y.entries Z.entries ≤ δ) :
    dist (v k R Y) (v k R Z) ≤ 3 * δ ∧ dist (G τ R Y) (G τ R Z) ≤ 2 * δ ∧
    dist (extendedR W k Y) (extendedR W k Z) ≤ 3 * δ ∧
    dist (extendedC τ W k R Y) (extendedC τ W k R Z) ≤ 11 * δ ∧
    dist (extendedX W * v k R Y) (extendedX W * v k R Z) ≤ 3 * δ := by
  simp only [Jet.entries, Prod.dist_eq, max_le_iff] at hδ
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hδ
  have ht := hτ.abs_eq_one.le
  have hc := abs_extendedCos_le_one W
  have hq := abs_sign_factor hτ h.position
  have hv : dist (v k R Y) (v k R Z) ≤ 3 * δ := by
    have hr := abs_product_le (abs_of_nonneg zero_le_two).le h.position
    rw [v, v]
    refine (dist_add_add_le ..).trans ?_
    rw [dist_sub_left]
    exact (add_le_add (dist_const_mul_le hr h₀) h₃).trans_eq (by ring)
  have hG : dist (G τ R Y) (G τ R Z) ≤ 2 * δ := by
    rw [G, G, dist_sub_left]
    exact (dist_const_mul_le (abs_product_le ht hq) h₂).trans_eq (by ring)
  have hR : dist (extendedR W k Y) (extendedR W k Z) ≤ 3 * δ := by
    have hlabel := dist_sub_sub_le_of_le h₀ (dist_const_mul_le h.label h₂)
    exact (dist_add_add_le_of_le (dist_const_mul_le hc hlabel)
      (dist_const_mul_le (abs_β_le_one h.angle) h₁)).trans_eq (by ring)
  have hC : dist (extendedC τ W k R Y) (extendedC τ W k R Z) ≤ 11 * δ := by
    exact (dist_sub_sub_le_of_le (dist_sub_sub_le_of_le hG (dist_const_mul_le hq hR))
      (dist_const_mul_le (abs_product_le ht hc) hv)).trans_eq (by ring)
  refine ⟨hv, hG, hR, hC, ?_⟩
  simpa only [one_mul] using dist_const_mul_le (abs_extendedX_le_one W) hv

def extendedRows (τ p l m W k R : ℝ) (Y : Jet) : ℝ × ℝ :=
  (-G τ R Y, l * (extendedX W * v k R Y) + m * extendedC τ W k R Y - extendedX W * p)

theorem extendedRows_le_iff (hW : W ≤ 1) {e : ℝ} :
    extendedRows τ p l m W k R Y ≤ (e, e) ↔
      -e ≤ G τ R Y ∧ l * x W * v k R Y + m * C τ W k R Y ≤ x W * p + e := by
  rw [extendedRows, Prod.mk_le_mk, neg_le, extendedX_of_le hW, extendedC_of_le hW,
    ← mul_assoc, sub_le_iff_le_add']

theorem UpperUnit.abs_bounds (hl : UpperUnit l m) : |l| ≤ 1 ∧ |m| ≤ 1 :=
  ⟨abs_le_of_sq_le_sq (by linarith only [hl.2, sq_nonneg m]) zero_le_one,
    abs_le_of_sq_le_sq (by linarith only [hl.2, sq_nonneg l]) zero_le_one⟩

theorem RowDomain.rows_coeff_change (h : RowDomain W k R) (h' : RowDomain W' k' R')
    (hτ : IsSign τ) (hp : |p| ≤ 2) (hl : UpperUnit l m) (Y : Jet)
    (hΔ : dist (W, k, R) (W', k', R') ≤ Δ) :
    dist (extendedRows τ p l m W k R Y) (extendedRows τ p l m W' k' R' Y) ≤
      50 * Y.size * Δ := by
  obtain ⟨_, hG, _, hC, hxv⟩ := h.term_coeff_change h' hτ Y hΔ
  have hd := dist_nonneg.trans hΔ
  have hM := le_mul_of_one_le_left hd Y.one_le_size
  have hW : dist W W' ≤ Δ := (le_max_left _ _).trans hΔ
  have hprice := dist_mul_const_le (dist_angular_le lipschitzWith_extendedX hW) hp
  have hdot := dist_add_add_le_of_le (dist_const_mul_le hl.abs_bounds.1 hxv)
    (dist_const_mul_le hl.abs_bounds.2 hC)
  simp only [extendedRows, Prod.dist_eq, dist_neg_neg, max_le_iff]
  exact ⟨hG.trans (by linarith only [hd, hM]),
    (dist_sub_sub_le_of_le hdot hprice).trans (by linarith only [hd, hM])⟩

theorem RowDomain.rows_data_change (h : RowDomain W k R) (hτ : IsSign τ) (p : ℝ)
    (hl : UpperUnit l m) (hδ : dist Y.entries Z.entries ≤ δ) :
    dist (extendedRows τ p l m W k R Y) (extendedRows τ p l m W k R Z) ≤ 20 * δ := by
  obtain ⟨_, hG, _, hC, hxv⟩ := h.term_data_change hτ hδ
  have hd := dist_nonneg.trans hδ
  have hdot := dist_add_add_le_of_le (dist_const_mul_le hl.abs_bounds.1 hxv)
    (dist_const_mul_le hl.abs_bounds.2 hC)
  simp only [extendedRows, Prod.dist_eq, dist_neg_neg, max_le_iff, dist_sub_right]
  exact ⟨hG.trans (by linarith only [hd]), hdot.trans (by linarith only [hd])⟩

theorem RowDomain.rows_direction_change (h : RowDomain W k R) (hτ : IsSign τ)
    (p : ℝ) (Y : Jet) (l m l' m' : ℝ) :
    dist (extendedRows τ p l m W k R Y) (extendedRows τ p l' m' W k R Y) ≤
      17 * Y.size * dist (l, m) (l', m') := by
  obtain ⟨_, _, _, hC, hxv⟩ := h.term_bounds hτ Y
  have hl : dist l l' ≤ dist (l, m) (l', m') := le_max_left _ _
  have hm : dist m m' ≤ dist (l, m) (l', m') := le_max_right _ _
  rw [extendedRows, extendedRows, dist_prod_same_left, dist_sub_right]
  exact (dist_add_add_le_of_le (dist_mul_const_le hl hxv)
    (dist_mul_const_le hm hC)).trans_eq (by ring)

theorem RowDomain.rows_le_of_change (h : RowDomain W k R) (h' : RowDomain W' k' R')
    {l' m' b η e e' : ℝ} (hτ : IsSign τ) (hp : |p| ≤ 2) (hl' : UpperUnit l' m')
    (hb : Y.size ≤ b) (hΔ : dist (W, k, R) (W', k', R') ≤ Δ)
    (hδ : dist Y.entries Z.entries ≤ δ) (hη : dist (l, m) (l', m') ≤ η)
    (hrows : extendedRows τ p l m W k R Y ≤ (e, e))
    (he : e + 50 * b * Δ + 20 * δ + 17 * b * η ≤ e') :
    extendedRows τ p l' m' W' k' R' Z ≤ (e', e') := by
  have hb₀ := zero_le_one.trans (Y.one_le_size.trans hb)
  have hΔ₀ := dist_nonneg.trans hΔ
  have hdir := (h.rows_direction_change hτ p Y l m l' m').trans
    (show 17 * Y.size * dist (l, m) (l', m') ≤ 17 * b * η by gcongr)
  have hcoeff := (h.rows_coeff_change h' hτ hp hl' Y hΔ).trans
    (show 50 * Y.size * Δ ≤ 50 * b * Δ by gcongr)
  have hdata := h'.rows_data_change hτ p hl' hδ
  have hd := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add hdir hcoeff) hdata)
  rw [dist_comm, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
  have transfer {a a' : ℝ} (ha : a ≤ e) (hgap : |a' - a| ≤ 17 * b * η + 50 * b * Δ + 20 * δ) :
      a' ≤ e' := by linarith only [ha, le_of_abs_le hgap, he]
  exact ⟨transfer hrows.1 hd.1, transfer hrows.2 hd.2⟩

end DelaunayDirect.WeakPrice.Repair
