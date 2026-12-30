import DelaunayDirect.EndRegions.StripLevel

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Real Set

def stripCMinus : ℝ := 1.59349860184618 - 1 / 10 ^ 11
def stripCPlus : ℝ := 1.59349860184618 + 1 / 10 ^ 11

lemma stripCMinus_lt_stripCPlus : stripCMinus < stripCPlus := by
  norm_num [stripCMinus, stripCPlus]

lemma stripBracket_interior : Icc stripCMinus stripCPlus ⊆ interior boxI := by
  rw [boxI, interior_Icc]
  apply Icc_subset_Ioo <;> norm_num [stripCMinus, stripCPlus]

lemma stripBracket_subset : Icc stripCMinus stripCPlus ⊆ boxI :=
  stripBracket_interior.trans interior_subset

structure IsStripContact (a : ℝ) (V : ℝ → ℝ → ℝ) (c x s : ℝ) : Prop where
  level : c ∈ Ioo stripCMinus stripCPlus
  hx : |x - 1.28688870224| ≤ 1 / 10 ^ 6
  hs : |s - 0.71225316590| ≤ 1 / 10 ^ 6
  zero : IsStripZero a c x s (V c)
  unique_min : ∀ q, q ∈ stripBox ∧ IsMinOn (uncurry (stripGap a c (V c))) stripBox q ↔ q = (x, s)
  unique : ∀ d ∈ boxI, ∀ y t, (y, t) ∈ stripBox → IsStripZero a d y t (V d) →
    d = c ∧ y = x ∧ t = s
  lower : ∀ d ∈ boxI, c ≤ d → ∀ y t, (y, t) ∈ stripBox →
    0.001 / 2 * ((y - x) ^ 2 + (t - s) ^ 2) ≤ stripGap a d (V d) y t
  negative : ∀ d ∈ boxI, d < c → stripGap a d (V d) x s < 0

variable {a Bg c x s : ℝ} {V Z : ℝ → ℝ → ℝ}

section Crossing

variable (ha : IsCosineRoot a)
  (hV : ∀ c ∈ boxI, DifferentiableOn ℝ (V c) (Ioo (r0_of a) (135 / 100)))
  (hV' : ∀ c ∈ boxI, DifferentiableOn ℝ (deriv (V c)) (Ioo (r0_of a) (135 / 100)))
  (hZ : ∀ c ∈ boxI, ∀ r ∈ Ioo (r0_of a) (135 / 100),
    HasDerivWithinAt (fun b => V b r) (Z c r) boxI c)
  (hZb : ∀ c ∈ boxI, ∀ r ∈ Ioo (r0_of a) (135 / 100), |Z c r| < 40)
  (hj : ∀ c ∈ boxI, ∀ x s, (x, s) ∈ stripBox → 1 < stripJc (Z c) x s)
  (hm : ∀ c ∈ boxI, ∀ x s, (x, s) ∈ stripBox → stripMinorTest 0.001 c (V c) x s)
  (hg : ∀ c ∈ Icc stripCMinus stripCPlus, stripCenterGradSq c (V c) ≤ Bg)
  (hneg : stripGap a stripCMinus (V stripCMinus) stripCenter.1 stripCenter.2 < 0)
  (hpos : 0 < stripGap a stripCPlus (V stripCPlus) stripCenter.1 stripCenter.2 - Bg / (2 * 0.001))

include ha hV hV' hm hg hneg hpos

lemma stripMin_signs : stripMin a V stripCMinus < 0 ∧ 0 < stripMin a V stripCPlus := by
  have hl := left_mem_Icc.mpr stripCMinus_lt_stripCPlus.le
  have hr := right_mem_Icc.mpr stripCMinus_lt_stripCPlus.le
  have hc := stripBracket_subset hr
  refine ⟨(stripMin_le ha hV (stripBracket_subset hl) stripCenter_mem).trans_lt hneg, ?_⟩
  obtain ⟨p, hp, _, he⟩ := stripMin_attained ha hV hc
  exact (hpos.trans_le (stripGap_center_loss ha (hV _ hc) (hV' _ hc) (hm _ hc)
    (hg _ hr) (by norm_num) hp)).trans_eq he

include hZ hZb hj

theorem stripMin_unique_crossing :
    ∃ c ∈ Ioo stripCMinus stripCPlus, stripMin a V c = 0 ∧
      ∀ d ∈ boxI, stripMin a V d = 0 → d = c := by
  have hsign := stripMin_signs ha hV hV' hm hg hneg hpos
  have hcont := (stripMin_uniformContinuousOn ha hV hZ hZb).continuousOn
  obtain ⟨c, hc, hz⟩ := intermediate_value_Ioo stripCMinus_lt_stripCPlus.le
    (hcont.mono stripBracket_subset) (show 0 ∈ Ioo _ _ from hsign)
  have hi := stripBracket_subset (Ioo_subset_Icc_self hc)
  exact ⟨c, hc, hz, fun d hd he => (stripMin_strictMonoOn ha hV hZ hj).injOn hd hi
    (he.trans hz.symm)⟩

theorem stripGap_exists_contact (hsmall : Bg < (0.001 * (1 / 10 ^ 6) / 2) ^ 2) :
    ∃ c x s, IsStripContact a V c x s := by
  obtain ⟨c, hc, hz, hu⟩ := stripMin_unique_crossing ha hV hV' hZ hZb hj hm hg hneg hpos
  have hb := Ioo_subset_Icc_self hc
  have hi := stripBracket_subset hb
  obtain ⟨⟨x, s⟩, hp, hmin, he⟩ := stripMin_attained ha hV hi
  obtain ⟨hx, hs, hzero, hlower⟩ := stripGap_min_zero ha (hV _ hi) (hV' _ hi) (hm _ hi)
    (by norm_num) (hg _ hb) hsmall hp hmin (he.trans hz)
  refine ⟨c, x, s, hc, hx, hs, hzero, ?_, ?_, ?_, ?_⟩
  · have huniq := (stripGap_unique_min_of_stationary ha (hV _ hi) (hV' _ hi)
      (hm _ hi) (by norm_num) hp hzero.2.1 hzero.2.2).2
    exact fun q => ⟨fun hq => huniq q hq.1 hq.2, fun heq => heq.symm ▸ And.intro hp hmin⟩
  · intro d hd y t hq hqz
    obtain ⟨hqmin, hqu⟩ := stripGap_unique_min_of_stationary ha (hV _ hd) (hV' _ hd)
      (hm _ hd) (by norm_num) hq hqz.2.1 hqz.2.2
    have hdc := hu d hd ((stripMin_eq_of_isMinOn hq hqmin).trans hqz.1)
    subst d
    exact ⟨rfl, Prod.mk.inj (hqu (x, s) hp hmin).symm⟩
  · intro d hd hcd y t hq
    exact (hlower y t hq).trans ((stripGap_strictMonoOn_level ha hZ hj hq).monotoneOn hi hd hcd)
  · intro d hd hdc
    exact (stripGap_strictMonoOn_level ha hZ hj hp hd hi hdc).trans_eq hzero.1

end Crossing

lemma IsStripContact.mem_boxI (h : IsStripContact a V c x s) : c ∈ boxI :=
  stripBracket_subset (Ioo_subset_Icc_self h.level)

lemma IsStripContact.interior (h : IsStripContact a V c x s) :
    c ∈ interior boxI ∧ x ∈ Ioo 1.28688 1.28690 ∧ s ∈ Ioo 0.71224 0.71227 := by
  obtain ⟨hx, hs, _⟩ := contact_coordinates h.hx h.hs
  norm_num at hx hs ⊢
  exact ⟨stripBracket_interior (Ioo_subset_Icc_self h.level), hx, hs⟩

theorem IsStripContact.existsUnique_search (h : IsStripContact a V c x s) :
    ∃! p : ℝ × ℝ × ℝ, p.1 ∈ boxI ∧ p.2.1 ∈ Icc 1.28688 1.28690 ∧
      p.2.2 ∈ Icc 0.71224 0.71227 ∧ IsStripZero a p.1 p.2.1 p.2.2 (V p.1) := by
  obtain ⟨_, hx, hs⟩ := h.interior
  refine ⟨(c, x, s), ⟨h.mem_boxI, Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs, h.zero⟩, ?_⟩
  rintro ⟨d, y, t⟩ ⟨hd, hy, ht, hz⟩
  have hq := interior_subset (search_rectangle_mem_interior hy ht)
  obtain ⟨hc, hxy, hst⟩ := h.unique d hd y t hq hz
  exact Prod.ext hc (Prod.ext hxy hst)

lemma IsStripContact.local_gap (h : IsStripContact a V c x s) {d y t : ℝ}
    (hd : d ∈ boxI) (hcd : c ≤ d) (hq : (y, t) ∈ stripBox) :
    1 / 10 ^ 4 * ((y - x) ^ 2 + (t - s) ^ 2) ≤ stripGap a d (V d) y t :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (h.lower d hd hcd y t hq)

end DelaunayDirect.EndRegions
