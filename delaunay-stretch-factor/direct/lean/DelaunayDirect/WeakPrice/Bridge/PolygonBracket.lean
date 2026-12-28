module

public import DelaunayDirect.WeakPrice.Bridge.PolygonCoreValue

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

open Set UnitPolygon UnitPolygon.Polygon UnitPolygon.Recovery

variable {l : Level} {b : ℕ}

namespace PriceBounds

variable {U : ℝ} (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W)
include h hatt

theorem gridRounding_bracket (r : GridRounding l.b) :
    (L_b (l.roundingEquiv r) ≤ W l.b ∧ W l.b ≤ V_W ∧
      V_W ≤ L_b (l.roundingEquiv r) + 3 * ε l.b) ∧
    (W l.b ≤ V_W ∧ V_W ≤ W l.b + 3 * ε l.b) := by
  obtain ⟨hlo, hhi⟩ := h.V_W_margins l
  have hr := (h.price_bracket hatt (l.roundingEquiv r)).2
  rw [← l.polygon_ε] at hlo hr
  exact Recovery.unitPolygon_bracket l.large r (h.W_le_V_W hatt l.b)
    (h.exists_coreValueSpec hatt l) (l.L_b_le_of_feasibleArray r) hr hlo hhi.le

theorem W_bracket (hb : 32 ≤ b) : W b ≤ V_W ∧ V_W ≤ W b + 3 * ε b := by
  let l : Level := ⟨b, hb⟩
  exact (h.gridRounding_bracket hatt (l := l) (l.roundingEquiv.symm l.rationalRounding)).2

end PriceBounds

variable {U₀ : ℝ} {R : ODERootData} (hW : ∃ g, IntegratedErrors.IsWeakReading g U₀)
  (hcap : U₀ ≤ 639 / 400) (hL : DirectLowerNumericCert R)
include hW hcap hL

theorem W_bracket (hb : 32 ≤ b) : W b ≤ V_W ∧ V_W ≤ W b + 3 * ε b :=
  (priceBounds_of_weakReading hW hcap hL).W_bracket (exists_weakReading_V_W hW) hb

theorem polygon_upper_bracket :
    ∀ b ≥ 32, sInf SaturatedPrice.weakPrices ≤ W b + 3 * (1 / 2 : ℝ) ^ b := by
  intro b hb
  rw [← V_W_eq_sInf_weakPrices, one_div, inv_pow, ← ε_eq_inv_pow]
  exact (W_bracket hW hcap hL hb).2

end DelaunayDirect.WeakPrice.Repair
