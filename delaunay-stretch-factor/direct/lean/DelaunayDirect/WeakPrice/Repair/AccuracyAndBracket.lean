module

public import DelaunayDirect.WeakPrice.Repair.FeasiblePrices
public import DelaunayDirect.WeakPrice.Repair.RepairedReading
public import DelaunayDirect.WeakPrice.Repair.RationalRounding

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open MeasureTheory Set
open scoped ENNReal Topology

variable {l : Level} {R : Rounding l} {F : Nodal l} {U V W : ℝ} {f : Reading}
  {S : Finset Point} {m : ℕ}

theorem WeakReading.V_W_le (hf : WeakReading f V) : V_W ≤ V := by
  refine csInf_le (s := {p | ∃ g, WeakReading g p}) ⟨1, ?_⟩ ⟨f, hf⟩
  rintro p ⟨g, hg⟩
  exact hg.1.price.1

theorem Feasible.V_W_le (hF : Feasible R F V) : V_W ≤ V + 3 * l.ε :=
  hF.weakReading_repairedReading.V_W_le

theorem V_W_le_L_b_add_of_nonempty (hne : (feasiblePrices R).Nonempty) :
    V_W ≤ L_b R + 3 * l.ε := by
  obtain ⟨F, hF⟩ := (isLeast_L_b_of_nonempty hne).1
  exact hF.V_W_le

theorem PriceBounds.price_bracket (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W)
    (R : Rounding l) : L_b R ≤ V_W ∧ V_W ≤ L_b R + 3 * l.ε :=
  ⟨h.L_b_le_V_W hatt R, V_W_le_L_b_add_of_nonempty (h.feasiblePrices_nonempty hatt R)⟩

end DelaunayDirect.WeakPrice.Repair
