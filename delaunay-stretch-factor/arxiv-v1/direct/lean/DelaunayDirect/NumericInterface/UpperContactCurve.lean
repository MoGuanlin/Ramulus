module

public import DelaunayDirect.NumericInterface.UpperContact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set ContactSide

namespace ODERootData

variable (R : ODERootData) {a : ℝ}

theorem C_star_mem : R.C_star ∈ Ioo R.E_0 R.A_0 :=
  ⟨R.angle_order.2.1, R.angle_order.2.2.1⟩

theorem E_0_lt_A_0 : R.E_0 < R.A_0 := R.C_star_mem.1.trans R.C_star_mem.2

end ODERootData

end DelaunayDirect
