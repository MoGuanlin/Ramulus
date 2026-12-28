module

public import DelaunayDirect.NumericInterface.UpperReset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {a θ : ℝ}

def gSecond (z : ℝ) : ℝ := R.fSecond z - R.U_star * sin z

end ODERootData

end DelaunayDirect
