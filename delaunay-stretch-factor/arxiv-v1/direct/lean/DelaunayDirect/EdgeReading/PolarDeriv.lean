module

public import DelaunayDirect.EdgeReading.PolarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Real Set

variable {s : Set ℝ} {x r' θ' w : ℝ} {r θ b : ℝ → ℝ} {P : ℝ → ℝ → ℝ}

theorem hasDerivWithinAt_labelSlope (hl : sin (θ x) ≠ 0)
    (hdθ : HasDerivWithinAt θ θ' s x) (hdb : HasDerivWithinAt b (w * θ') s x) :
    HasDerivWithinAt (fun y => b y / sin (θ y))
      ((w - b x / sin (θ x) * cos (θ x)) / sin (θ x) * θ') s x := by
  refine (hdb.fun_div hdθ.sin hl).congr_deriv ?_
  field_simp

end DelaunayDirect.EdgeReading
