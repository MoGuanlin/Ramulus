module

public import DelaunayStretch.UpperBound.SignedCircleCosts.DiskCosts
public import DelaunayStretch.UpperBound.SignedCircleCosts.LocalSwitches
public import DelaunayStretch.UpperBound.SignedCircleCosts.WingGeometry

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Side

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {a φ b ψ : ℝ}

namespace SaturatedGates

variable (hs : SaturatedGates A i) (hend : A.d (Fin.last (n + 1)) = 0)
include hs hend

theorem right_ratio_bound (h : IsSwitch A i)
    (hna : x (A.disk i).center ≤ x (levelMidpoint A i.castSucc)) :
    A.h i.succ / A.h i.castSucc < (π / 2 - 1) / 2 := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  exact hs.nonacute_switch_ratio hend g h (by rwa [← not_lt, g.entrance.acute_iff, not_lt])

theorem right_switch_or_acute
    (hacute : x (levelMidpoint A i.castSucc) < x (A.disk i).center →
      (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧ A.h i.succ < 2 * A.h i.castSucc / 3)
    (h : IsSwitch A i ∨ x (levelMidpoint A i.castSucc) < x (A.disk i).center) :
    IsSwitch A i ∧ A.h i.succ / A.h i.castSucc < 2 / 3 := by
  rcases lt_or_ge (x (levelMidpoint A i.castSucc)) (x (A.disk i).center) with ha | hn
  · obtain ⟨ht, hw⟩ := hacute ha
    obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
    have hsw := hs.switch_of_tied hend g ht
    exact ⟨hsw, by rwa [div_lt_iff₀ hsw.in_pos, div_mul_eq_mul_div]⟩
  · have hsw := h.resolve_right hn.not_gt
    exact ⟨hsw, (hs.right_ratio_bound hend hsw hn).trans nonacute_bound_lt_two_thirds⟩

end SaturatedGates

end DelaunayStretch.SignedCircleCosts
