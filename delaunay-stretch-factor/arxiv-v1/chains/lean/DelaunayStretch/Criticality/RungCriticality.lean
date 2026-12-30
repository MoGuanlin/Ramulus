module

public import DelaunayStretch.Criticality.OppositeTiltPositiveShift

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder

variable {n m : ℕ}

namespace DiskChain
namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem deriv2_commonCostSpan_neg_of_oppositeM_pos (h₁ : 0 < C.oppositeM j)
    (h₂ : 0 < (C.symmetry .reverse).oppositeM j.rev) :
    deriv (deriv (C.commonCostSpan j)) 0 < 0 := by
  obtain ⟨hH₁, hH₂, _⟩ := C.tipVector_heights j
  have hl := mul_pos (mul_pos hH₁ (sq_pos_of_pos h.left_wedge.oppositeRate_pos)) h₁
  have hr := mul_pos (mul_pos hH₂ (sq_pos_of_pos h.reverse.left_wedge.oppositeRate_pos)) h₂
  exact neg_pos.mp ((add_pos hl hr).trans_le h.second_variation)

end OppositeTies

end DiskChain

end DelaunayStretch
