import DelaunayChains.SaturatedGates.ForwardPath
import DelaunayChains.SaturatedGates.RailSimilarity

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder

variable {n : ℕ} {j : Fin n} {s u : Side} {w w' : Edge n → ℝ}

theorem walkCost_sub_of_railPair
    (hw : ∀ e, e ≠ .rail j.castSucc u → e ≠ .rail j.succ u → e ≠ .rung j → w' e = w e)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    (hs : (railPair j s).IsSubwalk p.val) :
    walkCost (cost w') p.val - walkCost (cost w) p.val =
      (w' (.rail j.castSucc s) + w' (.rail j.succ s)) -
      (w (.rail j.castSucc s) + w (.rail j.succ s)) := by
  obtain ⟨q, r, he⟩ := hs
  obtain ⟨hq, hr⟩ := railPair_outer_columns p he
  have outside {a b : Node n} (v : (graph n).Walk a b)
      (hv : ∀ e, Sum.inr e ∈ v.support → column e.right ≤ j.val ∨ j.val + 2 ≤ column e.left) :
      walkCost (cost w') v = walkCost (cost w) v := by
    rw [← one_mul (walkCost (cost w) v)]
    refine walkCost_eq_mul_of_support v fun e hm => ?_
    rw [one_mul]
    have hb := hv e hm
    apply hw e <;> rintro rfl <;>
      simp only [Edge.left, Edge.right, column_tag] at hb <;> simp [column] at hb
  have h₁ := outside q fun e hm => .inl (hq e hm)
  have h₂ := outside r fun e hm => .inr (hr e hm)
  simp only [he, walkCost_append, h₁, h₂, walkCost_railPair]
  abel

end DelaunayChains.SaturatedGates
