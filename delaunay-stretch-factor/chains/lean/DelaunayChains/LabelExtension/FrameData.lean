module

public import DelaunayChains.LabelExtension.MollifiedExtension
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set Metric
open scoped Gradient

def centeredBox (r : ℝ) : Set Pt := Icc !₂[-r, -r] !₂[r, r]

def Qb : Set Pt := centeredBox 10

variable {r a b : ℝ} {X Y : Pt}

theorem mem_centeredBox_iff : X ∈ centeredBox r ↔ |x X| ≤ r ∧ |y X| ≤ r := by
  change ((∀ i : Fin 2, ![-r, -r] i ≤ X i) ∧ (∀ i : Fin 2, X i ≤ ![r, r] i)) ↔ _
  simp [Fin.forall_fin_succ, abs_le, x, y, and_assoc, and_left_comm, and_comm]

theorem isCompact_centeredBox (r : ℝ) : IsCompact (centeredBox r) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr
    (isCompact_Icc (a := ![-r, -r]) (b := ![r, r]))

theorem convex_centeredBox (r : ℝ) : Convex ℝ (centeredBox r) :=
  (convex_Icc ![-r, -r] ![r, r]).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

theorem isCompact_Qb : IsCompact Qb := isCompact_centeredBox 10

theorem mem_centeredBox_of_norm_le (h : ‖X‖ ≤ r) : X ∈ centeredBox r := by
  apply mem_centeredBox_iff.mpr
  simpa only [x, y, Real.norm_eq_abs] using
    And.intro ((PiLp.norm_apply_le X 0).trans h) ((PiLp.norm_apply_le X 1).trans h)

theorem mem_centeredBox_of_dist_le (hX : X ∈ centeredBox r) (hd : dist Y X ≤ a)
    (hr : r + a ≤ b) : Y ∈ centeredBox b := by
  have h (i : Fin 2) (hi : |X i| ≤ r) : |Y i| ≤ b := by
    have he := norm_le_norm_add_const_of_dist_le ((PiLp.dist_apply_le Y X i).trans hd)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
    exact he.trans ((add_le_add_left hi a).trans hr)
  obtain ⟨hx, hy⟩ := mem_centeredBox_iff.mp hX
  exact mem_centeredBox_iff.mpr ⟨h 0 hx, h 1 hy⟩

theorem ball_seven_subset_interior_Qb (hX : X ∈ centeredBox 3) :
    ball X 7 ⊆ interior Qb :=
  interior_maximal (fun _ hY => mem_centeredBox_of_dist_le hX (mem_ball.mp hY).le
    (by norm_num : (3 : ℝ) + 7 ≤ 10)) isOpen_ball

theorem centeredBox_three_subset_interior_Qb : centeredBox 3 ⊆ interior Qb :=
  fun _ hX => ball_seven_subset_interior_Qb hX (mem_ball_self (by norm_num))

theorem seven_le_dist_frame (hX : X ∈ centeredBox 3) (hY : Y ∈ frontier Qb) :
    7 ≤ dist X Y := by
  rw [dist_comm]
  exact le_of_not_gt fun hd => hY.2 (ball_seven_subset_interior_Qb hX hd)

theorem lipschitzOnWith_union_frame {S Z : Set Pt} {F : Pt → ℝ}
    (hs : S ⊆ centeredBox 3) (hb : ∀ X ∈ S, |F X| < 3)
    (hz : EqOn F 0 Z) (hf : EqOn F 0 (frontier Qb))
    (hl : LipschitzOnWith K₀ F (S ∪ Z)) :
    LipschitzOnWith K₀ F ((S ∪ Z) ∪ frontier Qb) := by
  have cross (X : Pt) (hX : X ∈ S ∪ Z) (Y : Pt) (hY : Y ∈ frontier Qb) :
      dist (F X) (F Y) ≤ K₀ * dist X Y := by
    rw [hf hY, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    rcases hX with hX | hX
    · exact (hb X hX).le.trans (le_trans (by norm_num [K₀] : (3 : ℝ) ≤ K₀ * (7 : ℝ))
        (mul_le_mul_of_nonneg_left (seven_le_dist_frame (hs hX) hY) K₀.coe_nonneg))
    · rw [hz hX, Pi.zero_apply, abs_zero]
      exact mul_nonneg K₀.coe_nonneg dist_nonneg
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  rintro X (hX | hX) Y (hY | hY)
  · exact hl.dist_le_mul _ hX _ hY
  · exact cross X hX Y hY
  · rw [dist_comm, dist_comm X]
    exact cross Y hY X hX
  · rw [hf hX, hf hY, Pi.zero_apply, Pi.zero_apply, dist_self]
    exact mul_nonneg K₀.coe_nonneg dist_nonneg

theorem exists_mollified_extension_of_frame {S Z G : Set Pt} {F : Pt → ℝ}
    (hG : frontier G = S) (ha : (Qb \ G) ∩ {p | x p = 0} ⊆ Z)
    (hz : EqOn F 0 Z) (hf : EqOn F 0 (frontier Qb))
    (hr : LipschitzOnWith K₀ F ((S ∩ {p | 0 ≤ x p} ∪ Z) ∪ frontier Qb))
    (hl : LipschitzOnWith K₀ F ((S ∩ {p | x p ≤ 0} ∪ Z) ∪ frontier Qb)) :
    ∃ Fe : Pt → ℝ, ContinuousOn Fe (Qb \ G) ∧ EqOn Fe F S ∧
      EqOn Fe 0 (zeroData Qb G) ∧ ContDiffOn ℝ 1 Fe (openParts Qb G) ∧
      ∀ p ∈ openParts Qb G, ‖∇ Fe p‖ < Real.sqrt 2 := by
  have sub (H : Set Pt) : (frontier G ∪ zeroData Qb G) ∩ H ⊆
      (S ∩ H ∪ Z) ∪ frontier Qb := by
    rw [hG]
    rintro X ⟨hX | hX | hX, hH⟩
    · exact Or.inl (Or.inl ⟨hX, hH⟩)
    · exact Or.inr hX
    · exact Or.inl (Or.inr (ha hX))
  rw [← hG]
  exact exists_mollified_extension isCompact_Qb (hf.union (hz.mono ha))
    (hr.mono (sub _)) (hl.mono (sub _))

end DelaunayChains.LabelExtension
