module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDevelopment
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDistance
import DelaunayDirect.UpperDirect.TerminalCyclicExtrema
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace TerminalRefinement

theorem strictConcaveOn_chord {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConcaveOn ℝ (Icc 0 (2 * π)) (chord ρ) := by
  have half_mem {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) : x / 2 ∈ Icc 0 π :=
    ⟨div_nonneg hx.1 zero_le_two, by linarith only [hx.2]⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := strictConcaveOn_sin_Icc.2 (half_mem hx) (half_mem hy)
    (fun he => hxy (by linarith only [he])) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold chord
  rw [show (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) by ring]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h (mul_pos two_pos hρ))

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

namespace BoundaryRun

variable {ρ g : ℝ} {n m : ℕ} {α : Fin n → ℝ}

def maxChordSum (ρ g : ℝ) (n : ℕ) : ℝ := n * chord ρ (g / n)

theorem equal_subdivision (ρ : ℝ) (hg : 0 < g) (hn : 0 < n) :
    0 < g / n ∧ (∑ _ : Fin n, g / n) = g ∧
      (∑ _ : Fin n, chord ρ (g / n)) = maxChordSum ρ g n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨div_pos hg hn', ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne']
  · simp [maxChordSum]

theorem sum_chord_optimal (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) (hn : 0 < n)
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) :
    (∑ i, chord ρ (α i)) ≤ maxChordSum ρ g n ∧
      ((∑ i, chord ρ (α i)) = maxChordSum ρ g n ↔ ∀ i, α i = g / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have hm : ∑ i, (n : ℝ)⁻¹ • α i = g / n := by
    rw [← Finset.smul_sum, hs, smul_eq_mul, inv_mul_eq_div]
  have hmem (i) (_ : i ∈ Finset.univ) : α i ∈ Icc 0 (2 * π) := by
    have hi := Finset.single_le_sum (f := α) (fun j _ => (hα j).le) (Finset.mem_univ i)
    exact ⟨(hα i).le, hi.trans (hs.le.trans hg.2.le)⟩
  have hc := strictConcaveOn_chord hρ
  have hj := hc.concaveOn.le_map_sum (fun _ _ => (inv_pos.mpr hn').le) hw hmem
  have he := hc.map_sum_eq_iff (fun _ _ => inv_pos.mpr hn') hw hmem
  rw [hm, ← Finset.smul_sum, smul_eq_mul, inv_mul_le_iff₀ hn'] at hj
  rw [hm, ← Finset.smul_sum, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hn'.ne'] at he
  exact ⟨hj, by simpa only [maxChordSum, Finset.mem_univ, forall_true_left] using he⟩

theorem strictMonoOn_maxChordSum (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) :
    StrictMonoOn (maxChordSum ρ g) (Ioi 0) := by
  have hgap {k : ℕ} (hk : 0 < k) : g / k ∈ Ioo 0 (2 * π) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt hk
    exact ⟨div_pos hg.1 (zero_lt_one.trans_le hk'), (div_le_self hg.1.le hk').trans_lt hg.2⟩
  intro n hn m hm hnm
  have hlt : g / m < g / n :=
    div_lt_div_of_pos_left hg.1 (by exact_mod_cast (show 0 < n from hn)) (by exact_mod_cast hnm)
  have h := (strictConcaveOn_chord hρ).secant_strict_mono
    (left_mem_Icc.mpr (mul_pos two_pos pi_pos).le)
    (Ioo_subset_Icc_self (hgap hm)) (Ioo_subset_Icc_self (hgap hn))
    (hgap hm).1.ne' (hgap hn).1.ne' hlt
  have hz : chord ρ 0 = 0 := by simp [chord]
  simp only [hz, sub_zero, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hg.1] at h
  rw [mul_comm _ (n : ℝ), mul_comm _ (m : ℝ)] at h
  exact h

theorem sum_chord_lt_maxChordSum_iff (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π))
    (hn : 0 < n) (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) (hnm : n ≤ m) :
    (∑ i, chord ρ (α i)) < maxChordSum ρ g m ↔ n < m ∨ ∃ i j, α i ≠ α j := by
  obtain ⟨hle, heq⟩ := sum_chord_optimal hρ hg hn hα hs
  rcases hnm.eq_or_lt with rfl | hlt
  · rw [hle.lt_iff_ne, Ne, heq, lt_self_iff_false, false_or]
    constructor
    · contrapose!
      intro h i
      have hi : (n : ℝ) * α i = g := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_congr rfl (fun j _ => h i j)).trans hs
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm, hi]
    · rintro ⟨i, j, hij⟩ h
      exact hij ((h i).trans (h j).symm)
  · exact iff_of_true (hle.trans_lt (strictMonoOn_maxChordSum hρ hg hn (hn.trans hlt) hlt))
      (Or.inl hlt)

theorem sum_chord_reserved (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) (hn : 0 < n)
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) (M : ℕ) :
    (∑ i, chord ρ (α i)) ≤ maxChordSum ρ g (max M n) ∧
      ((∑ i, chord ρ (α i)) = maxChordSum ρ g (max M n) ↔
        M ≤ n ∧ ∀ i, α i = g / n) := by
  rcases le_or_gt M n with h | h
  · rw [max_eq_right h, and_iff_right h]
    exact sum_chord_optimal hρ hg hn hα hs
  · have hlt := (sum_chord_lt_maxChordSum_iff hρ hg hn hα hs h.le).mpr (.inl h)
    rw [max_eq_left h.le]
    exact ⟨hlt.le, iff_of_false hlt.ne (fun he => h.not_ge he.1)⟩

end BoundaryRun

namespace AuxiliaryCell

open BoundaryRun

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def lowerGap (x : Fin C.lowerSteps) : ℝ := gap C.θ (C.lower x.castSucc)

def upperGap (y : Fin C.upperSteps) : ℝ := gap C.θ (C.upper y.succ)

theorem lowerGap_pos (x : Fin C.lowerSteps) : 0 < C.lowerGap x :=
  (C.ordered.gap_mem _).1

theorem upperGap_pos (y : Fin C.upperSteps) : 0 < C.upperGap y :=
  (C.ordered.gap_mem _).1

private theorem sum_runGap_mem {m : ℕ} (hm : 0 < m) (f : Fin m → C.Vertex)
    (hf : Function.Injective f) {k : C.Vertex} (hk : k ∉ range f) :
    (∑ i, gap C.θ (f i)) ∈ Ioo 0 (2 * π) := by
  refine ⟨Finset.sum_pos (fun i _ => (C.ordered.gap_mem (f i)).1)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩, ?_⟩
  let e : Fin m ↪ C.Vertex := ⟨f, hf⟩
  have hout : k ∉ Finset.univ.map e := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact hk ⟨i, hi⟩
  rw [← sum_gap C.θ]
  exact (Finset.sum_map Finset.univ e (gap C.θ)).symm.trans_lt
    (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k) hout
      (C.ordered.gap_mem k).1 (fun j _ _ => (C.ordered.gap_mem j).1.le))

theorem sum_lowerGap_mem (h : 0 < C.lowerSteps) :
    (∑ x, C.lowerGap x) ∈ Ioo 0 (2 * π) := by
  apply C.sum_runGap_mem h (forwardSide C.lowerStart C.exit) _ (k := C.exit)
  · exact fun he => ((mem_range_forwardSide _ _ _).mp he).2 rfl
  · exact C.lower_injective.comp (Fin.castSucc_injective _)

theorem sum_upperGap_mem (h : 0 < C.upperSteps) :
    (∑ y, C.upperGap y) ∈ Ioo 0 (2 * π) := by
  apply C.sum_runGap_mem h (backwardSide C.entry C.upperEnd) _ (k := C.entry)
  · exact fun he => ((mem_range_backwardSide _ _ _).mp he).2 rfl
  · exact C.upper_injective.comp (Fin.succ_injective _)

theorem dist_lowerPoint (x : Fin C.lowerSteps) :
    dist (C.lowerPoint x.castSucc) (C.lowerPoint x.succ) = chord C.radius (C.lowerGap x) := by
  rw [lowerPoint, lowerPoint, C.lower_step]
  exact C.ordered.dist_eq_chord C.center C.radius_pos _

theorem dist_upperPoint (y : Fin C.upperSteps) :
    dist (C.upperPoint y.castSucc) (C.upperPoint y.succ) = chord C.radius (C.upperGap y) := by
  rw [dist_comm, upperPoint, upperPoint, ← C.upper_step]
  exact C.ordered.dist_eq_chord C.center C.radius_pos _

end AuxiliaryCell

namespace AuxiliaryDevelopment

open BoundaryRun

variable {n : ℕ} (D : AuxiliaryDevelopment n) (i : Fin (n + 1))

theorem lowerRunLength_eq_sum_chord :
    D.boundary.lowerRunLength D.develop i =
      ∑ x, chord (D.cell i).radius ((D.cell i).lowerGap x) := by
  unfold BoundaryLists.lowerRunLength
  exact Finset.sum_congr rfl fun x _ => by
    rw [D.develop_lower, D.develop_lower, AuxiliaryCell.dist_lowerPoint]

theorem upperRunLength_eq_sum_chord :
    D.boundary.upperRunLength D.develop i =
      ∑ y, chord (D.cell i).radius ((D.cell i).upperGap y) := by
  unfold BoundaryLists.upperRunLength
  exact Finset.sum_congr rfl fun y _ => by
    rw [D.develop_upper, D.develop_upper, AuxiliaryCell.dist_upperPoint]

theorem lowerRunLength_reserved (h : 0 < (D.cell i).lowerSteps) (M : ℕ) :
    let C := D.cell i
    let g := ∑ x, C.lowerGap x
    let L := maxChordSum C.radius g (max M C.lowerSteps)
    D.boundary.lowerRunLength D.develop i ≤ L ∧
      (D.boundary.lowerRunLength D.develop i = L ↔
        M ≤ C.lowerSteps ∧ ∀ x, C.lowerGap x = g / C.lowerSteps) := by
  rw [D.lowerRunLength_eq_sum_chord]
  exact sum_chord_reserved (D.cell i).radius_pos ((D.cell i).sum_lowerGap_mem h) h
    (D.cell i).lowerGap_pos rfl M

theorem upperRunLength_reserved (h : 0 < (D.cell i).upperSteps) (M : ℕ) :
    let C := D.cell i
    let g := ∑ y, C.upperGap y
    let L := maxChordSum C.radius g (max M C.upperSteps)
    D.boundary.upperRunLength D.develop i ≤ L ∧
      (D.boundary.upperRunLength D.develop i = L ↔
        M ≤ C.upperSteps ∧ ∀ y, C.upperGap y = g / C.upperSteps) := by
  rw [D.upperRunLength_eq_sum_chord]
  exact sum_chord_reserved (D.cell i).radius_pos ((D.cell i).sum_upperGap_mem h) h
    (D.cell i).upperGap_pos rfl M

end AuxiliaryDevelopment

end SaturatedPrice

end DelaunayDirect
