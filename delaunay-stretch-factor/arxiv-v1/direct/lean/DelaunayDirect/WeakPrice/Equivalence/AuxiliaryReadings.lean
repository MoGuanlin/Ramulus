module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySupremum
public import DelaunayDirect.WeakPrice.Equivalence.TraceLimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

variable {n : ℕ} {P : ℝ} {R : SideReading}

namespace AuxiliaryCell

def entryFraction (a : Option Separator) : ℝ :=
  a.elim 0 fun d => 1 - d.fraction

def exitFraction (b : Option Separator) : ℝ := b.elim 0 Separator.fraction

theorem entryFraction_mem (a : Option Separator) : entryFraction a ∈ Icc (0 : ℝ) 1 := by
  cases a with
  | none => exact left_mem_Icc.mpr zero_le_one
  | some d => exact Icc.one_sub_mem (Ioo_subset_Icc_self d.fraction_mem)

theorem exitFraction_mem (b : Option Separator) : exitFraction b ∈ Icc (0 : ℝ) 1 := by
  cases b with
  | none => exact left_mem_Icc.mpr zero_le_one
  | some d => exact Ioo_subset_Icc_self d.fraction_mem

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem mark_entryFraction :
    mark C.center C.radius C.θ C.entry (entryFraction a) =
      Complex.ofReal (a.elim 0 Separator.u) := by
  cases a with
  | none =>
    rw [entryFraction, Option.elim_none, mark_zero, Option.elim_none, Complex.ofReal_zero]
    exact C.source_eq
  | some d => exact C.entrySide.entry_mark C.ordered C.radius_pos C.exit_mem C.lt

theorem mark_exitFraction :
    mark C.center C.radius C.θ C.exit (exitFraction b) =
      Complex.ofReal (b.elim 1 Separator.u) := by
  cases b with
  | none =>
    rw [exitFraction, Option.elim_none, mark_zero, Option.elim_none, Complex.ofReal_one]
    exact C.target_eq
  | some d => exact C.exitSide.exit_mark C.ordered C.radius_pos C.entry_mem C.lt

end AuxiliaryCell

namespace AuxiliaryDevelopment

open AuxiliaryCell

variable (D : AuxiliaryDevelopment n)

def entryReading (R : SideReading) (h : D.boundary.Vertex → ℝ) (i : Fin (n + 1)) : ℝ :=
  sideValue R (D.cell i).radius (D.cell i).θ (h ∘ D.vertexMap i) (D.cell i).entry
    (oppositeAngle (D.cell i).θ (D.cell i).entry) (entryFraction (D.d i.castSucc))

def exitReading (R : SideReading) (h : D.boundary.Vertex → ℝ) (i : Fin (n + 1)) : ℝ :=
  sideValue R (D.cell i).radius (D.cell i).θ (h ∘ D.vertexMap i) (D.cell i).exit
    (π - oppositeAngle (D.cell i).θ (D.cell i).exit) (exitFraction (D.d i.succ))

variable {h : D.boundary.Vertex → ℝ}

theorem cell_increment_le (hc : PolygonComparison P R)
    (hh : D.boundary.SideAdmissible D.develop h) (i : Fin (n + 1)) :
    D.exitReading R h i - D.entryReading R h i ≤
      P * dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) := by
  have hi := hc (D.cell i).size (D.cell i).center (D.cell i).radius_pos (D.cell i).ordered
    ((D.sideAdmissible_iff h).mp hh i) (D.cell i).entry_ne_exit
    _ (entryFraction_mem (D.d i.castSucc)) _ (exitFraction_mem (D.d i.succ))
  rw [(D.cell i).mark_exitFraction, (D.cell i).mark_entryFraction, dist_comm] at hi
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact hi

theorem entryReading_zero (he : EndpointExact R) (hh : D.boundary.SideAdmissible D.develop h) :
    D.entryReading R h 0 = h D.boundary.source := by
  let C := D.cell 0
  have hend := he.side_endpoints C.radius_pos C.ordered ((D.sideAdmissible_iff h).mp hh 0)
    C.entry (C.ordered.oppositeAngle_mem C.entry)
  have hz : entryFraction (D.d (0 : Fin (n + 1)).castSucc) = 0 :=
    congrArg entryFraction D.d_zero
  rw [entryReading, hz, hend.1, Function.comp_apply, D.vertexMap_source]

private theorem supplement_mem {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : π - φ ∈ Ioo 0 π :=
  ⟨sub_pos.mpr hφ.2, sub_lt_self _ hφ.1⟩

theorem exitReading_last (he : EndpointExact R) (hh : D.boundary.SideAdmissible D.develop h) :
    D.exitReading R h (Fin.last n) = h D.boundary.target := by
  let C := D.cell (Fin.last n)
  have hend := he.side_endpoints C.radius_pos C.ordered ((D.sideAdmissible_iff h).mp hh _)
    C.exit (supplement_mem (C.ordered.oppositeAngle_mem C.exit))
  have hz : exitFraction (D.d (Fin.last n).succ) = 0 := congrArg exitFraction D.d_last
  rw [exitReading, hz, hend.1, Function.comp_apply, D.vertexMap_target]

theorem separator_label_bound (hh : D.boundary.SideAdmissible D.develop h) (j : Fin n) :
    |h (D.boundary.joinUpper j) - h (D.boundary.joinLower j)| ≤
      dist (D.separator j).L (D.separator j).U := by
  rw [abs_sub_comm, ← D.develop_joinLower, ← D.develop_joinUpper]
  exact hh (D.boundary.adj_join j)

theorem exitReading_castSucc (R : SideReading) (h : D.boundary.Vertex → ℝ) (j : Fin n) :
    D.exitReading R h j.castSucc = R (dist (D.separator j).L (D.separator j).U)
      (h (D.boundary.joinLower j)) (h (D.boundary.joinUpper j))
      (π - D.exitAngle j) (D.separator j).fraction := by
  rw [exitReading, sideValue, (D.separator_chords j).1, Function.comp_apply,
    Function.comp_apply, (D.vertexMap_exit_endpoints j).1, (D.vertexMap_exit_endpoints j).2,
    congrArg exitFraction (D.d_internal j)]
  rfl

theorem entryReading_succ (hr : OrientationIndependent R)
    (hh : D.boundary.SideAdmissible D.develop h) (j : Fin n) :
    D.entryReading R h j.succ = R (dist (D.separator j).L (D.separator j).U)
      (h (D.boundary.joinLower j)) (h (D.boundary.joinUpper j))
      (D.entryAngle j) (D.separator j).fraction := by
  have hz : entryFraction (D.d j.succ.castSucc) = 1 - (D.separator j).fraction :=
    congrArg entryFraction (D.d_internal j)
  rw [entryReading, sideValue, (D.separator_chords j).2, Function.comp_apply,
    Function.comp_apply, (D.vertexMap_entry_endpoints j).1, (D.vertexMap_entry_endpoints j).2, hz]
  exact hr (dist_pos.mpr (D.separator j).ne) (D.separator_label_bound hh j)
    (D.entryAngle_mem j) (Ioo_subset_Icc_self (D.separator j).fraction_mem)

theorem entryReading_le_exitReading (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hh : D.boundary.SideAdmissible D.develop h) (j : Fin n)
    (hj : D.exitAngle j + D.entryAngle j ≤ π) :
    D.entryReading R h j.succ ≤ D.exitReading R h j.castSucc := by
  rw [D.entryReading_succ hr hh, D.exitReading_castSucc]
  exact hm (dist_pos.mpr (D.separator j).ne) (D.separator_label_bound hh j)
    (Ioo_subset_Icc_self (D.separator j).fraction_mem) (D.entryAngle_mem j)
    (supplement_mem (D.exitAngle_mem j)) (le_sub_iff_add_le'.mpr hj)

end AuxiliaryDevelopment

theorem sum_reading_increments (incoming outgoing : Fin (n + 1) → ℝ) :
    ∑ i, (outgoing i - incoming i) = outgoing (Fin.last n) - incoming 0 +
      ∑ j : Fin n, (outgoing j.castSucc - incoming j.succ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc outgoing, Fin.sum_univ_succ incoming]
  abel

theorem reading_increase_le_sum {incoming outgoing cost : Fin (n + 1) → ℝ}
    (hcell : ∀ i, outgoing i - incoming i ≤ cost i)
    (hcut : ∀ j : Fin n, incoming j.succ ≤ outgoing j.castSucc) :
    outgoing (Fin.last n) - incoming 0 ≤ ∑ i, cost i := by
  calc
    _ ≤ ∑ i, (outgoing i - incoming i) := by
      rw [sum_reading_increments]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hcut j))
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcell i

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem label_increase_le (hlegal : D.WeaklyLegal) (he : EndpointExact R)
    (hr : OrientationIndependent R) (hm : AngularMonotone R) (hc : PolygonComparison P R)
    {h : D.boundary.Vertex → ℝ} (hh : D.boundary.SideAdmissible D.develop h) :
    h D.boundary.target - h D.boundary.source ≤ P := by
  have hs := reading_increase_le_sum (D.cell_increment_le hc hh)
    (fun j => D.entryReading_le_exitReading hr hm hh j (hlegal j))
  rwa [D.exitReading_last he hh, D.entryReading_zero he hh, ← Finset.mul_sum,
    D.sum_lengths, mul_one] at hs

theorem terminalDistance_le_of_polygonComparison (hlegal : D.WeaklyLegal) (he : EndpointExact R)
    (hr : OrientationIndependent R) (hm : AngularMonotone R) (hc : PolygonComparison P R) :
    D.boundary.terminalDistance D.develop ≤ P := by
  simpa only [BoundaryLists.sourceLabel_target, BoundaryLists.sourceLabel_source, sub_zero] using
    D.label_increase_le hlegal he hr hm hc (D.boundary.sourceLabel_admissible D.develop)

end AuxiliaryDevelopment

namespace WeakReading

variable {f : ℝ → ℝ → ℝ → ℝ} (hf : WeakReading P f)
include hf

theorem terminalDistance_le (D : AuxiliaryDevelopment n) (hlegal : D.WeaklyLegal) :
    D.boundary.terminalDistance D.develop ≤ P :=
  D.terminalDistance_le_of_polygonComparison hlegal hf.readingLaws.endpointExact
    hf.readingLaws.orientationIndependent hf.readingLaws.angularMonotone hf.polygonComparison

theorem distance_le (T : AuxiliaryTest n) : T.distance ≤ P :=
  hf.terminalDistance_le T.toAuxiliaryDevelopment fun j => (T.strictlyLegal j).le

theorem mem_upperBounds_auxiliaryDistances (M b : ℕ) :
    P ∈ upperBounds (auxiliaryDistances M b) :=
  mem_upperBounds_auxiliaryDistances_iff.mpr ⟨hf.price.1, fun T _ => hf.distance_le T⟩

end WeakReading

theorem sInf_weakPrices_mem_upperBounds_auxiliaryDistances (hne : weakPrices.Nonempty) (M b : ℕ) :
    sInf weakPrices ∈ upperBounds (auxiliaryDistances M b) := by
  intro d hd
  apply le_csInf hne
  rintro _ ⟨f, hf⟩
  exact hf.mem_upperBounds_auxiliaryDistances M b hd

theorem bddAbove_auxiliaryDistances (hne : weakPrices.Nonempty) (M b : ℕ) :
    BddAbove (auxiliaryDistances M b) :=
  ⟨_, sInf_weakPrices_mem_upperBounds_auxiliaryDistances hne M b⟩

theorem monotone_auxiliarySupremum (hne : weakPrices.Nonempty) (M : ℕ) :
    Monotone (auxiliarySupremum M) :=
  fun _ B h => auxiliarySupremum_mono h (bddAbove_auxiliaryDistances hne M B)

theorem auxiliarySupremum_le_sInf_weakPrices (hne : weakPrices.Nonempty) (M b : ℕ) :
    auxiliarySupremum M b ≤ sInf weakPrices :=
  csSup_le (auxiliaryDistances_nonempty M b)
    (sInf_weakPrices_mem_upperBounds_auxiliaryDistances hne M b)

end DelaunayDirect.SaturatedPrice
