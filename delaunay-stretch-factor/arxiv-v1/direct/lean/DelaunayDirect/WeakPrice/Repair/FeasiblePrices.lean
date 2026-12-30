module

public import DelaunayDirect.Basic
public import DelaunayDirect.WeakPrice.Repair.SparseRows
public import DelaunayDirect.WeakPrice.Repair.Recovery

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set

variable {l : Level} {U V W : ℝ} {R : Rounding l} {F : Nodal l}

structure PriceBounds (U : ℝ) : Prop where
  lower : 1.59349860184618 < U
  le_C_D_gp : U ≤ C_D_gp
  gp_le : C_D_gp ≤ C_D
  direct : C_D ≤ V_W
  upper : V_W ≤ 639 / 400

theorem Level.price_margin (l : Level) : 3 / 2 + 3 * l.ε < 1.59349860184618 := by
  linarith only [l.ε_le]

theorem PriceBounds.V_W_margins (h : PriceBounds U) (l : Level) :
    3 / 2 + 3 * l.ε < V_W ∧ V_W < 8 / 5 := by
  refine ⟨?_, h.upper.trans_lt (by norm_num)⟩
  calc
    _ < 1.59349860184618 := l.price_margin
    _ < U := h.lower
    _ ≤ C_D_gp := h.le_C_D_gp
    _ ≤ C_D := h.gp_le
    _ ≤ V_W := h.direct

theorem PriceBounds.exists_feasible_V_W (h : PriceBounds U)
    (hatt : ∃ f, WeakReading f V_W) (l : Level) :
    ∃ F : Nodal l, ∀ R : Rounding l, Feasible R F V_W := by
  obtain ⟨f, hf⟩ := hatt
  obtain ⟨hlo, hhi⟩ := h.V_W_margins l
  exact ⟨l.tiltedNodal f, fun R =>
    hf.feasible_tiltedNodal R ⟨by linarith only [hlo, l.ε_pos], hhi.le⟩⟩

namespace SparseForm

variable {ι : Type*}

def linearPart (f : SparseForm ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ f.support, (f.coeff i : ℝ) • ContinuousLinearMap.proj i

theorem eval_eq_linearPart (f : SparseForm ι) (X : ι → ℝ) :
    f.eval X = f.constant + f.linearPart X := by
  simp [eval_eq_sum, linearPart]

end SparseForm

def feasibleAssignments (R : Rounding l) : Set (ProgramVar l → ℝ) :=
  {X | Feasible R (fun i => X (some i)) (X none)}

@[simp] theorem programPoint_mem_feasibleAssignments :
    programPoint F V ∈ feasibleAssignments R ↔ Feasible R F V := Iff.rfl

theorem feasibleAssignments_eq_iInter (R : Rounding l) :
    feasibleAssignments R = ⋂ row : ProgramRow l,
      {X | (row.form R.index).linearPart X ≤ -((row.form R.index).constant : ℝ)} := by
  ext X
  simp only [feasibleAssignments, mem_ofPred_eq, feasible_iff_sparseRows_at, mem_iInter,
    SparseForm.eval_eq_linearPart, le_neg_iff_add_nonpos_left]

theorem isClosed_feasibleAssignments (R : Rounding l) : IsClosed (feasibleAssignments R) := by
  rw [feasibleAssignments_eq_iInter]
  exact isClosed_iInter fun row =>
    isClosed_le (row.form R.index).linearPart.continuous continuous_const

theorem feasibleAssignments_subset_box (R : Rounding l) :
    feasibleAssignments R ⊆ Icc (programPoint (fun _ => -4) (3 / 2))
      (programPoint (fun _ => 4) (8 / 5)) := by
  intro X hX
  change Feasible R (fun i => X (some i)) (X none) at hX
  constructor
  · rintro (_ | i)
    · exact hX.price.1
    · exact (abs_le.mp (hX.bound i)).1
  · rintro (_ | i)
    · exact hX.price.2
    · exact (abs_le.mp (hX.bound i)).2

theorem isCompact_feasibleAssignments (R : Rounding l) : IsCompact (feasibleAssignments R) :=
  isCompact_Icc.of_isClosed_subset (isClosed_feasibleAssignments R)
    (feasibleAssignments_subset_box R)

def feasiblePrices (R : Rounding l) : Set ℝ := {V | ∃ F, Feasible R F V}

theorem feasiblePrices_eq_image (R : Rounding l) :
    feasiblePrices R = (fun X => X none) '' feasibleAssignments R := by
  ext V
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨programPoint F V, hF, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨fun i => X (some i), hX⟩

theorem isCompact_feasiblePrices (R : Rounding l) : IsCompact (feasiblePrices R) := by
  rw [feasiblePrices_eq_image]
  exact (isCompact_feasibleAssignments R).image (continuous_apply none)

theorem isLeast_L_b_of_nonempty (hne : (feasiblePrices R).Nonempty) :
    IsLeast (feasiblePrices R) (L_b R) :=
  (isCompact_feasiblePrices R).isLeast_sInf hne

theorem Feasible.L_b_le (hF : Feasible R F V) : L_b R ≤ V :=
  csInf_le (isCompact_feasiblePrices R).bddBelow ⟨F, hF⟩

namespace PriceBounds

variable (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W) (R : Rounding l)

include h hatt

theorem V_W_mem_feasiblePrices : V_W ∈ feasiblePrices R := by
  obtain ⟨F, hF⟩ := h.exists_feasible_V_W hatt l
  exact ⟨F, hF R⟩

theorem feasiblePrices_nonempty : (feasiblePrices R).Nonempty :=
  ⟨V_W, h.V_W_mem_feasiblePrices hatt R⟩

theorem isLeast_L_b : IsLeast (feasiblePrices R) (L_b R) :=
  isLeast_L_b_of_nonempty (h.feasiblePrices_nonempty hatt R)

theorem L_b_le_V_W : L_b R ≤ V_W :=
  (h.isLeast_L_b hatt R).2 (h.V_W_mem_feasiblePrices hatt R)

end PriceBounds

end DelaunayDirect.WeakPrice.Repair
