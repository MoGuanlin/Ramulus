module

public import DelaunayDirect.WeakPrice.Repair.SparseForms

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

variable {ι : Type*} {l : Level}

namespace SparseForm

@[simp] theorem coeff_const (q : ℚ) (i : ι) : (const q).coeff i = 0 := rfl

@[simp] theorem coeff_add (f g : SparseForm ι) (i : ι) :
    (f + g).coeff i = f.coeff i + g.coeff i := rfl

@[simp] theorem coeff_sub (f g : SparseForm ι) (i : ι) :
    (f - g).coeff i = f.coeff i - g.coeff i := rfl

@[simp] theorem coeff_smul (q : ℚ) (f : SparseForm ι) (i : ι) :
    (q • f).coeff i = q * f.coeff i := rfl

def interval (lo y hi : SparseForm ι) (upper : Bool) : SparseForm ι :=
  if upper then y - hi else lo - y

@[simp] theorem eval_interval (lo y hi : SparseForm ι) (b : Bool) (X : ι → ℝ) :
    (interval lo y hi b).eval X = intervalRow (lo.eval X) (y.eval X) (hi.eval X) b := by
  cases b <;> simp [interval, intervalRow]

end SparseForm

open SparseForm

namespace SparseJet

variable (Y : SparseJet ι)

def vForm (k r : ℚ) : SparseForm ι :=
  const k - (2 * r) • Y.val + Y.d₃

def GForm (τ r : ℚ) : SparseForm ι :=
  const 1 - (τ * (1 + τ * r)) • Y.d₂

def CForm (τ w k r : ℚ) : SparseForm ι :=
  Y.GForm τ r - (1 + τ * r) • (cRat w • (Y.val - k • Y.d₂) + w • Y.d₁) -
    (τ * cRat w) • Y.vForm k r

@[simp] theorem eval_vForm (k r : ℚ) (X : ι → ℝ) :
    (Y.vForm k r).eval X = v k r (Y.eval X) := by
  simp [vForm, v, eval]

@[simp] theorem eval_GForm (τ r : ℚ) (X : ι → ℝ) :
    (Y.GForm τ r).eval X = G τ r (Y.eval X) := by
  simp [GForm, G, eval]

@[simp] theorem eval_CForm (τ w k r : ℚ) (X : ι → ℝ) :
    (Y.CForm τ w k r).eval X = C τ w k r (Y.eval X) := by
  simp [CForm, C, eval]

end SparseJet

namespace SlopeRow

def form (a : SlopeRow) (B : ℚ) (Y : SparseJet ι) : SparseForm ι :=
  match a with
  | .wBound b => interval (const (-B)) Y.d₁ (const B) b
  | .kBound b => interval (const (-B)) Y.d₂ (const B) b
  | .uBound b => interval (const (-B)) Y.d₃ (const B) b
  | .wNonpos => Y.d₁

@[simp] theorem eval_form (a : SlopeRow) (B : ℚ) (Y : SparseJet ι) (X : ι → ℝ) :
    (a.form B Y).eval X = a.eval B (Y.eval X) := by
  cases a <;> simp [form, eval, SparseJet.eval]

end SlopeRow

namespace ProgramRow

def form (row : ProgramRow l) (J : Cell l → RoundingIndex l) : ProgramForm l :=
  match row with
  | .price b => interval (const (3/2)) (priceForm l) (const (8/5)) b
  | .bound i b => interval (const (-4)) (nodeForm i) (const 4) b
  | .reverse i b =>
    interval (nodeForm i) (nodeForm (i.1, i.2.1.rev, i.2.2.rev)) (nodeForm i) b
  | .odd i b =>
    let y := (-1 : ℚ) • nodeForm (Fin.last l.nw, i)
    interval y (nodeForm (Fin.last l.nw, i.1.rev, i.2)) y b
  | .slope s a => a.form l.BRat s.forms
  | .label s =>
    const (-l.ρRat) - s.1.forms.GForm (testSignRat s.2) (roundingRat (J s.1.1))
  | .direction d =>
    let ((s, b), j) := d
    let w := (centerRat s.1).1
    let k := (centerRat s.1).2.1
    let r := roundingRat (J s.1)
    let q := directionRat j
    (l₁Rat q * xRat w) • s.forms.vForm k r +
      l₂Rat q • s.forms.CForm (testSignRat b) w k r - (xRat w • priceForm l + const l.ρRat)

@[simp] theorem eval_form (row : ProgramRow l) (R : Rounding l) (F : Nodal l) (V : ℝ) :
    (row.form R.index).eval (programPoint F V) = row.eval R F V := by
  have hr (i : Cell l) : (roundingRat (R.index i) : ℝ) = R.rhat i := R.cast_rhatRat i
  cases row <;> simp [form, eval, hr]

end ProgramRow

theorem feasible_iff_sparseRows (R : Rounding l) (F : Nodal l) (V : ℝ) :
    Feasible R F V ↔ ∀ row : ProgramRow l, (row.form R.index).eval (programPoint F V) ≤ 0 := by
  simp only [ProgramRow.eval_form, feasible_iff_rows]

theorem feasible_iff_sparseRows_at (R : Rounding l) (X : ProgramVar l → ℝ) :
    Feasible R (fun i => X (some i)) (X none) ↔
      ∀ row : ProgramRow l, (row.form R.index).eval X ≤ 0 := by
  rw [feasible_iff_sparseRows, programPoint_eta]

end DelaunayDirect.WeakPrice.Repair
