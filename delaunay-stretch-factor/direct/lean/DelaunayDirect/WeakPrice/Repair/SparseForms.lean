module

public import DelaunayDirect.WeakPrice.Repair.RationalGrid
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

structure SparseForm (ι : Type*) where
  constant : ℚ
  coeff : ι →₀ ℚ

namespace SparseForm

variable {ι : Type*}

def const (q : ℚ) : SparseForm ι := ⟨q, 0⟩
def var (i : ι) : SparseForm ι := ⟨0, Finsupp.single i 1⟩

instance : Add (SparseForm ι) :=
  ⟨fun f g => ⟨f.constant + g.constant, f.coeff + g.coeff⟩⟩

instance : Sub (SparseForm ι) :=
  ⟨fun f g => ⟨f.constant - g.constant, f.coeff - g.coeff⟩⟩

instance : SMul ℚ (SparseForm ι) :=
  ⟨fun q f => ⟨q * f.constant, q • f.coeff⟩⟩

def support (f : SparseForm ι) : Finset ι := f.coeff.support

section

variable {K : Type*} [Field K] [CharZero K]

def eval (f : SparseForm ι) (X : ι → K) : K :=
  f.constant + Finsupp.linearCombination ℚ X f.coeff

theorem eval_eq_sum (f : SparseForm ι) (X : ι → K) :
    f.eval X = f.constant + ∑ i ∈ f.support, (f.coeff i : K) * X i := by
  simp only [eval, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def, support]

@[simp] theorem eval_const (q : ℚ) (X : ι → K) : (const q).eval X = q := by
  simp [eval, const]

@[simp] theorem eval_var (i : ι) (X : ι → K) : (var i).eval X = X i := by
  simp [eval, var]

@[simp] theorem eval_add (f g : SparseForm ι) (X : ι → K) :
    (f + g).eval X = f.eval X + g.eval X := by
  change (↑(f.constant + g.constant) : K) + Finsupp.linearCombination ℚ X (f.coeff + g.coeff) = _
  rw [Rat.cast_add, map_add, add_add_add_comm]
  rfl

@[simp] theorem eval_sub (f g : SparseForm ι) (X : ι → K) :
    (f - g).eval X = f.eval X - g.eval X := by
  change (↑(f.constant - g.constant) : K) + Finsupp.linearCombination ℚ X (f.coeff - g.coeff) = _
  rw [Rat.cast_sub, map_sub, sub_add_sub_comm]
  rfl

@[simp] theorem eval_smul (q : ℚ) (f : SparseForm ι) (X : ι → K) :
    (q • f).eval X = (q : K) * f.eval X := by
  change (↑(q * f.constant) : K) + Finsupp.linearCombination ℚ X (q • f.coeff) = _
  rw [Rat.cast_mul, map_smul, Rat.smul_def, ← mul_add]
  rfl

end

@[simp] theorem support_const (q : ℚ) : (const q : SparseForm ι).support = ∅ := rfl

end SparseForm

abbrev ProgramVar (l : Level) := Option (Node l)
abbrev ProgramForm (l : Level) := SparseForm (ProgramVar l)

variable {l : Level}

def programPoint {K : Type*} (F : Node l → K) (V : K) : ProgramVar l → K
  | none => V
  | some i => F i

theorem programPoint_eta {K : Type*} (X : ProgramVar l → K) :
    programPoint (fun i => X (some i)) (X none) = X := by
  funext i
  cases i <;> rfl

def priceForm (l : Level) : ProgramForm l := .var none
def nodeForm (i : Node l) : ProgramForm l := .var (some i)

@[simp] theorem eval_priceForm (F : Nodal l) (V : ℝ) :
    (priceForm l).eval (programPoint F V) = V := by
  rw [priceForm, SparseForm.eval_var]
  rfl

@[simp] theorem eval_nodeForm (i : Node l) (F : Nodal l) (V : ℝ) :
    (nodeForm i).eval (programPoint F V) = F i := by
  rw [nodeForm, SparseForm.eval_var]
  rfl

def edgeForm (e : Bool → Node l) : ProgramForm l :=
  l.invHRat • (nodeForm (e true) - nodeForm (e false))

@[simp] theorem eval_edgeForm (e : Bool → Node l) (F : Nodal l) (V : ℝ) :
    (edgeForm e).eval (programPoint F V) = (F (e true) - F (e false)) / l.h := by
  rw [edgeForm, SparseForm.eval_smul, SparseForm.eval_sub, eval_nodeForm, eval_nodeForm,
    l.cast_invHRat_mul]

structure SparseJet (ι : Type*) where
  val : SparseForm ι
  d₁ : SparseForm ι
  d₂ : SparseForm ι
  d₃ : SparseForm ι

namespace SparseJet

variable {ι : Type*}

def eval (J : SparseJet ι) (X : ι → ℝ) : Jet :=
  ⟨J.val.eval X, J.d₁.eval X, J.d₂.eval X, J.d₃.eval X⟩

end SparseJet

namespace SampleIndex

def vertex (s : SampleIndex l) : Node l := cellVertex s.1 s.2.1

def wNode (s : SampleIndex l) (a : Bool) : Node l :=
  let (i, _, b, _, _) := s
  cellVertex i (a, b)

def kNode (s : SampleIndex l) (a : Bool) : Node l :=
  let (i, _, _, e, _) := s
  cellVertex i (e.1, a, e.2)

def uNode (s : SampleIndex l) (a : Bool) : Node l :=
  let (i, _, _, _, g) := s
  cellVertex i (g.1, g.2, a)

def forms (s : SampleIndex l) : SparseJet (ProgramVar l) :=
  ⟨nodeForm s.vertex, edgeForm s.wNode, edgeForm s.kNode, edgeForm s.uNode⟩

@[simp] theorem eval_forms (s : SampleIndex l) (F : Nodal l) (V : ℝ) :
    s.forms.eval (programPoint F V) = s.data F := by
  simp only [forms, SparseJet.eval, eval_nodeForm, eval_edgeForm]
  rfl

end SampleIndex

end DelaunayDirect.WeakPrice.Repair
