module

public import DelaunayDirect.WeakPrice.Repair.GridInterpolation
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {V : ℝ} {i : Cell l} {X : Triple}

theorem exists_mem_cellBox (hX : X ∈ l.programBox) : ∃ i : Cell l, X ∈ cellBox i := by
  obtain ⟨i, hi⟩ := l.exists_mem_gridInterval l.nw_pos
    (a := l.s) (y := X.1) (by rw [l.gridCoord_last_w]; exact hX.1)
  obtain ⟨j, hj⟩ := l.exists_mem_gridInterval l.nk_pos
    (a := -1) (y := X.2.1) (by rw [l.gridCoord_last_k]; exact hX.2.1)
  obtain ⟨k, hk⟩ := l.exists_mem_gridInterval l.nu_pos
    (a := -l.T) (y := X.2.2) (by rw [l.gridCoord_last_u]; exact hX.2.2)
  exact ⟨(i, j, k), hi, hj, hk⟩

def trilinear (F : Nodal l) : Reading := fun W k U =>
  l.gridInterp l.s W fun i =>
  l.gridInterp (-1) k fun j =>
  l.gridInterp (-l.T) U fun m => F (i, j, m)

theorem Feasible.trilinear_reverse (hF : Feasible R F V) (W k U : ℝ) :
    trilinear F W (-k) (-U) = trilinear F W k U := by
  have hk : (l.nk : ℝ) * l.h = 2 * 1 := by rw [l.nk_mul_h, mul_one]
  simp only [trilinear, l.gridInterp_reflect hk, l.gridInterp_reflect l.nu_mul_h, hF.reverse]

theorem Feasible.trilinear_odd (hF : Feasible R F V) (k U : ℝ) :
    trilinear F 1 (-k) U = -trilinear F 1 k U := by
  have hk : (l.nk : ℝ) * l.h = 2 * 1 := by rw [l.nk_mul_h, mul_one]
  rw [← l.gridCoord_last_w]
  simp only [trilinear, l.gridInterp_node, l.gridInterp_reflect hk, hF.odd, l.gridInterp_neg]

def cellP (F : Nodal l) (i : Cell l) : Reading := fun W k U =>
  l.gridBlend l.s i.1 W fun p =>
  l.gridBlend (-1) i.2.1 k fun q =>
  l.gridBlend (-l.T) i.2.2 U fun r => F (cellVertex i (p, q, r))

theorem trilinear_eq_cellP (F : Nodal l) (hX : X ∈ cellBox i) :
    onTriple (trilinear F) X = onTriple (cellP F i) X := by
  simp only [onTriple, trilinear, l.gridInterp_eq_gridBlend hX.1,
    l.gridInterp_eq_gridBlend hX.2.1, l.gridInterp_eq_gridBlend hX.2.2]
  rfl

theorem contDiff_cellP (F : Nodal l) (i : Cell l) :
    ContDiff ℝ ∞ (onTriple (cellP F i)) := by
  unfold onTriple cellP Level.gridBlend Level.gridParam
  fun_prop

def wSlope (F : Nodal l) (i : Cell l) (b : Bool × Bool) :=
  (F (cellVertex i (true, b)) - F (cellVertex i (false, b))) / l.h

def kSlope (F : Nodal l) (i : Cell l) (e : Bool × Bool) :=
  (F (cellVertex i (e.1, true, e.2)) - F (cellVertex i (e.1, false, e.2))) / l.h

def uSlope (F : Nodal l) (i : Cell l) (g : Bool × Bool) :=
  (F (cellVertex i (g.1, g.2, true)) - F (cellVertex i (g.1, g.2, false))) / l.h

def cellJet (F : Nodal l) (i : Cell l) (X : Triple) : Jet :=
  ⟨onTriple (cellP F i) X,
   l.gridBlend (-1) i.2.1 X.2.1 fun q =>
     l.gridBlend (-l.T) i.2.2 X.2.2 fun r => wSlope F i (q, r),
   l.gridBlend l.s i.1 X.1 fun p =>
     l.gridBlend (-l.T) i.2.2 X.2.2 fun r => kSlope F i (p, r),
   l.gridBlend l.s i.1 X.1 fun p =>
     l.gridBlend (-1) i.2.1 X.2.1 fun q => uSlope F i (p, q)⟩

theorem hasJet_cellP (F : Nodal l) (i : Cell l) (X : Triple) :
    HasJet (cellP F i) X.1 X.2.1 X.2.2 (cellJet F i X) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold cellP
    refine (l.hasDerivAt_gridBlend _ _ _ _).congr_deriv ?_
    simp only [l.gridBlend_slope]
    rfl
  · simp only [cellP, cellJet]
    apply l.hasDerivAt_gridBlend_entries
    intro p
    refine (l.hasDerivAt_gridBlend _ _ _ _).congr_deriv ?_
    rw [l.gridBlend_slope]
    rfl
  · simp only [cellJet]
    apply l.hasDerivAt_gridBlend_entries
    intro p
    apply l.hasDerivAt_gridBlend_entries
    exact fun _ => l.hasDerivAt_gridBlend _ _ _ _

theorem cellP_mem_convexHull (F : Nodal l) (hX : X ∈ cellBox i) :
    onTriple (cellP F i) X ∈ convexHull ℝ (range (fun a => F (cellVertex i a))) := by
  unfold onTriple cellP
  apply l.gridBlend_mem hX.1 (convex_convexHull _ _)
  intro p
  apply l.gridBlend_mem hX.2.1 (convex_convexHull _ _)
  intro q
  apply l.gridBlend_mem hX.2.2 (convex_convexHull _ _)
  exact fun r => subset_convexHull ℝ _ ⟨(p, q, r), rfl⟩

private theorem blend_pair_mem_convexHull {m n : ℕ} {j : Fin m} {k : Fin n} {a b y z : ℝ}
    (hy : y ∈ l.gridInterval a j) (hz : z ∈ l.gridInterval b k) (g : Bool × Bool → ℝ) :
    (l.gridBlend a j y fun p => l.gridBlend b k z fun q => g (p, q)) ∈
      convexHull ℝ (range g) := by
  apply l.gridBlend_mem hy (convex_convexHull _ _)
  intro p
  apply l.gridBlend_mem hz (convex_convexHull _ _)
  exact fun q => subset_convexHull ℝ _ ⟨(p, q), rfl⟩

def cellSamples (F : Nodal l) (i : Cell l) : Set (ℝ × Triple) :=
  {Y | ∃ a b e g, (sample F i a b e g).entries = Y}

theorem cellJet_mem_convexHull (F : Nodal l) (hX : X ∈ cellBox i) :
    (cellJet F i X).entries ∈ convexHull ℝ (cellSamples F i) := by
  have hw := blend_pair_mem_convexHull hX.2.1 hX.2.2 (wSlope F i)
  have hk := blend_pair_mem_convexHull hX.1 hX.2.2 (kSlope F i)
  have hu := blend_pair_mem_convexHull hX.1 hX.2.1 (uSlope F i)
  refine convexHull_mono ?_ (mk_mem_convexHull_prod (cellP_mem_convexHull F hX)
    (mk_mem_convexHull_prod hw (mk_mem_convexHull_prod hk hu)))
  rintro ⟨_, _, _, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨e, rfl⟩, ⟨g, rfl⟩⟩
  exact ⟨a, b, e, g, rfl⟩

theorem cellJet_mem_of_convex (F : Nodal l) (hX : X ∈ cellBox i) {s : Set (ℝ × Triple)}
    (hs : Convex ℝ s) (h : ∀ a b e g, (sample F i a b e g).entries ∈ s) :
    (cellJet F i X).entries ∈ s := by
  refine convexHull_min ?_ hs (cellJet_mem_convexHull F hX)
  rintro _ ⟨a, b, e, g, rfl⟩
  exact h a b e g

theorem Feasible.cellJet_bounds (hF : Feasible R F V) (hX : X ∈ cellBox i) :
    let Y := cellJet F i X
    |Y.val| ≤ 4 ∧ |Y.d₁| ≤ l.B ∧ Y.d₁ ≤ 0 ∧ |Y.d₂| ≤ l.B ∧ |Y.d₃| ≤ l.B := by
  have hs : Convex ℝ (Icc (-4 : ℝ) 4 ×ˢ Icc (-l.B) 0 ×ˢ Icc (-l.B) l.B ×ˢ Icc (-l.B) l.B) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hb := cellJet_mem_of_convex F hX hs (by
    intro a b e g
    obtain ⟨hw, hn, hk, hu, _⟩ := hF.tests i a b e g
    exact ⟨abs_le.mp (hF.bound (cellVertex i a)), ⟨(abs_le.mp hw).1, hn⟩, abs_le.mp hk, abs_le.mp hu⟩)
  exact ⟨abs_le.mpr hb.1, abs_le.mpr ⟨hb.2.1.1, hb.2.1.2.trans l.B_pos.le⟩, hb.2.1.2,
    abs_le.mpr hb.2.2.1, abs_le.mpr hb.2.2.2⟩

theorem Feasible.abs_trilinear_le (hF : Feasible R F V) (hX : X ∈ l.programBox) :
    |onTriple (trilinear F) X| ≤ 4 := by
  obtain ⟨i, hi⟩ := exists_mem_cellBox hX
  rw [trilinear_eq_cellP F hi]
  exact (hF.cellJet_bounds hi).1

theorem Feasible.cellJet_size_le (hF : Feasible R F V) (hX : X ∈ cellBox i) :
    (cellJet F i X).size ≤ l.B := by
  obtain ⟨hv, hw, _, hk, hu⟩ := hF.cellJet_bounds hX
  have hB : 4 ≤ l.B := by linarith only [l.twenty_lt_half_B]
  exact Jet.size_le_iff.mpr ⟨le_trans (by norm_num) hB, hv.trans hB, hw, hk, hu⟩

theorem Feasible.cellJet_rows (hF : Feasible R F V) (hX : X ∈ cellBox i)
    {τ q : ℝ} (hτ : IsSign τ) (hq : Direction l q) :
    extendedRows τ V (l₁ q) (l₂ q) (center i).1 (center i).2.1 (R.rhat i) (cellJet F i X) ≤
      (l.ρ, l.ρ) := by
  obtain ⟨L, c₀, hL⟩ := extendedRows_affine τ V (l₁ q) (l₂ q) (center i).1 (center i).2.1 (R.rhat i)
  rw [hL, ← le_sub_iff_add_le]
  refine cellJet_mem_of_convex F hX (convex_halfSpace_le L.isLinear ((l.ρ, l.ρ) - c₀)) ?_
  intro a b e g
  change L (sample F i a b e g).entries ≤ (l.ρ, l.ρ) - c₀
  rw [le_sub_iff_add_le, ← hL]
  have hs := (hF.tests i a b e g).2.2.2.2 τ hτ
  exact (extendedRows_le_iff (center_mem_programBox i).1.2).mpr ⟨hs.1, hs.2 q hq⟩

end DelaunayDirect.WeakPrice.Repair
