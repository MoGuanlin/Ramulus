module

public import DelaunayDirect.UpperDirect.TerminalUnitTriangle
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory

variable {α ψ b c γ φ x y P : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}

structure UnitLabelBounds (α ψ b c : ℝ) : Prop where
  pos : 0 < α
  lt : α < ψ
  lt_pi : ψ < π
  ab : |b| ≤ sin α
  bc : |c - b| ≤ sin (ψ - α)
  ac : |c| ≤ sin ψ

def unitLabelExtension (α ψ b c : ℝ) (Z : ℂ) : ℝ :=
  min (dist Z 0) (min (b + dist Z (unitVertex α)) (c + dist Z (unitVertex ψ)))

def unitLabel (α ψ b c φ : ℝ) : ℝ := unitLabelExtension α ψ b c (unitVertex φ)

theorem lipschitzWith_unitLabelExtension (α ψ b c : ℝ) :
    LipschitzWith 1 (unitLabelExtension α ψ b c) := by
  have h (a : ℝ) (V : ℂ) : LipschitzWith 1 (fun Z => a + dist Z V) := by
    simpa only [zero_add] using (LipschitzWith.const a).add (LipschitzWith.dist_left V)
  simpa only [max_self] using!
    (LipschitzWith.dist_left (0 : ℂ)).min ((h b (unitVertex α)).min (h c (unitVertex ψ)))

theorem lipschitzWith_unitVertex : LipschitzWith 1 unitVertex := by
  refine LipschitzWith.mk_one fun u v => ?_
  rw [dist_unitVertex, Real.dist_eq, abs_sub_comm]
  exact abs_sin_le_abs

theorem abs_unitLabel_sub_le (α ψ b c u v : ℝ) :
    |unitLabel α ψ b c u - unitLabel α ψ b c v| ≤ |sin (v - u)| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_unitVertex, unitLabel] using
    (lipschitzWith_unitLabelExtension α ψ b c).dist_le_mul (unitVertex u) (unitVertex v)

theorem lipschitzWith_unitLabel (α ψ b c : ℝ) :
    LipschitzWith 1 (unitLabel α ψ b c) := by
  simpa only [one_mul] using!
    (lipschitzWith_unitLabelExtension α ψ b c).comp lipschitzWith_unitVertex

theorem ae_hasDerivAt_unitLabel (α ψ b c : ℝ) :
    ∀ᵐ φ, HasDerivAt (unitLabel α ψ b c) (deriv (unitLabel α ψ b c) φ) φ ∧
      |deriv (unitLabel α ψ b c) φ| ≤ 1 := by
  have h := lipschitzWith_unitLabel α ψ b c
  filter_upwards [h.ae_differentiableAt_real] with φ hd
  exact ⟨hd.hasDerivAt, by simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    hd.hasDerivAt.le_of_lipschitz h⟩

namespace UnitLabelBounds

variable (hl : UnitLabelBounds α ψ b c)
include hl

theorem vertices :
    unitLabel α ψ b c 0 = 0 ∧ unitLabel α ψ b c α = b ∧ unitLabel α ψ b c ψ = c := by
  obtain ⟨hab, hbc, hac⟩ := unitTriangle_sides hl.pos hl.lt hl.lt_pi
  have hb := abs_le.mp hl.ab
  have hc := abs_le.mp hl.ac
  have hcb := abs_sub_le_iff.mp hl.bc
  simp only [unitLabel, unitLabelExtension, unitVertex_zero, dist_self, add_zero,
    dist_comm (unitVertex α) 0, dist_comm (unitVertex ψ) 0,
    dist_comm (unitVertex ψ) (unitVertex α), hab, hbc, hac]
  refine ⟨min_eq_left (le_min (neg_le_iff_add_nonneg.mp hb.1)
    (neg_le_iff_add_nonneg.mp hc.1)), ?_, ?_⟩
  · rw [min_eq_left (sub_le_iff_le_add'.mp hcb.2), min_eq_right hb.2]
  · rw [min_eq_right (sub_le_iff_le_add'.mp hcb.1), min_eq_right hc.2]

theorem abs_unitLabel_le (hφ : φ ∈ Icc 0 π) : |unitLabel α ψ b c φ| ≤ sin φ := by
  simpa only [hl.vertices.1, zero_sub, abs_neg, sub_zero,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)] using
    abs_unitLabel_sub_le α ψ b c 0 φ

end UnitLabelBounds

def unitSlope (g : ℝ → ℝ) (γ φ : ℝ) : ℝ := γ * g φ / sin φ

theorem UnitLabelBounds.abs_unitSlope_le (hl : UnitLabelBounds α ψ b c)
    (hγ : 0 ≤ γ) (hφ : φ ∈ Icc α ψ) :
    |unitSlope (unitLabel α ψ b c) γ φ| ≤ γ := by
  have hi := Icc_subset_Ioo hl.pos hl.lt_pi hφ
  have hs := sin_pos_of_pos_of_lt_pi hi.1 hi.2
  rw [unitSlope, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (hl.abs_unitLabel_le (Ioo_subset_Icc_self hi)) hγ

theorem UnitLabelBounds.mapsTo_unitSlope (hl : UnitLabelBounds α ψ b c)
    (hγ : γ ∈ Ioo 0 1) :
    MapsTo (unitSlope (unitLabel α ψ b c) γ) (Icc α ψ) (Ioo (-1) 1) :=
  fun _ hφ => abs_lt.mp ((hl.abs_unitSlope_le hγ.1.le hφ).trans_lt hγ.2)

theorem UnitLabelBounds.lipschitzOnWith_unitSlope (hl : UnitLabelBounds α ψ b c)
    (hγ : 0 ≤ γ) :
    LipschitzOnWith (Real.toNNReal (2 * γ / min (sin α) (sin ψ)))
      (unitSlope (unitLabel α ψ b c) γ) (Icc α ψ) := by
  let k := unitSlope (unitLabel α ψ b c) γ
  have hm := lt_min (sin_pos_of_pos_of_lt_pi hl.pos (hl.lt.trans hl.lt_pi))
    (sin_pos_of_pos_of_lt_pi (hl.pos.trans hl.lt) hl.lt_pi)
  have hs {u : ℝ} (hu : u ∈ Icc α ψ) : min (sin α) (sin ψ) ≤ sin u :=
    strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
      ⟨hl.pos.le, (hl.lt.trans hl.lt_pi).le⟩ ⟨(hl.pos.trans hl.lt).le, hl.lt_pi.le⟩ hu
  have he {u : ℝ} (hu : u ∈ Icc α ψ) : k u * sin u = γ * unitLabel α ψ b c u :=
    div_mul_cancel₀ _ (hm.trans_le (hs hu)).ne'
  refine LipschitzOnWith.of_dist_le' fun u hu v hv => ?_
  have hg : |unitLabel α ψ b c u - unitLabel α ψ b c v| ≤ |u - v| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_unitLabel α ψ b c).dist_le_mul u v
  rw [Real.dist_eq, Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hm]
  calc
    _ ≤ |k u - k v| * sin u := mul_le_mul_of_nonneg_left (hs hu) (abs_nonneg _)
    _ = |γ * (unitLabel α ψ b c u - unitLabel α ψ b c v) + k v * (sin v - sin u)| := by
      rw [mul_sub γ, ← he hu, ← he hv, mul_sub, sub_add_sub_cancel, ← sub_mul,
        abs_mul, abs_of_pos (hm.trans_le (hs hu))]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hγ, two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hg hγ)
        (mul_le_mul (hl.abs_unitSlope_le hγ hv)
          ((abs_sin_sub_sin_le v u).trans_eq (abs_sub_comm v u)) (abs_nonneg _) hγ)

theorem hasDerivAt_unitSlope {d : ℝ} (hg : HasDerivAt g d φ) (hφ : φ ∈ Ioo 0 π) (γ : ℝ) :
    HasDerivAt (unitSlope g γ) ((γ * d - cos φ * unitSlope g γ φ) / sin φ) φ := by
  have hs := (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  refine ((hg.const_mul γ).fun_div (hasDerivAt_sin φ) hs).congr_deriv ?_
  unfold unitSlope
  field_simp

def unitField (f : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (γ φ ρ : ℝ) : ℝ :=
  sin φ * f (readingParam φ) (unitSlope g γ φ) (ρ / sin φ)

theorem norm_smul_unitVertex (hφ : φ ∈ Icc 0 π) (hx : 0 ≤ x) :
    ‖x • unitVertex φ‖ = x * sin φ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx, ← dist_zero_left, dist_zero_unitVertex hφ]

theorem unitField_mark (hφ : φ ∈ Ioo 0 π) (hg : g φ = b) (hx : 0 ≤ x) (γ : ℝ) :
    unitField f g γ φ ‖x • unitVertex φ‖ = readSide f (sin φ) 0 (γ * b) φ x := by
  rw [unitField, norm_smul_unitVertex (Ioo_subset_Icc_self hφ) hx,
    mul_div_cancel_right₀ _ (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne', unitSlope, hg,
    readSide, ofNormalized, sub_zero, zero_add]

theorem UnitLabelBounds.unitField_marks (hl : UnitLabelBounds α ψ b c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (γ : ℝ) :
    unitField f (unitLabel α ψ b c) γ α ‖x • unitVertex α‖ =
        readSide f (sin α) 0 (γ * b) α x ∧
      unitField f (unitLabel α ψ b c) γ ψ ‖y • unitVertex ψ‖ =
        readSide f (sin ψ) 0 (γ * c) ψ y :=
  ⟨unitField_mark ⟨hl.pos, hl.lt.trans hl.lt_pi⟩ hl.vertices.2.1 hx γ,
    unitField_mark ⟨hl.pos.trans hl.lt, hl.lt_pi⟩ hl.vertices.2.2 hy γ⟩

def UnitTransitComparison (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃α ψ b c : ℝ⦄, UnitLabelBounds α ψ b c →
    ∀ ⦃γ x y : ℝ⦄, γ ∈ Ioo 0 1 → x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      unitField f (unitLabel α ψ b c) γ ψ ‖y • unitVertex ψ‖ -
        unitField f (unitLabel α ψ b c) γ α ‖x • unitVertex α‖ ≤
          P * dist (y • unitVertex ψ) (x • unitVertex α)

theorem UnitTriangleComparison.transit (hc : UnitTriangleComparison P f) :
    UnitTransitComparison P f := by
  intro α ψ b c hl γ x y hγ hx hy
  obtain ⟨hin, hout⟩ := hl.unitField_marks (f := f) hx.1.le hy.1.le γ
  have hab := sin_pos_of_pos_of_lt_pi hl.pos (hl.lt.trans hl.lt_pi)
  have hbc := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl.lt) ((sub_lt_self _ hl.pos).trans hl.lt_pi)
  have hac := sin_pos_of_pos_of_lt_pi (hl.pos.trans hl.lt) hl.lt_pi
  rw [hout, hin]
  simp only [readSide, ofNormalized, sub_zero, zero_add]
  refine hc hl.pos hl.lt hl.lt_pi (abs_scaled_label_lt hab hl.ab hγ) ?_
    (abs_scaled_label_lt hac hl.ac hγ) hx hy
  rw [← mul_sub]
  exact abs_scaled_label_lt hbc hl.bc hγ

theorem UnitTransitComparison.unitTriangle (ht : UnitTransitComparison P f)
    (hf : ReadingLocallyLipschitz f) : UnitTriangleComparison P f := by
  intro α ψ ha h hp b c hb hbc hc x y hx hy
  have hl : UnitLabelBounds α ψ b c := ⟨ha, h, hp, hb.le, hbc.le, hc.le⟩
  have cont {φ a z : ℝ} (hφ : φ ∈ Ioo 0 π) (ha : |a| ≤ sin φ) (hz : z ∈ Ioo 0 1) :
      ContinuousOn (fun γ => readSide f (sin φ) 0 (γ * a) φ z) (Icc 0 1) :=
    (hf.continuousOn_scaled_readSide (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) ha hφ).comp
      (Continuous.prodMk_left z).continuousOn (fun _ hγ => ⟨hγ, Ioo_subset_Icc_self hz⟩)
  let F := fun γ => readSide f (sin ψ) 0 (γ * c) ψ y - readSide f (sin α) 0 (γ * b) α x
  have hF : ContinuousOn F (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact (cont ⟨ha.trans h, hp⟩ hc.le hy).sub (cont ⟨ha, h.trans hp⟩ hb.le hx)
  have hle : ∀ γ ∈ Ioo 0 1, F γ ≤ P * dist (y • unitVertex ψ) (x • unitVertex α) := by
    intro γ hγ
    obtain ⟨hin, hout⟩ := hl.unitField_marks (f := f) hx.1.le hy.1.le γ
    simpa only [hin, hout, F] using ht hl hγ hx hy
  have h₁ : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  simpa only [F, one_mul, readSide, ofNormalized, sub_zero, zero_add] using
    le_on_closure hle hF continuousOn_const h₁

theorem ReadingLocallyLipschitz.triangleComparison_iff_unitTransit (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ UnitTransitComparison P f :=
  hf.triangleComparison_iff_unit.trans
    ⟨UnitTriangleComparison.transit, fun ht => ht.unitTriangle hf⟩

end DelaunayDirect.TerminalRefinement
