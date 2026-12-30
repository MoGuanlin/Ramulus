module

public import DelaunayDirect.NumericInterface.UpperWallCapContactGrid
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set AffineMap

namespace ODERootData

variable (R : ODERootData) {x₀ y₀ x y r a b c d : ℝ}

def wallCapDomain : Set (ℝ × ℝ) :=
  {z | R.wallCapPhase z.1 ∈ Icc (-R.D) R.p ∧ R.wallCapPhase z.2 ∈ Icc (-R.D) R.p ∧
    -R.wallCapPhase z.1 - R.wallCapPhase z.2 ∈ Ioc 0 1.1}

theorem mem_wallCapDomain :
    (x, y) ∈ R.wallCapDomain ↔ R.wallCapPhase x ∈ Icc (-R.D) R.p ∧
      R.wallCapPhase y ∈ Icc (-R.D) R.p ∧ -R.wallCapPhase x - R.wallCapPhase y ∈ Ioc 0 1.1 :=
  Iff.rfl

theorem normalize_mem_wallCapDomain {θ ξ : ℝ} (hθ : θ ∈ Icc (-R.D) R.p)
    (hξ : ξ ∈ Icc (-R.D) R.p) (hL : -θ - ξ ∈ Ioc 0 1.1) :
    ((θ + 3 / 4) / (R.p + 3 / 4), (ξ + 3 / 4) / (R.p + 3 / 4)) ∈ R.wallCapDomain := by
  rw [R.mem_wallCapDomain, R.wallCapPhase_normalize, R.wallCapPhase_normalize]
  exact ⟨hθ, hξ, hL⟩

theorem wallCapDomain_subset_unit : R.wallCapDomain ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  have hu {z : ℝ} (hz : R.wallCapPhase z ∈ Icc (-R.D) R.p) : z ∈ Icc 0 1 := by
    apply R.strictMono_wallCapPhase.injective.mem_set_image.mp
    rw [R.wallCapPhase_image_unit]
    exact R.trace_subset_capWindow hz
  exact fun _ h => ⟨hu h.1, hu h.2.1⟩

theorem wallCapPhase_lineMap (x₀ x r : ℝ) :
    R.wallCapPhase (lineMap x₀ x r) = lineMap (R.wallCapPhase x₀) (R.wallCapPhase x) r := by
  simp only [wallCapPhase, lineMap_apply_ring]
  ring

theorem convex_wallCapDomain : Convex ℝ R.wallCapDomain := by
  rw [convex_iff_segment_subset]
  rintro ⟨x₀, y₀⟩ h₀ ⟨x, y⟩ h
  rw [segment_eq_image_lineMap]
  rintro _ ⟨r, hr, rfl⟩
  change (lineMap x₀ x r, lineMap y₀ y r) ∈ R.wallCapDomain
  rw [R.mem_wallCapDomain, R.wallCapPhase_lineMap, R.wallCapPhase_lineMap]
  refine ⟨(convex_Icc _ _).lineMap_mem h₀.1 h.1 hr,
    (convex_Icc _ _).lineMap_mem h₀.2.1 h.2.1 hr, ?_⟩
  have span (u v s t : ℝ) :
      -lineMap u s r - lineMap v t r = lineMap (-u - v) (-s - t) r := by
    simp only [lineMap_apply_ring]
    ring
  rw [span]
  exact (convex_Ioc _ _).lineMap_mem h₀.2.2 h.2.2 hr

def wallCapBox (a b c d : ℝ) : Set (ℝ × ℝ) :=
  (Icc a b ×ˢ Icc c d) ∩ R.wallCapDomain

theorem wallCapBox_unit : R.wallCapBox 0 1 0 1 = R.wallCapDomain :=
  inter_eq_self_of_subset_right R.wallCapDomain_subset_unit

theorem convex_wallCapBox (a b c d : ℝ) : Convex ℝ (R.wallCapBox a b c d) :=
  ((convex_Icc _ _).prod (convex_Icc _ _)).inter R.convex_wallCapDomain

theorem hasDerivAt_wallCapNormalized_lineMap (h₀ : (x₀, y₀) ∈ R.wallCapDomain)
    (h : (x, y) ∈ R.wallCapDomain) (hr : r ∈ Icc 0 1) :
    HasDerivAt (fun t => R.wallCapNormalized (lineMap x₀ x t) (lineMap y₀ y t))
      (R.wallCapX (lineMap x₀ x r) (lineMap y₀ y r) * (x - x₀) +
        R.wallCapY (lineMap x₀ x r) (lineMap y₀ y r) * (y - y₀)) r := by
  have hz := R.convex_wallCapDomain.lineMap_mem h₀ h hr
  exact R.hasDerivAt_wallCapNormalized hasDerivAt_lineMap hasDerivAt_lineMap
    hz.1 hz.2.1 hz.2.2

theorem exists_wallCapNormalized_eq (h₀ : (x₀, y₀) ∈ R.wallCapDomain)
    (h : (x, y) ∈ R.wallCapDomain) :
    ∃ z ∈ openSegment ℝ (x₀, y₀) (x, y),
      R.wallCapNormalized x y - R.wallCapNormalized x₀ y₀ =
        R.wallCapX z.1 z.2 * (x - x₀) + R.wallCapY z.1 z.2 * (y - y₀) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 1) := R.hasDerivAt_wallCapNormalized_lineMap h₀ h hr
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope
    (fun t => R.wallCapNormalized (lineMap x₀ x t) (lineMap y₀ y t)) _ zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨(lineMap x₀ x r, lineMap y₀ y r), lineMap_mem_openSegment ℝ (x₀, y₀) (x, y) hr, ?_⟩
  simpa only [lineMap_apply_zero, lineMap_apply_one, sub_zero, div_one] using he.symm

theorem exists_wallCapNormalized_eq_in_box (h₀ : (x₀, y₀) ∈ R.wallCapBox a b c d)
    (h : (x, y) ∈ R.wallCapBox a b c d) :
    ∃ u v, (u, v) ∈ R.wallCapBox a b c d ∧
      R.wallCapNormalized x y - R.wallCapNormalized x₀ y₀ =
        R.wallCapX u v * (x - x₀) + R.wallCapY u v * (y - y₀) := by
  obtain ⟨⟨u, v⟩, hz, he⟩ := R.exists_wallCapNormalized_eq h₀.2 h.2
  exact ⟨u, v, (R.convex_wallCapBox a b c d).openSegment_subset h₀ h hz, he⟩

theorem wallCapBox_center_mem (hab : a ≤ b) (hcd : c ≤ d)
    (hc : ((a + b) / 2, (c + d) / 2) ∈ R.wallCapDomain) :
    ((a + b) / 2, (c + d) / 2) ∈ R.wallCapBox a b c d := by
  have mid {l u : ℝ} (hle : l ≤ u) : (l + u) / 2 ∈ Icc l u := by
    constructor <;> linarith only [hle]
  exact ⟨⟨mid hab, mid hcd⟩, hc⟩

variable {B Mx My δx δy : ℝ}
  (hgrad : ∀ u v, (u, v) ∈ R.wallCapBox a b c d →
    |R.wallCapX u v| ≤ Mx ∧ |R.wallCapY u v| ≤ My)
include hgrad

theorem abs_wallCapNormalized_sub_le (h₀ : (x₀, y₀) ∈ R.wallCapBox a b c d)
    (h : (x, y) ∈ R.wallCapBox a b c d) (hx : |x - x₀| ≤ δx) (hy : |y - y₀| ≤ δy) :
    |R.wallCapNormalized x y - R.wallCapNormalized x₀ y₀| ≤ Mx * δx + My * δy := by
  obtain ⟨u, v, hz, he⟩ := R.exists_wallCapNormalized_eq_in_box h₀ h
  obtain ⟨hX, hY⟩ := hgrad u v hz
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hX hx (abs_nonneg _) ((abs_nonneg _).trans hX))
    (mul_le_mul hY hy (abs_nonneg _) ((abs_nonneg _).trans hY))

theorem wallCapNormalized_neg_of_gradient (h₀ : (x₀, y₀) ∈ R.wallCapBox a b c d)
    (h : (x, y) ∈ R.wallCapBox a b c d) (hval : R.wallCapNormalized x₀ y₀ ≤ B)
    (hx : |x - x₀| ≤ δx) (hy : |y - y₀| ≤ δy) (hneg : B + Mx * δx + My * δy < 0) :
    R.wallCapNormalized x y < 0 := by
  have hb := R.abs_wallCapNormalized_sub_le hgrad h₀ h hx hy
  linarith only [hval, (abs_le.mp hb).2, hneg]

theorem wallCapNormalized_neg_of_box (h₀ : (x₀, y₀) ∈ R.wallCapBox a b c d)
    (hval : R.wallCapNormalized x₀ y₀ ≤ B)
    (hx : x₀ - a ≤ δx ∧ b - x₀ ≤ δx) (hy : y₀ - c ≤ δy ∧ d - y₀ ≤ δy)
    (hneg : B + Mx * δx + My * δy < 0) (h : (x, y) ∈ R.wallCapBox a b c d) :
    R.wallCapNormalized x y < 0 := by
  have bound {l u z z₀ δ : ℝ} (hz : z ∈ Icc l u) (hd : z₀ - l ≤ δ ∧ u - z₀ ≤ δ) :
      |z - z₀| ≤ δ :=
    abs_sub_le_iff.mpr ⟨(sub_le_sub hz.2 le_rfl).trans hd.2, (sub_le_sub le_rfl hz.1).trans hd.1⟩
  exact R.wallCapNormalized_neg_of_gradient hgrad h₀ h hval (bound h.1.1 hx) (bound h.1.2 hy) hneg

theorem wallCapNormalized_neg_of_center
    (hc : ((a + b) / 2, (c + d) / 2) ∈ R.wallCapDomain)
    (hval : R.wallCapNormalized ((a + b) / 2) ((c + d) / 2) ≤ B)
    (hneg : B + Mx * ((b - a) / 2) + My * ((d - c) / 2) < 0)
    (h : (x, y) ∈ R.wallCapBox a b c d) : R.wallCapNormalized x y < 0 := by
  have h₀ := R.wallCapBox_center_mem (h.1.1.1.trans h.1.1.2) (h.1.2.1.trans h.1.2.2) hc
  refine R.wallCapNormalized_neg_of_box hgrad h₀ hval ?_ ?_ hneg h <;>
    constructor <;> apply le_of_eq <;> ring

end ODERootData

end DelaunayDirect
