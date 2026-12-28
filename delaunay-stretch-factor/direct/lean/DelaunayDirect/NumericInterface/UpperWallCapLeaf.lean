module

public import DelaunayDirect.NumericInterface.UpperWallCapHessian
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set WallSpan

namespace WallCap

def valueGradient (U scale θ ξ : ℝ) (P Q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (fθ, fpθ, _) := P
  let (fξ, fpξ, _) := Q
  let L := -θ - ξ
  let S := sin (b L)
  let T := sin (e L)
  let j := fθ - 1 - U * sin θ
  let g := fξ + 1 + U * sin ξ
  let w := sinBSlope L * j - sinESlope L * g
  (T * g - S * j, scale * (w - S * (fpθ - U * cos θ)),
    scale * (w + T * (fpξ + U * cos ξ)))

end WallCap

open WallCap

namespace ODERootData

variable (R : ODERootData) {a b c d x y x₀ y₀ B Mx My δx δy : ℝ}

def wallCapJetEval (x y : ℝ) : ℝ × ℝ × ℝ :=
  let θ := R.wallCapPhase x
  let ξ := R.wallCapPhase y
  valueGradient R.U_star (R.p + 3 / 4) θ ξ
    (jet R.U_star θ (R.sigma θ)) (jet R.U_star ξ (R.sigma ξ))

theorem wallCapJetEval_value (hz : (x, y) ∈ R.wallCapDomain) :
    (R.wallCapJetEval x y).1 = R.wallCapNormalized x y := by
  rw [wallCapNormalized, R.wallCap_eq_trace hz.2.2 rfl]
  simp only [wallCapJetEval, R.wallCap_jet, valueGradient, g, j]

theorem wallCapJetEval_gradient (x y : ℝ) :
    (R.wallCapJetEval x y).2 = (R.wallCapX x y, R.wallCapY x y) := by
  simp only [wallCapJetEval, R.wallCap_jet, valueGradient, wallCapX, wallCapY,
    wallCapTheta, wallCapXi, wallCapSpanSlope, neg_sub, g, j, gSlope, jSlope]

def wallCapJetGradientBound (a b c d Mx My : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ R.wallCapBox a b c d →
    |(R.wallCapJetEval x y).2.1| ≤ Mx ∧ |(R.wallCapJetEval x y).2.2| ≤ My

theorem wallCapJetGradientBound_iff :
    R.wallCapJetGradientBound a b c d Mx My ↔ R.wallCapGradientBound a b c d Mx My := by
  simp only [wallCapJetGradientBound, R.wallCapJetEval_gradient, wallCapGradientBound]

theorem wallCapLeafTest_direct_iff :
    R.wallCapLeafTest (a, b, c, d, .direct B) ↔
      (∀ x y, (x, y) ∈ R.wallCapBox a b c d → (R.wallCapJetEval x y).1 ≤ B) ∧ B < 0 := by
  rw [wallCapLeafTest]
  refine and_congr_left' (forall_congr' fun x => forall_congr' fun y => forall_congr' fun h => ?_)
  rw [R.wallCapJetEval_value h.2]

theorem wallCapLeafTest_center_iff :
    R.wallCapLeafTest (a, b, c, d, .center B Mx My) ↔
      R.wallCapJetGradientBound a b c d Mx My ∧ ((a + b) / 2, (c + d) / 2) ∈ R.wallCapDomain ∧
      (R.wallCapJetEval ((a + b) / 2) ((c + d) / 2)).1 ≤ B ∧
      B + Mx * ((b - a) / 2) + My * ((d - c) / 2) < 0 := by
  rw [wallCapLeafTest, R.wallCapJetGradientBound_iff]
  refine and_congr_right' (and_congr_right fun hc => ?_)
  rw [R.wallCapJetEval_value hc]

theorem wallCapLeafTest_meanValue_iff :
    R.wallCapLeafTest (a, b, c, d, .meanValue x₀ y₀ B Mx My δx δy) ↔
      R.wallCapJetGradientBound a b c d Mx My ∧ (x₀, y₀) ∈ R.wallCapBox a b c d ∧
      (R.wallCapJetEval x₀ y₀).1 ≤ B ∧ (x₀ - a ≤ δx ∧ b - x₀ ≤ δx) ∧
      (y₀ - c ≤ δy ∧ d - y₀ ≤ δy) ∧ B + Mx * δx + My * δy < 0 := by
  rw [wallCapLeafTest, R.wallCapJetGradientBound_iff]
  refine and_congr_right' (and_congr_right fun h₀ => ?_)
  rw [R.wallCapJetEval_value h₀.2]

theorem mem_wallCapDomain_iff_of_le_one (hx : x ≤ 1) (hy : y ≤ 1) :
    (x, y) ∈ R.wallCapDomain ↔ -R.D ≤ R.wallCapPhase x ∧ -R.D ≤ R.wallCapPhase y ∧
      -R.wallCapPhase x - R.wallCapPhase y ≤ 1.1 := by
  have hm := R.strictMono_wallCapPhase.monotone
  have hx' := (hm hx).trans_eq R.wallCapPhase_one
  have hy' := (hm hy).trans_eq R.wallCapPhase_one
  refine ⟨fun h => ⟨h.1.1, h.2.1.1, h.2.2.2⟩, fun h =>
    ⟨⟨h.1, hx'⟩, ⟨h.2.1, hy'⟩, ?_, h.2.2⟩⟩
  linarith only [hx', hy', R.phase_order.2.2.2]

theorem mem_wallCapDomain_of_le (hz : (x, y) ∈ R.wallCapDomain)
    (hx : x ≤ b) (hy : y ≤ d) (hb : b ≤ 1) (hd : d ≤ 1) : (b, d) ∈ R.wallCapDomain := by
  have hm := R.strictMono_wallCapPhase.monotone
  exact (R.mem_wallCapDomain_iff_of_le_one hb hd).mpr
    ⟨hz.1.1.trans (hm hx), hz.2.1.1.trans (hm hy),
      (sub_le_sub (neg_le_neg (hm hx)) (hm hy)).trans hz.2.2.2⟩

variable (hs : Icc a b ×ˢ Icc c d ⊆ Icc 0 1 ×ˢ Icc 0 1)
include hs

theorem wallCapBox_nonempty_iff_corner :
    (R.wallCapBox a b c d).Nonempty ↔ (b, d) ∈ R.wallCapBox a b c d := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨⟨x, y⟩, h⟩
  have hr : (b, d) ∈ Icc a b ×ˢ Icc c d :=
    ⟨right_mem_Icc.mpr (h.1.1.1.trans h.1.1.2), right_mem_Icc.mpr (h.1.2.1.trans h.1.2.2)⟩
  exact ⟨hr, R.mem_wallCapDomain_of_le h.2 h.1.1.2 h.1.2.2 (hs hr).1.2 (hs hr).2.2⟩

theorem wallCapBox_nonempty_iff (hab : a ≤ b) (hcd : c ≤ d) :
    (R.wallCapBox a b c d).Nonempty ↔ -R.D ≤ R.wallCapPhase b ∧ -R.D ≤ R.wallCapPhase d ∧
      -R.wallCapPhase b - R.wallCapPhase d ≤ 1.1 := by
  have hr : (b, d) ∈ Icc a b ×ˢ Icc c d := ⟨right_mem_Icc.mpr hab, right_mem_Icc.mpr hcd⟩
  rw [R.wallCapBox_nonempty_iff_corner hs, wallCapBox, mem_inter_iff, and_iff_right hr,
    R.mem_wallCapDomain_iff_of_le_one (hs hr).1.2 (hs hr).2.2]

theorem wallCapLeafTest_direct_of_corner_notMem (hn : (b, d) ∉ R.wallCapDomain) :
    R.wallCapLeafTest (a, b, c, d, .direct (-1)) := by
  refine R.wallCapLeafTest_direct_iff.mpr ⟨fun x y h => ?_, neg_one_lt_zero⟩
  exact (hn ((R.wallCapBox_nonempty_iff_corner hs).mp ⟨_, h⟩).2).elim

theorem wallCapLeafTest_corner_iff (hne : (R.wallCapBox a b c d).Nonempty) :
    R.wallCapLeafTest (a, b, c, d, .meanValue b d B Mx My (b - a) (d - c)) ↔
      R.wallCapJetGradientBound a b c d Mx My ∧ (R.wallCapJetEval b d).1 ≤ B ∧
      B + Mx * (b - a) + My * (d - c) < 0 := by
  have h := (R.wallCapBox_nonempty_iff_corner hs).mp hne
  have hx : b - b ≤ b - a := sub_le_sub le_rfl h.1.1.1
  have hy : d - d ≤ d - c := sub_le_sub le_rfl h.1.2.1
  rw [R.wallCapLeafTest_meanValue_iff, and_iff_right h, and_iff_right (And.intro le_rfl hx),
    and_iff_right (And.intro le_rfl hy)]

end ODERootData

end DelaunayDirect
