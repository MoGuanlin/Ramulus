module

public import DelaunayDirect.NumericInterface.UpperWallCapTaylorForward
public import DelaunayDirect.NumericInterface.UpperWallCapLeaf
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set ODE.TaylorGrid WallCap

namespace ODERootData

variable (R : ODERootData) {a b c d x y θ ξ : ℝ}

def wallCapQuery (a b : ℝ) : Set ℝ :=
  Icc (R.wallCapPhase a) (R.wallCapPhase b) ∩ Icc (-R.D) R.p

theorem wallCapQuery_eq (a b : ℝ) :
    R.wallCapQuery a b =
      Icc (max (R.wallCapPhase a) (-R.D)) (min (R.wallCapPhase b) R.p) :=
  Icc_inter_Icc

theorem wallCapPhase_mem_query_iff :
    R.wallCapPhase x ∈ R.wallCapQuery a b ↔
      x ∈ Icc a b ∧ R.wallCapPhase x ∈ Icc (-R.D) R.p := by
  simp only [wallCapQuery, mem_inter_iff, mem_Icc, R.strictMono_wallCapPhase.le_iff_le]

theorem mem_wallCapBox_iff_queries :
    (x, y) ∈ R.wallCapBox a b c d ↔
      R.wallCapPhase x ∈ R.wallCapQuery a b ∧ R.wallCapPhase y ∈ R.wallCapQuery c d ∧
      -R.wallCapPhase x - R.wallCapPhase y ∈ Ioc 0 1.1 := by
  rw [R.wallCapPhase_mem_query_iff, R.wallCapPhase_mem_query_iff, wallCapBox,
    mem_inter_iff, mem_prod, R.mem_wallCapDomain]
  constructor
  · rintro ⟨⟨hx, hy⟩, hθ, hξ, hL⟩
    exact ⟨⟨hx, hθ⟩, ⟨hy, hξ⟩, hL⟩
  · rintro ⟨⟨hx, hθ⟩, ⟨hy, hξ⟩, hL⟩
    exact ⟨⟨hx, hy⟩, hθ, hξ, hL⟩

def wallCapSpanQuery (a b c d : ℝ) : Set ℝ :=
  Icc (-(min (R.wallCapPhase b) R.p) - min (R.wallCapPhase d) R.p)
    (min (-(max (R.wallCapPhase a) (-R.D)) - max (R.wallCapPhase c) (-R.D)) 1.1)

theorem wallCapSpanQuery_subset (a b c d : ℝ) :
    R.wallCapSpanQuery a b c d ⊆ Ioc 0 1.1 := by
  have hneg (x : ℝ) : min (R.wallCapPhase x) R.p < 0 :=
    (min_le_right _ _).trans_lt R.phase_order.2.2.2
  have hpos := sub_pos.mpr ((hneg d).trans (neg_pos.mpr (hneg b)))
  exact fun _ hL => ⟨hpos.trans_le hL.1, hL.2.trans (min_le_right _ _)⟩

theorem mem_wallCapSpanQuery_iff (hθ : θ ∈ R.wallCapQuery a b)
    (hξ : ξ ∈ R.wallCapQuery c d) :
    -θ - ξ ∈ R.wallCapSpanQuery a b c d ↔ -θ - ξ ∈ Ioc 0 1.1 := by
  rw [R.wallCapQuery_eq] at hθ hξ
  exact ⟨fun h => R.wallCapSpanQuery_subset a b c d h, fun h =>
    ⟨sub_le_sub (neg_le_neg hθ.2) hξ.2, le_min (sub_le_sub (neg_le_neg hθ.1) hξ.1) h.2⟩⟩

def wallCapStateTest (B : ForwardData) (a b : ℝ) (X : ℝ × ℝ) : Prop :=
  ∀ i ∈ active R.forwardNode (R.wallCapPhase a) (R.wallCapPhase b),
    CellTest R.forwardNode B.lo B.hi B.M B.lower B.upper
      (R.wallCapPhase a) (R.wallCapPhase b) i X.1 X.2

end ODERootData

namespace WallCap

inductive JetBound where
  | value (V : ℝ)
  | gradient (Mx My : ℝ)

def JetBound.Holds : JetBound → ℝ × ℝ × ℝ → Prop
  | .value V, z => z.1 ≤ V
  | .gradient Mx My, z => |z.2.1| ≤ Mx ∧ |z.2.2| ≤ My

end WallCap

structure UpperWallCapTaylorLeafCert (R : ODERootData) (B : ForwardData)
    (a b c d : ℝ) (X Y : ℝ × ℝ) (e : JetBound) : Prop where
  input : R.wallCapStateTest B a b X
  output : R.wallCapStateTest B c d Y
  jets : ∀ θ ∈ R.wallCapQuery a b, ∀ ξ ∈ R.wallCapQuery c d,
    -θ - ξ ∈ R.wallCapSpanQuery a b c d → ∀ w ∈ Icc X.1 X.2, ∀ v ∈ Icc Y.1 Y.2,
      e.Holds (valueGradient R.U_star (R.p + 3 / 4) θ ξ
        (jet R.U_star θ w) (jet R.U_star ξ v))

namespace UpperWallCapTaylorCert

variable {R : ODERootData} {B : ForwardData} (C : UpperWallCapTaylorCert R B)
  {a b c d x y V Mx My : ℝ} {X Y X₀ Y₀ : ℝ × ℝ} {e : JetBound}
include C

theorem sigma_mapsTo_wallCapQuery (h : R.wallCapStateTest B a b X) :
    MapsTo R.sigma (R.wallCapQuery a b) (Icc X.1 X.2) :=
  C.sigma_mapsTo_of_cellTests h

theorem wallCapJetEval_bound (h : UpperWallCapTaylorLeafCert R B a b c d X Y e)
    (hz : (x, y) ∈ R.wallCapBox a b c d) : e.Holds (R.wallCapJetEval x y) := by
  obtain ⟨hx, hy, hL⟩ := R.mem_wallCapBox_iff_queries.mp hz
  exact h.jets _ hx _ hy ((R.mem_wallCapSpanQuery_iff hx hy).mpr hL)
    _ (C.sigma_mapsTo_wallCapQuery h.input hx) _ (C.sigma_mapsTo_wallCapQuery h.output hy)

theorem wallCapJetEval_point_le (h : UpperWallCapTaylorLeafCert R B x x y y X Y (.value V))
    (hz : (x, y) ∈ R.wallCapDomain) : (R.wallCapJetEval x y).1 ≤ V :=
  C.wallCapJetEval_bound h ⟨⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, hz⟩

theorem wallCapJetGradientBound (h : UpperWallCapTaylorLeafCert R B a b c d X Y (.gradient Mx My)) :
    R.wallCapJetGradientBound a b c d Mx My :=
  fun _ _ hz => C.wallCapJetEval_bound h hz

theorem wallCapLeafTest_direct (h : UpperWallCapTaylorLeafCert R B a b c d X Y (.value V))
    (hneg : V < 0) : R.wallCapLeafTest (a, b, c, d, .direct V) :=
  R.wallCapLeafTest_direct_iff.mpr ⟨fun _ _ hz => C.wallCapJetEval_bound h hz, hneg⟩

theorem wallCapLeafTest_center
    (hg : UpperWallCapTaylorLeafCert R B a b c d X Y (.gradient Mx My))
    (hc : ((a + b) / 2, (c + d) / 2) ∈ R.wallCapDomain)
    (hv : UpperWallCapTaylorLeafCert R B ((a + b) / 2) ((a + b) / 2)
      ((c + d) / 2) ((c + d) / 2) X₀ Y₀ (.value V))
    (hneg : V + Mx * ((b - a) / 2) + My * ((d - c) / 2) < 0) :
    R.wallCapLeafTest (a, b, c, d, .center V Mx My) :=
  R.wallCapLeafTest_center_iff.mpr
    ⟨C.wallCapJetGradientBound hg, hc, C.wallCapJetEval_point_le hv hc, hneg⟩

theorem wallCapLeafTest_corner (hs : Icc a b ×ˢ Icc c d ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hc : -R.D ≤ R.wallCapPhase b ∧ -R.D ≤ R.wallCapPhase d ∧
      -R.wallCapPhase b - R.wallCapPhase d ≤ 1.1)
    (hg : UpperWallCapTaylorLeafCert R B a b c d X Y (.gradient Mx My))
    (hv : UpperWallCapTaylorLeafCert R B b b d d X₀ Y₀ (.value V))
    (hneg : V + Mx * (b - a) + My * (d - c) < 0) :
    R.wallCapLeafTest (a, b, c, d, .meanValue b d V Mx My (b - a) (d - c)) := by
  have hne := (R.wallCapBox_nonempty_iff hs hab hcd).mpr hc
  have hz := (R.wallCapBox_nonempty_iff_corner hs).mp hne
  exact (R.wallCapLeafTest_corner_iff hs hne).mpr
    ⟨C.wallCapJetGradientBound hg, C.wallCapJetEval_point_le hv hz.2, hneg⟩

end UpperWallCapTaylorCert

end DelaunayDirect
