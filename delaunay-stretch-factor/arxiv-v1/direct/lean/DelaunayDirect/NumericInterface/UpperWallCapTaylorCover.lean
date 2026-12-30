module

public import DelaunayDirect.NumericInterface.UpperWallCapTaylorLeaf

@[expose] public section

namespace DelaunayDirect

open Set WallCap ODE.TaylorGrid

namespace WallCap

inductive TaylorPlan where
  | empty
  | contact
  | direct
  | center
  | corner
  | splitX (left right : TaylorPlan)
  | splitY (lower upper : TaylorPlan)

namespace TaylorPlan

def push : Char → Option (List TaylorPlan) → Option (List TaylorPlan)
  | 'e', some ts => some (.empty :: ts)
  | 'h', some ts => some (.contact :: ts)
  | 'd', some ts => some (.direct :: ts)
  | 'm', some ts => some (.center :: ts)
  | 'c', some ts => some (.corner :: ts)
  | 'x', some (l :: r :: ts) => some (.splitX l r :: ts)
  | 'y', some (l :: r :: ts) => some (.splitY l r :: ts)
  | _, _ => none

def decode (s : List Char) : Option TaylorPlan :=
  match s.foldr push (some []) with
  | some [t] => some t
  | _ => none

def payload : List Char :=
  (include_str "wall_cap_cover.tree").trimAscii.copy.toList

def selected : TaylorPlan := (decode payload).getD .empty

end TaylorPlan

noncomputable section

structure ValueRow where
  X : ℝ × ℝ
  Y : ℝ × ℝ
  V : ℝ

structure MeanRow where
  X : ℝ × ℝ
  Y : ℝ × ℝ
  Mx : ℝ
  My : ℝ
  base : ValueRow

namespace TaylorPlan

def Rows : TaylorPlan → Type
  | .empty | .contact => Unit
  | .direct => ValueRow
  | .center | .corner => MeanRow
  | .splitX l r | .splitY l r => l.Rows × r.Rows

def tree : (t : TaylorPlan) → t.Rows → ℝ → ℝ → ℝ → ℝ → Tree
  | .empty, _, _, _, _, _ => .leaf (.direct (-1))
  | .contact, _, _, _, _, _ => .leaf .contact
  | .direct, v, _, _, _, _ => .leaf (.direct v.V)
  | .center, g, _, _, _, _ => .leaf (.center g.base.V g.Mx g.My)
  | .corner, g, a, b, c, d => .leaf (.meanValue b d g.base.V g.Mx g.My (b - a) (d - c))
  | .splitX l r, p, a, b, c, d =>
    .splitX (l.tree p.1 a ((a + b) / 2) c d) (r.tree p.2 ((a + b) / 2) b c d)
  | .splitY l r, p, a, b, c, d =>
    .splitY (l.tree p.1 a b c ((c + d) / 2)) (r.tree p.2 a b ((c + d) / 2) d)

def baseTest (R : ODERootData) (x y : ℝ) : Prop :=
  -R.D ≤ R.wallCapPhase x ∧ -R.D ≤ R.wallCapPhase y ∧
    -R.wallCapPhase x - R.wallCapPhase y ≤ 1.1

def Tests (R : ODERootData) (B : ForwardData) :
    (t : TaylorPlan) → t.Rows → ℝ → ℝ → ℝ → ℝ → Prop
  | .empty, _, _, b, _, d => ¬baseTest R b d
  | .contact, _, a, b, c, d => xLo ≤ a ∧ b ≤ 1 ∧ yLo ≤ c ∧ d ≤ yHi
  | .direct, v, a, b, c, d =>
    UpperWallCapTaylorLeafCert R B a b c d v.X v.Y (.value v.V) ∧ v.V < 0
  | .center, g, a, b, c, d =>
    let x := (a + b) / 2
    let y := (c + d) / 2
    baseTest R x y ∧
    UpperWallCapTaylorLeafCert R B a b c d g.X g.Y (.gradient g.Mx g.My) ∧
    UpperWallCapTaylorLeafCert R B x x y y g.base.X g.base.Y (.value g.base.V) ∧
    g.base.V + g.Mx * ((b - a) / 2) + g.My * ((d - c) / 2) < 0
  | .corner, g, a, b, c, d =>
    baseTest R b d ∧
    UpperWallCapTaylorLeafCert R B a b c d g.X g.Y (.gradient g.Mx g.My) ∧
    UpperWallCapTaylorLeafCert R B b b d d g.base.X g.base.Y (.value g.base.V) ∧
    g.base.V + g.Mx * (b - a) + g.My * (d - c) < 0
  | .splitX l r, p, a, b, c, d =>
    l.Tests R B p.1 a ((a + b) / 2) c d ∧ r.Tests R B p.2 ((a + b) / 2) b c d
  | .splitY l r, p, a, b, c, d =>
    l.Tests R B p.1 a b c ((c + d) / 2) ∧ r.Tests R B p.2 a b ((c + d) / 2) d

end TaylorPlan

end

end WallCap

noncomputable section

namespace UpperWallCapTaylorCert

variable {R : ODERootData} {B : ForwardData} (F : UpperWallCapTaylorCert R B)
include F

theorem wallCapCoverOn {t : TaylorPlan} {p : t.Rows} {a b c d : ℝ}
    (ht : t.Tests R B p a b c d) (hab : a < b) (hcd : c < d)
    (hs : Icc a b ×ˢ Icc c d ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    R.wallCapCoverOn (t.tree p a b c d) a b c d := by
  induction t generalizing a b c d with
  | empty =>
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_leaf]
    have hu := hs (mk_mem_prod (right_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hcd.le))
    exact R.wallCapLeafTest_direct_of_corner_notMem hs
      (fun h => ht ((R.mem_wallCapDomain_iff_of_le_one hu.1.2 hu.2.2).mp h))
  | contact =>
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_leaf, ODERootData.wallCapLeafTest]
    exact ht
  | direct =>
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_leaf]
    exact F.wallCapLeafTest_direct ht.1 ht.2
  | center =>
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_leaf]
    have hx : (a + b) / 2 ∈ Icc a b :=
      ⟨(left_lt_add_div_two.mpr hab).le, (add_div_two_lt_right.mpr hab).le⟩
    have hy : (c + d) / 2 ∈ Icc c d :=
      ⟨(left_lt_add_div_two.mpr hcd).le, (add_div_two_lt_right.mpr hcd).le⟩
    have hu := hs (mk_mem_prod hx hy)
    exact F.wallCapLeafTest_center ht.2.1
      ((R.mem_wallCapDomain_iff_of_le_one hu.1.2 hu.2.2).mpr ht.1) ht.2.2.1 ht.2.2.2
  | corner =>
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_leaf]
    exact F.wallCapLeafTest_corner hs hab.le hcd.le ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  | splitX l r ihl ihr =>
    rw [← rect_splitX hab.le, union_subset_iff] at hs
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_splitX]
    exact ⟨ihl ht.1 (left_lt_add_div_two.mpr hab) hcd hs.1,
      ihr ht.2 (add_div_two_lt_right.mpr hab) hcd hs.2⟩
  | splitY l r ihl ihr =>
    rw [← rect_splitY hcd.le, union_subset_iff] at hs
    rw [TaylorPlan.Tests] at ht
    rw [TaylorPlan.tree, R.wallCapCoverOn_splitY]
    exact ⟨ihl ht.1 hab (left_lt_add_div_two.mpr hcd) hs.1,
      ihr ht.2 hab (add_div_two_lt_right.mpr hcd) hs.2⟩

end UpperWallCapTaylorCert

structure UpperWallCapTaylorCoverCert (R : ODERootData) (B : ForwardData)
    (t : TaylorPlan) (p : t.Rows) : Prop where
  tests : t.Tests R B p 0 1 0 1

namespace UpperWallCapTaylorCoverCert

open Real

variable {R : ODERootData} {B : ForwardData} {t : TaylorPlan} {p : t.Rows}
  (A : UpperWallCapTaylorCoverCert R B t p) (F : UpperWallCapTaylorCert R B)
include A F

theorem wallCapCover : R.wallCapCover (t.tree p 0 1 0 1) :=
  F.wallCapCoverOn A.tests zero_lt_one zero_lt_one Subset.rfl

end UpperWallCapTaylorCoverCert

end

end DelaunayDirect
