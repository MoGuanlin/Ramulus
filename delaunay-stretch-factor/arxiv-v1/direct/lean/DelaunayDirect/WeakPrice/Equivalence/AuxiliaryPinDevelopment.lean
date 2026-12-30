module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinCrossings
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Real Set Topology TerminalRefinement SeparatorLimits

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

def cut : Fin (n + 2) → Option Separator :=
  Fin.cons none (Fin.snoc (fun r => some (hu.separator r)) none)

@[simp] theorem cut_zero : hu.cut 0 = none := Fin.cons_zero _ _

@[simp] theorem cut_last : hu.cut (Fin.last _) = none := by
  rw [cut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem cut_internal (r : Fin n) : hu.cut r.castSucc.succ = some (hu.separator r) := by
  rw [cut, Fin.cons_succ, Fin.snoc_castSucc]

theorem cut_none_iff (a : Fin (n + 2)) :
    hu.cut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
  · simp [hu.cut_internal, Fin.succ_eq_last_succ]
  · simp [Fin.succ_last]

theorem cut_lt (i : Fin (n + 1)) :
    (hu.cut i.castSucc).elim 0 Separator.u < (hu.cut i.succ).elim 1 Separator.u := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, hu.cut_zero, Option.elim_none]
    cases hu.cut (0 : Fin (n + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ r =>
    rw [← Fin.succ_castSucc, hu.cut_internal, Option.elim_some]
    rcases Fin.eq_castSucc_or_eq_last r.succ with ⟨s, h⟩ | h
    · rw [h, hu.cut_internal, Option.elim_some]
      exact hu.strictMono_separator_u (Fin.succ_le_castSucc_iff.mp h.le)
    · rw [h, Fin.succ_last, hu.cut_last, Option.elim_none]
      exact (hu.separator r).interior.2

def cell (i : Fin (n + 1)) : AuxiliaryCell (hu.cut i.castSucc) (hu.cut i.succ) where
  n := (D.cell i).n
  size := (D.cell i).size
  center := D.normalizedCenter u i
  radius := D.normalizedRadius u i
  radius_pos := hu.radius_pos i
  θ := D.normalizedAngles u i
  ordered := hu.ordered i
  entry := (D.cell i).entry
  exit := (D.cell i).exit
  entryAt := by
    cases i using Fin.cases with
    | zero =>
      rw [show hu.cut (0 : Fin (n + 1)).castSucc = none from hu.cut_zero,
        Option.elim_none, hu.vertex, D.vertexMap_source]
      exact hu.source
    | succ r =>
      rw [show hu.cut r.succ.castSucc = some (hu.separator r) from hu.cut_internal r]
      exact hu.entrySide r
  exitAt := by
    cases i using Fin.lastCases with
    | last =>
      rw [show hu.cut (Fin.last n).succ = none from hu.cut_last,
        Option.elim_none, hu.vertex, D.vertexMap_target]
      exact hu.target
    | cast r =>
      rw [hu.cut_internal]
      exact hu.exitSide r
  lt := hu.cut_lt i

def development : AuxiliaryDevelopment n where
  d := hu.cut
  none_iff := hu.cut_none_iff
  cell := hu.cell

@[simp] theorem development_separator (r : Fin n) :
    hu.development.separator r = hu.separator r :=
  Option.some.inj ((hu.development.d_internal r).symm.trans (hu.cut_internal r))

theorem development_vertex (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    (hu.development.cell i).vertex x = D.normalizedVertex u (D.vertexMap i x) :=
  hu.vertex i x

theorem develop_vertexMap (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    hu.development.develop (hu.development.vertexMap i x) =
      D.normalizedVertex u (D.vertexMap i x) :=
  (hu.development.develop_vertexMap i x).trans (hu.development_vertex i x)

end NormalizedCrossings

def normalizedExitAngle (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  oppositeAngle (D.normalizedAngles u r.castSucc) (D.cell r.castSucc).exit

def normalizedEntryAngle (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  oppositeAngle (D.normalizedAngles u r.succ) (D.cell r.succ).entry

theorem tendsto_normalizedExitAngle :
    Tendsto D.normalizedExitAngle (𝓝 0) (𝓝 D.exitAngle) :=
  tendsto_pi_nhds.mpr fun r =>
    (D.tendsto_normalizedOppositeAngles r.castSucc).apply_nhds (D.cell r.castSucc).exit

theorem tendsto_normalizedEntryAngle :
    Tendsto D.normalizedEntryAngle (𝓝 0) (𝓝 D.entryAngle) :=
  tendsto_pi_nhds.mpr fun r =>
    (D.tendsto_normalizedOppositeAngles r.succ).apply_nhds (D.cell r.succ).entry

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

theorem strictlyLegal_iff :
    hu.development.StrictlyLegal ↔
      ∀ r, D.normalizedExitAngle u r + D.normalizedEntryAngle u r < π :=
  Iff.rfl

end NormalizedCrossings

structure NormalizedVariation (u : Fin (n + 1) → ℂ) : Prop extends D.NormalizedCrossings u where
  strictlyLegal : toNormalizedCrossings.development.StrictlyLegal

theorem eventually_normalizedVariation (h : D.StrictlyLegal) :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.NormalizedVariation u := by
  have hs := D.tendsto_normalizedExitAngle.add D.tendsto_normalizedEntryAngle
  have hl := eventually_all.mpr fun r => (hs.apply_nhds r).eventually_lt_const (h r)
  filter_upwards [D.eventually_normalizedCrossings, hl] with u hu hu'
  exact ⟨hu, hu.strictlyLegal_iff.mpr hu'⟩

namespace NormalizedVariation

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedVariation u)

def test : AuxiliaryTest n := ⟨hu.development, hu.strictlyLegal⟩

theorem test_toAuxiliaryDevelopment : hu.test.toAuxiliaryDevelopment = hu.development := rfl

end NormalizedVariation

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
