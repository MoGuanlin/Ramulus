module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinNormalization
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Affine

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open AffineMap Filter Set Topology TerminalRefinement

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def normalizedLower (u : Fin (n + 1) → ℂ) (r : Fin n) : ℂ :=
  D.normalizedVertex u (D.boundary.joinLower r)

def normalizedUpper (u : Fin (n + 1) → ℂ) (r : Fin n) : ℂ :=
  D.normalizedVertex u (D.boundary.joinUpper r)

def normalizedFraction (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  -(D.normalizedLower u r).im / ((D.normalizedUpper u r).im - (D.normalizedLower u r).im)

def normalizedMark (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  (lineMap (D.normalizedLower u r) (D.normalizedUpper u r) (D.normalizedFraction u r)).re

theorem tendsto_normalizedLower (r : Fin n) :
    Tendsto (fun u => D.normalizedLower u r) (𝓝 0) (𝓝 (D.separator r).L) := by
  simpa only [normalizedLower, D.develop_joinLower] using
    D.tendsto_normalizedVertex.apply_nhds (D.boundary.joinLower r)

theorem tendsto_normalizedUpper (r : Fin n) :
    Tendsto (fun u => D.normalizedUpper u r) (𝓝 0) (𝓝 (D.separator r).U) := by
  simpa only [normalizedUpper, D.develop_joinUpper] using
    D.tendsto_normalizedVertex.apply_nhds (D.boundary.joinUpper r)

theorem tendsto_normalizedFraction :
    Tendsto D.normalizedFraction (𝓝 0) (𝓝 fun r => (D.separator r).fraction) := by
  refine tendsto_pi_nhds.mpr fun r => ?_
  have hl := (D.tendsto_normalizedLower r).im
  exact hl.neg.div ((D.tendsto_normalizedUpper r).im.sub hl) (D.separator r).height_pos.ne'

theorem tendsto_normalizedMark :
    Tendsto D.normalizedMark (𝓝 0) (𝓝 fun r => (D.separator r).u) := by
  refine tendsto_pi_nhds.mpr fun r => ?_
  have h := (D.tendsto_normalizedLower r).lineMap (D.tendsto_normalizedUpper r)
    (D.tendsto_normalizedFraction.apply_nhds r)
  simpa only [Separator.lineMap_fraction, Complex.ofReal_re] using! h.re

theorem eventually_strictMono_normalizedMark :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), StrictMono (D.normalizedMark u) := by
  have h := D.tendsto_normalizedMark
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
  exact (h.apply_nhds i).eventually_lt (h.apply_nhds j) (D.strictMono_separator_u hij)

structure NormalizedCrossings (u : Fin (n + 1) → ℂ) : Prop where
  lower : ∀ r, (D.normalizedLower u r).im < 0
  upper : ∀ r, 0 < (D.normalizedUpper u r).im
  interior : ∀ r, D.normalizedMark u r ∈ Ioo 0 1
  strictMono : StrictMono (D.normalizedMark u)
  source : D.normalizedVertex u D.boundary.source = 0
  target : D.normalizedVertex u D.boundary.target = 1
  radius_pos : ∀ i, 0 < D.normalizedRadius u i
  ordered : ∀ i, Ordered (D.normalizedAngles u i)
  vertex : ∀ i x, circleMap (D.normalizedCenter u i) (D.normalizedRadius u i)
    (D.normalizedAngles u i x) = D.normalizedVertex u (D.vertexMap i x)

theorem eventually_normalizedCrossings :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.NormalizedCrossings u := by
  have hl := eventually_all.mpr fun r =>
    (D.tendsto_normalizedLower r).im.eventually_lt_const (D.separator r).lower
  have hh := eventually_all.mpr fun r =>
    (D.tendsto_normalizedUpper r).im.eventually_const_lt (D.separator r).upper
  have hm : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ r, D.normalizedMark u r ∈ Ioo 0 1 :=
    eventually_all.mpr fun r => (D.tendsto_normalizedMark.apply_nhds r).eventually
      (isOpen_Ioo.eventually_mem (D.separator r).interior)
  filter_upwards [hl, hh, hm, D.eventually_strictMono_normalizedMark,
    D.eventually_normalizedVertex, D.eventually_normalizedOrder] with u hL hU hi hs hv hc
  exact ⟨hL, hU, hi, hs, hv.2.1, hv.2.2, fun i => (hc i).1, fun i => (hc i).2.1,
    fun i => (hc i).2.2⟩

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)
include hu

theorem height_pos (r : Fin n) :
    0 < (D.normalizedUpper u r).im - (D.normalizedLower u r).im :=
  sub_pos.mpr ((hu.lower r).trans (hu.upper r))

theorem fraction_mem (r : Fin n) : D.normalizedFraction u r ∈ Ioo 0 1 := by
  refine ⟨div_pos (neg_pos.mpr (hu.lower r)) (hu.height_pos r),
    (div_lt_one (hu.height_pos r)).mpr ?_⟩
  rw [← zero_sub (D.normalizedLower u r).im, sub_lt_sub_iff_right]
  exact hu.upper r

theorem lineMap_fraction (r : Fin n) :
    lineMap (D.normalizedLower u r) (D.normalizedUpper u r) (D.normalizedFraction u r) =
      (D.normalizedMark u r : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  · rw [Complex.ofReal_im, lineMap_apply_module', Complex.add_im, Complex.smul_im,
      smul_eq_mul, Complex.sub_im, normalizedFraction, div_mul_cancel₀ _ (hu.height_pos r).ne',
      neg_add_cancel]

theorem onSide (r : Fin n) :
    (D.normalizedMark u r : ℂ) ∈ openSegment ℝ (D.normalizedLower u r) (D.normalizedUpper u r) :=
  (hu.lineMap_fraction r) ▸ lineMap_mem_openSegment ℝ _ _ (hu.fraction_mem r)

def separator (r : Fin n) : Separator where
  L := D.normalizedLower u r
  U := D.normalizedUpper u r
  u := D.normalizedMark u r
  lower := hu.lower r
  upper := hu.upper r
  interior := hu.interior r
  onSide := hu.onSide r

@[simp] theorem separator_L (r : Fin n) :
    (hu.separator r).L = D.normalizedVertex u (D.boundary.joinLower r) := rfl

@[simp] theorem separator_U (r : Fin n) :
    (hu.separator r).U = D.normalizedVertex u (D.boundary.joinUpper r) := rfl

@[simp] theorem separator_u (r : Fin n) : (hu.separator r).u = D.normalizedMark u r := rfl

@[simp] theorem separator_fraction (r : Fin n) :
    (hu.separator r).fraction = D.normalizedFraction u r := rfl

theorem strictMono_separator_u : StrictMono fun r => (hu.separator r).u := hu.strictMono

theorem exit_endpoints (r : Fin n) :
    let i := r.castSucc
    let k := (D.cell i).exit
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i k) =
      (hu.separator r).L ∧
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i (k + 1)) =
      (hu.separator r).U := by
  simp only [hu.vertex, (D.vertexMap_exit_endpoints r).1, (D.vertexMap_exit_endpoints r).2,
    hu.separator_L, hu.separator_U, and_self]

theorem entry_endpoints (r : Fin n) :
    let i := r.succ
    let k := (D.cell i).entry
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i k) =
      (hu.separator r).U ∧
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i (k + 1)) =
      (hu.separator r).L := by
  simp only [hu.vertex, (D.vertexMap_entry_endpoints r).1, (D.vertexMap_entry_endpoints r).2,
    hu.separator_L, hu.separator_U, and_self]

theorem exitSide (r : Fin n) :
    let i := r.castSucc
    (hu.separator r).IsSide (D.normalizedCenter u i) (D.normalizedRadius u i)
      (D.normalizedAngles u i) (D.cell i).exit :=
  Sym2.eq_iff.mpr (.inl (hu.exit_endpoints r))

theorem entrySide (r : Fin n) :
    let i := r.succ
    (hu.separator r).IsSide (D.normalizedCenter u i) (D.normalizedRadius u i)
      (D.normalizedAngles u i) (D.cell i).entry :=
  Sym2.eq_iff.mpr (.inr (hu.entry_endpoints r))

end NormalizedCrossings

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
