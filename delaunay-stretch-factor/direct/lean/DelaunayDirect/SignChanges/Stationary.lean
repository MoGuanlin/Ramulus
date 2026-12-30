import DelaunayDirect.SignChanges.Contact
import DelaunayDirect.SignChanges.ExitSegment

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

inductive ExitMode where
  | middle | upper | clip

def ExitMode.yRange (T F : ℝ) : ExitMode → Set ℝ
  | .middle => Icc T F
  | .upper => Icc F π
  | .clip => Icc F F

inductive ModeSlope (C T R F : ℝ) (V : ℝ → ℝ) :
    ExitMode → ℝ → ℝ → ℝ → Option ℝ → Prop where
  | profile {y : ℝ} (hy : y ∈ Icc T R) :
      ModeSlope C T R F V .middle y (G_of C V y) (C * sin y + deriv V y)
        (some (C * cos y + deriv (deriv V) y))
  | quadratic {y : ℝ} (hy : y ∈ Icc R F) :
      ModeSlope C T R F V .middle y (1 - C * cos y + (V R - V R / (F - R) ^ 2 * (y - R) ^ 2))
        (C * sin y - 2 * (V R / (F - R) ^ 2) * (y - R))
        (some (C * cos y - 2 * (V R / (F - R) ^ 2)))
  | upper {y : ℝ} (hy : y ∈ Icc F π) :
      ModeSlope C T R F V .upper y (1 - C * cos y) (C * sin y) (some (C * cos y))
  | clip {g : ℝ} (hg : g ∈ Icc (C * sin F - 2 * (V R / (F - R) ^ 2) * (F - R)) (C * sin F)) :
      ModeSlope C T R F V .clip F (1 - C * cos F) g none

def ExitSlope (C T R F : ℝ) (V : ℝ → ℝ) (y G g : ℝ) (gg : Option ℝ) : Prop :=
  ∃ m, ModeSlope C T R F V m y G g gg

theorem ModeSlope.y_mem {C T R F y G g : ℝ} {V : ℝ → ℝ} {m : ExitMode} {gg : Option ℝ}
    (h : ModeSlope C T R F V m y G g gg) (hR : R ∈ Icc T F) : y ∈ m.yRange T F := by
  cases h with
  | profile hy => exact Icc_subset_Icc le_rfl hR.2 hy
  | quadratic hy => exact Icc_subset_Icc hR.1 le_rfl hy
  | upper hy => exact hy
  | clip => exact ⟨le_rfl, le_rfl⟩

def stationN (C f y g : ℝ) := -cos (y - f) + 2 * sin f * g / C

theorem clip_slope {C T R F f h : ℝ} {V : ℝ → ℝ} (hC : 0 < C) (hf : 0 < sin f)
    (hl : stationN C f F (C * sin F - 2 * (V R / (F - R) ^ 2) * (F - R)) ≤ h)
    (hr : h ≤ stationN C f F (C * sin F)) :
    ∃! g, ExitSlope C T R F V F (1 - C * cos F) g none ∧ stationN C f F g = h := by
  have hm : StrictMono (stationN C f F) := by
    intro x y hxy
    exact add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hxy (by positivity : 0 < 2 * sin f)) hC) _
  let g := (h + cos (F - f)) * C / (2 * sin f)
  have hg : stationN C f F g = h := by unfold stationN g; field_simp; ring
  refine ⟨g, ⟨⟨.clip, .clip ?_⟩, hg⟩, fun _ hx => hm.injective (hx.2.trans hg.symm)⟩
  exact ⟨hm.le_iff_le.mp (hl.trans_eq hg.symm), hm.le_iff_le.mp (hg.trans_le hr)⟩

def stationH (C A f j y φ G g : ℝ) :=
  stationBase A f j G g - C * (1 - cos (exitR A f y - φ)) * sin φ

structure Stationary (C A f j y φ u G g : ℝ) : Prop where
  feasible : y + f ≤ π
  product : stationN C f y g = (cos A * cos φ + sin A * u) * cos (exitR A f y - φ)
  zero : stationH C A f j y φ G g = 0

theorem Stationary.height {C A f j y φ u G g : ℝ} (h : Stationary C A f j y φ u G g)
    (hs : 0 < sin A) (hu : |u| ≤ sin φ) (hc : cos (exitR A f y - φ) ≠ 0) :
    let H := stationN C f y g / cos (exitR A f y - φ)
    H ∈ Icc (-1) 1 ∧ u = (H - cos A * cos φ) / sin A := by
  dsimp only
  rw [h.product, mul_div_cancel_right₀ _ hc]
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have hl' := neg_one_le_cos (A + φ)
  have hr' := cos_le_one (A - φ)
  rw [cos_add] at hl'
  rw [cos_sub] at hr'
  exact ⟨⟨by linarith [mul_le_mul_of_nonneg_left hl hs.le],
    by linarith [mul_le_mul_of_nonneg_left hr hs.le]⟩, (eq_div_iff hs.ne').mpr (by ring)⟩

theorem stationary_of_fixed_y {C A f j y φ u G g : ℝ}
    (hs : sin A ≠ 0) (hy : y ≤ π - f)
    (hn : stationN C f y g = (cos A * cos φ + sin A * u) * cos (exitR A f y - φ))
    (hd : stationH C A f j y φ G g / sin A ^ 2 +
      C * (1 - j) * (stationN C f y g -
        (cos A * cos φ + sin A * u) * cos (exitR A f y - φ)) / sin A = 0) :
    Stationary C A f j y φ u G g := by
  refine ⟨by linarith, hn, ?_⟩
  simpa [hn, div_eq_zero_iff, hs] using hd

namespace ExitSegment

variable {a b : ℝ} (S : ExitSegment a b)

def DA (q : ℝ) :=
  let kp := sin (S.A q) * (sin (S.f q) * (1 - S.j q ^ 2) + cos (S.f q) * S.jp q)
  let lp := (cos (S.A q) * sin (S.f q) + sin (S.A q) * cos (S.f q) * S.j q) *
    (1 - S.j q) - sin (S.A q) * sin (S.f q) * S.jp q
  2 * (kp * S.G q - lp * S.g q)

def Dy (q : ℝ) :=
  2 * (kappa (S.A q) (S.f q) (S.j q) * S.g q - ell (S.A q) (S.f q) (S.j q) * S.gg q)

def H₀ (q : ℝ) := stationBase (S.A q) (S.f q) (S.j q) (S.G q) (S.g q)

theorem dH₀ {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hg : HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
    HasDerivWithinAt S.H₀ (S.DA q * a + S.Dy q * b) (Icc 0 1) q := by
  have hA : HasDerivWithinAt S.A a (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hf : HasDerivWithinAt S.f (S.j q * a) (Icc 0 1) q := S.df q hq
  have hj := S.dj hq
  have hk := (((hA.sin.mul hf.cos).mul hj).sub (hA.cos.mul hf.sin))
  have hl := (hA.sin.mul hf.sin).mul (hj.const_sub 1)
  refine (((hk.mul (S.dG q hq)).sub (hl.mul hg)).const_mul 2).congr_deriv ?_
  simp only [DA, Dy, kappa, ell, Pi.mul_apply, Pi.sub_apply]
  ring

def H (C : ℝ) (φ : ℝ → ℝ) (q : ℝ) :=
  stationH C (S.A q) (S.f q) (S.j q) (S.y q) (φ q) (S.G q) (S.g q)

def HA (C φ q : ℝ) := S.DA q + C * (1 - S.j q) * sin (S.r q - φ) * sin φ
def Hy (C φ q : ℝ) := S.Dy q + C * sin (S.r q - φ) * sin φ
def Hφ (C φ q : ℝ) := C * (sin (S.r q - φ) * sin φ - (1 - cos (S.r q - φ)) * cos φ)

theorem dH (C : ℝ) {φ : ℝ → ℝ} {p q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hφ : HasDerivAt φ p q) (hg : HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
    HasDerivWithinAt (S.H C φ)
      (S.HA C (φ q) q * a + S.Hφ C (φ q) q * p + S.Hy C (φ q) q * b) (Icc 0 1) q := by
  have hp := hφ.hasDerivWithinAt (s := Icc 0 1)
  have hΩ := ((S.dr hq).sub hp).cos.const_sub 1
  refine ((S.dH₀ hq hg).sub ((hΩ.const_mul C).mul hp.sin)).congr_deriv ?_
  simp only [HA, Hy, Hφ, Pi.sub_apply]
  ring

end ExitSegment

end

end DelaunayDirect.SignChanges
