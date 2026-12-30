module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DelaunayDirect.MediumAngles

open Real Set

variable {φ t h l : ℝ}

def ClosedAngles (φ t h : ℝ) : Prop :=
  φ ∈ Icc 0 π ∧ t ∈ Icc 0 π ∧ cos (φ + t) ≤ h ∧ h ≤ cos (φ - t)

def InRectangle (l φ t : ℝ) : Prop :=
  φ - t ∈ Icc (-l) l ∧ φ + t ∈ Icc l (2 * π - l)

theorem closedAngles_iff_rectangle (hl : l ∈ Icc 0 π) :
    ClosedAngles φ t (cos l) ↔ InRectangle l φ t := by
  have inv (hp : φ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
      cos (φ + t) ≤ cos l ∧ cos l ≤ cos (φ - t) ↔ InRectangle l φ t := by
    have hd : |φ - t| ∈ Icc 0 π :=
      ⟨abs_nonneg _, abs_le.mpr (by constructor <;> linarith [hp.1, hp.2, ht.1, ht.2])⟩
    have hs : |φ + t - π| ∈ Icc 0 π :=
      ⟨abs_nonneg _, abs_le.mpr (by constructor <;> linarith [hp.1, hp.2, ht.1, ht.2])⟩
    have h₁ := strictAntiOn_cos.le_iff_ge hl hd
    have h₂ := strictAntiOn_cos.le_iff_ge (show π - l ∈ Icc 0 π from
      ⟨sub_nonneg.mpr hl.2, sub_le_self _ hl.1⟩) hs
    rw [cos_abs, abs_le] at h₁
    rw [cos_abs, cos_sub_pi, cos_pi_sub, neg_le_neg_iff, abs_le] at h₂
    rw [h₁, h₂, and_comm, InRectangle, mem_Icc, mem_Icc]
    exact and_congr Iff.rfl (by constructor <;> intro h <;> constructor <;> linarith)
  constructor
  · rintro ⟨hp, ht, hb⟩
    exact (inv hp ht).mp hb
  · intro hr
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hr
    have hp : φ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have ht : t ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    exact ⟨hp, ht, (inv hp ht).mpr ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩

theorem ClosedAngles.height_eq (hc : ClosedAngles φ t h) : cos (arccos h) = h :=
  cos_arccos ((neg_one_le_cos _).trans hc.2.2.1) (hc.2.2.2.trans (cos_le_one _))

theorem ClosedAngles.rectangle (hc : ClosedAngles φ t h) : InRectangle (arccos h) φ t := by
  rw [← closedAngles_iff_rectangle ⟨arccos_nonneg _, arccos_le_pi _⟩, hc.height_eq]
  exact hc

theorem closedAngles_between {φ₁ φ₂ t₁ t₂ : ℝ}
    (h₁ : ClosedAngles φ₁ t₁ h) (h₂ : ClosedAngles φ₂ t₂ h)
    (g₁ : |φ - φ₁| ≤ t₁ - t) (g₂ : |φ₂ - φ| ≤ t - t₂) : ClosedAngles φ t h := by
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := h₁.rectangle
  obtain ⟨⟨he, hf⟩, hg, hh⟩ := h₂.rectangle
  rw [← h₁.height_eq, closedAngles_iff_rectangle ⟨arccos_nonneg _, arccos_le_pi _⟩]
  rw [abs_le] at g₁ g₂
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem positivePath_guard (α : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hxy : x < y) :
    |(α - sin y) - (α - sin x)| < y - x := by
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope sin cos hxy continuous_sin.continuousOn
    (fun z _ => hasDerivAt_sin z)
  have hz₀ := hx.trans_lt hz.1
  have hzπ := hz.2.trans_le hy
  have hlo := cos_lt_cos_of_nonneg_of_le_pi hz₀.le le_rfl hzπ
  have hhi := cos_lt_cos_of_nonneg_of_le_pi le_rfl hzπ.le hz₀
  rw [cos_pi, hder, lt_div_iff₀ (sub_pos.mpr hxy)] at hlo
  rw [cos_zero, hder, div_lt_iff₀ (sub_pos.mpr hxy)] at hhi
  rw [abs_lt]
  constructor <;> linarith

theorem positivePath_strict {α x y : ℝ}
    (hx : ClosedAngles (α - sin x) x h) (hy : ClosedAngles (α - sin y) y h)
    (ht : t ∈ Ioo x y) :
    α - sin t ∈ Ioo 0 π ∧ t ∈ Ioo 0 π ∧ cos (α - sin t + t) < h ∧ h < cos (α - sin t - t) := by
  have ht₀ := hx.2.1.1.trans_lt ht.1
  have htπ := ht.2.trans_le hy.2.1.2
  have gx := abs_lt.mp (positivePath_guard α hx.2.1.1 htπ.le ht.1)
  have gy := abs_lt.mp (positivePath_guard α ht₀.le hy.2.1.2 ht.2)
  obtain ⟨⟨_, hx₁⟩, hx₂, _⟩ := hx.rectangle
  obtain ⟨⟨hy₁, _⟩, _, hy₂⟩ := hy.rectangle
  have hd : |α - sin t - t| < arccos h := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hs : |α - sin t + t - π| < π - arccos h := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hu := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) hd
  have hl := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (sub_le_self _ (arccos_nonneg _)) hs
  rw [cos_abs, hx.height_eq] at hu
  rw [cos_abs, cos_sub_pi, cos_pi_sub, hx.height_eq, neg_lt_neg_iff] at hl
  exact ⟨⟨by linarith, by linarith⟩, ⟨ht₀, htπ⟩, hl, hu⟩

end DelaunayDirect.MediumAngles
