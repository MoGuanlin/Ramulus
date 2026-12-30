module

public import DelaunayStretch.Transfer.RailOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side

variable {O : Disk} {a b θ φ ψ χ t : ℝ}

def halfWidth (O : Disk) (θ : ℝ) : ℝ := O.radius * sin θ

def chordPoint (O : Disk) (θ φ t : ℝ) : Pt :=
  !₂[x O.center - O.radius * cos θ * cos φ - halfWidth O θ * t * sin φ,
    y O.center - O.radius * cos θ * sin φ + halfWidth O θ * t * cos φ]

theorem x_chordPoint (O : Disk) (θ φ t : ℝ) :
    x (chordPoint O θ φ t) =
      x O.center - O.radius * cos θ * cos φ - halfWidth O θ * t * sin φ := rfl

theorem y_chordPoint (O : Disk) (θ φ t : ℝ) :
    y (chordPoint O θ φ t) =
      y O.center - O.radius * cos θ * sin φ + halfWidth O θ * t * cos φ := rfl

def tip (O : Disk) (θ φ : ℝ) (s : Side) : Pt :=
  chordPoint O θ φ (match s with | upper => 1 | lower => -1)

def tipAngle (θ φ : ℝ) (s : Side) : ℝ :=
  (match s with | upper => θ - φ | lower => θ + φ) - π / 2

theorem tip_eq_arcPoint (O : Disk) (θ φ : ℝ) (s : Side) :
    tip O θ φ s = O.arcPoint s (tipAngle θ φ s) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  cases s <;> constructor <;>
    simp [tip, tipAngle, chordPoint, halfWidth, Disk.arcPoint, sin_sub, cos_sub,
      sin_add, cos_add] <;> ring

theorem tip_mem_circle (O : Disk) (θ φ : ℝ) (s : Side) : tip O θ φ s ∈ O.circle := by
  rw [tip_eq_arcPoint]
  exact O.arcPoint_mem_circle _ _

theorem tip_order_iff :
    (∀ s, tipAngle a φ s ≤ tipAngle b ψ s) ↔ |ψ - φ| ≤ b - a := by
  rw [abs_le]
  constructor
  · intro h
    have hu := h upper
    have hl := h lower
    simp only [tipAngle] at hu hl
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩ s
    cases s <;> simp only [tipAngle] <;> linarith

def Straddles (O : Disk) (θ φ : ℝ) : Prop :=
  0 < y (tip O θ φ upper) ∧ y (tip O θ φ lower) < 0

def visitParam (O : Disk) (θ φ : ℝ) : ℝ :=
  (O.radius * cos θ * sin φ - y O.center) / (halfWidth O θ * cos φ)

def visit (O : Disk) (θ φ : ℝ) : Pt :=
  chordPoint O θ φ (visitParam O θ φ)

theorem Straddles.den_pos (h : Straddles O θ φ) : 0 < halfWidth O θ * cos φ := by
  obtain ⟨hu, hl⟩ := h
  simp only [tip, y_chordPoint] at hu hl
  linarith

theorem Straddles.cos_pos (h : Straddles O θ φ) (hθ : θ ∈ Icc 0 π) : 0 < cos φ :=
  pos_of_mul_pos_right h.den_pos
    (mul_nonneg O.radius_pos.le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))

theorem Straddles.param_mem (h : Straddles O θ φ) : visitParam O θ φ ∈ Ioo (-1 : ℝ) 1 := by
  have hd := h.den_pos
  obtain ⟨hu, hl⟩ := h
  simp only [tip, y_chordPoint] at hu hl
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem Straddles.axis_iff (h : Straddles O θ φ) :
    y (chordPoint O θ φ t) = 0 ↔ t = visitParam O θ φ := by
  rw [y_chordPoint, visitParam, eq_div_iff h.den_pos.ne']
  constructor <;> intro he <;> linarith

theorem Straddles.contact_iff (h : Straddles O θ φ) (p : Pt) :
    p ∈ openSegment ℝ (tip O θ φ upper) (tip O θ φ lower) ∧ y p = 0 ↔
      p = visit O θ φ := by
  have line (u : ℝ) : (1 - u) • tip O θ φ upper + u • tip O θ φ lower =
      chordPoint O θ φ (1 - 2 * u) := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    constructor <;> simp [tip, chordPoint] <;> ring
  simp only [openSegment_eq_image, mem_image, line]
  constructor
  · rintro ⟨⟨u, _, rfl⟩, hy⟩
    exact congrArg (chordPoint O θ φ) (h.axis_iff.mp hy)
  · rintro rfl
    obtain ⟨hl, hr⟩ := h.param_mem
    refine ⟨⟨(1 - visitParam O θ φ) / 2, ⟨by linarith, by linarith⟩, ?_⟩, h.axis_iff.mpr rfl⟩
    exact congrArg (chordPoint O θ φ) (by ring)

inductive Gate (O : Disk) (θ φ : ℝ) : Prop
  | proper (angle : θ ∈ Ioo 0 π) (crossing : Straddles O θ φ)
  | point (angle : θ = 0 ∨ θ = π) (forward : 0 < cos φ) (axis : y (visit O θ φ) = 0)

theorem point_gates {γ : ℝ} (hy : y O.center = O.radius * sin γ) (hγ : |γ| < π / 2) :
    Gate O 0 γ ∧ Gate O π (-γ) := by
  have hf := cos_pos_of_mem_Ioo (abs_lt.mp hγ)
  exact ⟨.point (.inl rfl) hf (by simp [visit, y_chordPoint, halfWidth, hy]),
    .point (.inr rfl) (by rwa [cos_neg]) (by simp [visit, y_chordPoint, halfWidth, hy])⟩

theorem Gate.angle (h : Gate O θ φ) : θ ∈ Icc 0 π := by
  rcases h with ⟨hθ, _⟩ | ⟨rfl | rfl, _, _⟩
  · exact Ioo_subset_Icc_self hθ
  · exact left_mem_Icc.mpr pi_pos.le
  · exact right_mem_Icc.mpr pi_pos.le

theorem Gate.cos_pos (h : Gate O θ φ) : 0 < cos φ := by
  rcases h with ⟨hθ, hs⟩ | ⟨_, hf, _⟩
  · exact hs.cos_pos (Ioo_subset_Icc_self hθ)
  · exact hf

theorem Gate.param_mem (h : Gate O θ φ) : visitParam O θ φ ∈ Ioo (-1 : ℝ) 1 := by
  rcases h with ⟨_, hs⟩ | ⟨rfl | rfl, _, _⟩
  · exact hs.param_mem
  all_goals simp [visitParam, halfWidth]

theorem Gate.y_visit (h : Gate O θ φ) : y (visit O θ φ) = 0 := by
  rcases h with ⟨_, hs⟩ | ⟨_, _, hy⟩
  · exact hs.axis_iff.mpr rfl
  · exact hy

theorem tip_eq_visit_of_point (O : Disk) (φ : ℝ) (s : Side) (hθ : θ = 0 ∨ θ = π) :
    tip O θ φ s = visit O θ φ := by
  rcases hθ with rfl | rfl <;> simp [tip, visit, chordPoint, halfWidth]

theorem Straddles.height_pos (h : Straddles O θ φ) (s : Side) :
    0 < s.height (tip O θ φ s) := by
  cases s
  · exact h.1
  · exact neg_pos.mpr h.2

private theorem arc_height_pos (s : Side) (h : Gate O a φ) (hf : |φ| ≤ π / 2)
    (hle : |t| ≤ |tipAngle a φ s|)
    (hlt : a = 0 ∨ a = π → |t| < |tipAngle a φ s|) :
    0 < s.height (O.arcPoint s t) := by
  have hπ : |tipAngle a φ s| ≤ π := by
    obtain ⟨ha, ha'⟩ := h.angle
    obtain ⟨hφ, hφ'⟩ := abs_le.mp hf
    cases s <;> simp only [tipAngle, abs_le] <;> constructor <;> linarith
  rw [Disk.height_arcPoint, ← cos_abs t]
  rcases h with ⟨_, hs⟩ | ⟨ha, _, hy⟩
  · have hp := hs.height_pos s
    rw [tip_eq_arcPoint, Disk.height_arcPoint, ← cos_abs (tipAngle a φ s)] at hp
    exact hp.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ hle) O.radius_pos.le))
  · have hz := (s.height_eq_zero_iff _).mpr hy
    rw [← tip_eq_visit_of_point O φ s ha, tip_eq_arcPoint, Disk.height_arcPoint,
      ← cos_abs (tipAngle a φ s)] at hz
    exact hz.symm.trans_lt (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ (hlt ha)) O.radius_pos))

theorem straddles_between (ha : Gate O a φ) (hb : Gate O b ψ)
    (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2) (hat : a < θ) (htb : θ < b)
    (hl : |χ - φ| ≤ θ - a) (hr : |ψ - χ| ≤ b - θ)
    (hl₀ : a = 0 → |χ - φ| < θ - a) (hrπ : b = π → |ψ - χ| < b - θ) :
    Straddles O θ χ := by
  have pos (s : Side) : 0 < s.height (tip O θ χ s) := by
    rw [tip_eq_arcPoint]
    rcases le_total (tipAngle θ χ s) 0 with hn | hp
    · have hle := tip_order_iff.mpr hl s
      apply arc_height_pos s ha hφ
      · rw [abs_of_nonpos hn, abs_of_nonpos (hle.trans hn)]
        exact neg_le_neg hle
      · intro he
        have hv := abs_lt.mp (hl₀ (he.resolve_right (by linarith [hb.angle.2])))
        rw [abs_of_nonpos hn, abs_of_nonpos (hle.trans hn)]
        cases s <;> simp only [tipAngle] <;> linarith [hv.1, hv.2]
    · have hle := tip_order_iff.mpr hr s
      apply arc_height_pos s hb hψ
      · rwa [abs_of_nonneg hp, abs_of_nonneg (hp.trans hle)]
      · intro he
        have hv := abs_lt.mp (hrπ (he.resolve_left (by linarith [ha.angle.1])))
        rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans hle)]
        cases s <;> simp only [tipAngle] <;> linarith [hv.1, hv.2]
  exact ⟨pos upper, neg_pos.mp (pos lower)⟩

theorem gate_between (ha : Gate O a φ) (hb : Gate O b ψ)
    (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2) (hat : a < θ) (htb : θ < b)
    (hl : |χ - φ| ≤ θ - a) (hr : |ψ - χ| ≤ b - θ)
    (hl₀ : a = 0 → |χ - φ| < θ - a) (hrπ : b = π → |ψ - χ| < b - θ) :
    Gate O θ χ ∧ |χ| < π / 2 := by
  have ht := Gate.proper ⟨ha.angle.1.trans_lt hat, htb.trans_le hb.angle.2⟩
    (straddles_between ha hb hφ hψ hat htb hl hr hl₀ hrπ)
  have hχ : |χ| ≤ π := by
    have h₁ := abs_sub_le χ φ 0
    have h₂ := abs_sub_le 0 ψ χ
    simp only [sub_zero, zero_sub, abs_neg] at h₁ h₂
    linarith only [ha.angle.1, hb.angle.2, hφ, hψ, hl, hr, h₁, h₂]
  refine ⟨ht, lt_of_not_ge fun hn => ?_⟩
  have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le hχ hn
  rw [cos_abs, cos_pi_div_two] at hc
  exact ht.cos_pos.not_ge hc

theorem turn_lt_of_terminal (ha : Gate O a φ) (hb : Gate O π ψ) (hab : a < π)
    (hd : |ψ - φ| ≤ π - a) : |ψ - φ| < π - a := by
  refine hd.lt_of_ne fun he => ?_
  have ht := (abs_eq (sub_nonneg.mpr hab.le)).mp he
  rcases ha with ⟨_, hs⟩ | ⟨hangle, hf, _⟩
  · obtain ⟨s, heq⟩ : ∃ s, tipAngle a φ s = tipAngle π ψ s := by
      rcases ht with ht | ht
      · exact ⟨upper, by simp only [tipAngle]; linarith⟩
      · exact ⟨lower, by simp only [tipAngle]; linarith⟩
    have hp := hs.height_pos s
    rw [tip_eq_arcPoint, heq, ← tip_eq_arcPoint, tip_eq_visit_of_point O ψ s (Or.inr rfl),
      (s.height_eq_zero_iff _).mpr hb.y_visit] at hp
    exact lt_irrefl _ hp
  · have ha₀ := hangle.resolve_right hab.ne
    have hcos : cos ψ = -cos φ := by
      rcases ht with ht | ht
      · rw [show ψ = φ + π by linarith, cos_add_pi]
      · rw [show ψ = φ - π by linarith, cos_sub_pi]
    linarith only [hf, hb.cos_pos, hcos]

theorem chord_projection (O : Disk) (b ψ t φ : ℝ) :
    (x O.center - x (chordPoint O b ψ t)) * cos φ +
      (y O.center - y (chordPoint O b ψ t)) * sin φ =
        O.radius * (cos b * cos (ψ - φ) + sin b * (t * sin (ψ - φ))) := by
  rw [x_chordPoint, y_chordPoint, halfWidth, cos_sub, sin_sub]
  ring

private theorem projection_lt {δ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π)
    (hd : |δ| ≤ b - a) (hend : b = π → |δ| < b - a) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    cos b * cos δ + sin b * (t * sin δ) < cos a := by
  have hπ : |δ| ≤ π := by linarith
  have hcos : cos (b - |δ|) = cos b * cos δ + sin b * |sin δ| := by
    rw [cos_sub, cos_abs, abs_sin_eq_sin_abs_of_abs_le_pi hπ]
  have hmul : t * sin δ ≤ |t| * |sin δ| := (le_abs_self _).trans_eq (abs_mul _ _)
  have ht' := abs_lt.mpr ht
  rcases hd.lt_or_eq with hd | hd
  · have hc := cos_lt_cos_of_nonneg_of_le_pi ha
      (sub_le_self b (abs_nonneg δ) |>.trans hb) (by linarith)
    rw [hcos] at hc
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hmul.trans (mul_le_of_le_one_left (abs_nonneg _) ht'.le))
      (sin_nonneg_of_nonneg_of_le_pi (ha.trans hab.le) hb))) hc
  · have hb' := hb.lt_of_ne fun he => (hend he).ne hd
    have hs : 0 < |sin δ| := by
      rw [abs_sin_eq_sin_abs_of_abs_le_pi hπ]
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show a = b - |δ| by linarith, hcos]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      (hmul.trans_lt (mul_lt_of_lt_one_left hs ht'))
      (sin_pos_of_pos_of_lt_pi (ha.trans_lt hab) hb'))

theorem visit_lt (ha : Gate O a φ) (hb : Gate O b ψ) (hab : a < b)
    (hd : |ψ - φ| ≤ b - a) : x (visit O a φ) < x (visit O b ψ) := by
  have hend : b = π → |ψ - φ| < b - a := by
    rintro rfl
    exact turn_lt_of_terminal ha hb hab hd
  have hp := mul_lt_mul_of_pos_left
    (projection_lt ha.angle.1 hab hb.angle.2 hd hend hb.param_mem) O.radius_pos
  have h₁ := chord_projection O a φ (visitParam O a φ) φ
  have h₂ := chord_projection O b ψ (visitParam O b ψ) φ
  rw [← visit, ha.y_visit, sub_self, cos_zero, sin_zero] at h₁
  rw [← visit, hb.y_visit] at h₂
  apply lt_of_mul_lt_mul_right _ ha.cos_pos.le
  linarith only [hp, h₁, h₂]

theorem dist_visit_eq (ha : Gate O a φ) (hb : Gate O b ψ) (hd : |ψ - φ| ≤ b - a) :
    dist (visit O a φ) (visit O b ψ) = x (visit O b ψ) - x (visit O a φ) := by
  have hx : x (visit O a φ) ≤ x (visit O b ψ) := by
    rcases (sub_nonneg.mp ((abs_nonneg _).trans hd)).lt_or_eq with hab | rfl
    · exact (visit_lt ha hb hab hd).le
    · rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hd
      rw [hd]
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hx)).mp
  rw [dist_sq_coordinates, ha.y_visit, hb.y_visit]
  ring

theorem mean_eq (O : Disk) (a φ b ψ : ℝ) :
    (O.radius * (tipAngle b ψ upper - tipAngle a φ upper) +
      O.radius * (tipAngle b ψ lower - tipAngle a φ lower)) / 2 = O.radius * (b - a) := by
  simp only [tipAngle]
  ring

def reflected (O : Disk) : Disk := ⟨!₂[x O.center, -y O.center], O.radius, O.radius_pos⟩

def reversed (O : Disk) : Disk := ⟨-O.center, O.radius, O.radius_pos⟩

theorem visitParam_reflected (O : Disk) (θ φ : ℝ) :
    visitParam (reflected O) θ (-φ) = -visitParam O θ φ := by
  simp [visitParam, halfWidth, reflected, y]
  ring

theorem visitParam_reversed (O : Disk) (θ φ : ℝ) :
    visitParam (reversed O) (π - θ) φ = -visitParam O θ φ := by
  simp [visitParam, halfWidth, reversed, y, sin_pi_sub, cos_pi_sub]
  ring

theorem x_visit_reflected (O : Disk) (θ φ : ℝ) :
    x (visit (reflected O) θ (-φ)) = x (visit O θ φ) := by
  rw [visit, visit, x_chordPoint, x_chordPoint, visitParam_reflected]
  simp [halfWidth, reflected, x]

theorem x_visit_reversed (O : Disk) (θ φ : ℝ) :
    x (visit (reversed O) (π - θ) φ) = -x (visit O θ φ) := by
  rw [visit, visit, x_chordPoint, x_chordPoint, visitParam_reversed]
  simp [halfWidth, reversed, x, sin_pi_sub, cos_pi_sub]
  ring

theorem Gate.reflect (h : Gate O θ φ) : Gate (reflected O) θ (-φ) := by
  have flip (u : ℝ) :
      y (chordPoint (reflected O) θ (-φ) u) = -y (chordPoint O θ φ (-u)) := by
    rw [y_chordPoint, y_chordPoint]
    simp [halfWidth, reflected, y]
    ring
  rcases h with ⟨hθ, hs⟩ | ⟨hθ, hf, hy⟩
  · apply Gate.proper hθ
    simpa [Straddles, tip, flip, and_comm] using hs
  · refine .point hθ (by rwa [cos_neg]) ?_
    rw [visit, flip, visitParam_reflected, neg_neg, ← visit, hy, neg_zero]

theorem Gate.reverse (h : Gate O θ φ) : Gate (reversed O) (π - θ) φ := by
  have flip (u : ℝ) :
      y (chordPoint (reversed O) (π - θ) φ u) = -y (chordPoint O θ φ (-u)) := by
    rw [y_chordPoint, y_chordPoint]
    simp [halfWidth, reversed, y, sin_pi_sub, cos_pi_sub]
    ring
  rcases h with ⟨hθ, hs⟩ | ⟨hθ, hf, hy⟩
  · apply Gate.proper ⟨sub_pos.mpr hθ.2, sub_lt_self _ hθ.1⟩
    simpa [Straddles, tip, flip, and_comm] using hs
  · refine .point (by rcases hθ with rfl | rfl <;> simp) hf ?_
    rw [visit, flip, visitParam_reversed, neg_neg, ← visit, hy, neg_zero]

end DelaunayStretch.SignedCircleCosts
