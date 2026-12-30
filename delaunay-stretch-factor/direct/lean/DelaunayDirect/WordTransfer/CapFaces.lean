import DelaunayDirect.WordTransfer.WordPassage

namespace DelaunayDirect.WordTransfer

open DirectModel Real

noncomputable section

variable {s s' : PhysState}

theorem interior_angles (hs : s.IsInterior) :
    0 < arccos s.h ∧ arccos s.h < π ∧ |s.φ - s.t| < arccos s.h ∧
    arccos s.h < s.φ + s.t ∧ s.φ + s.t < 2 * π - arccos s.h := by
  obtain ⟨hp, hp', ht, ht', _, hlo, hhi⟩ := hs
  have hmin := (neg_one_le_cos _).trans_lt hlo
  have hmax := hhi.trans_le (cos_le_one _)
  have hcos := cos_arccos hmin.le hmax.le
  have lower (x : ℝ) (hx : 0 ≤ x) (h : cos x < s.h) : arccos s.h < x := by
    by_contra! hle
    exact h.not_ge (hcos ▸ cos_le_cos_of_nonneg_of_le_pi hx (arccos_le_pi _) hle)
  refine ⟨arccos_pos.mpr hmax, arccos_lt_pi.mpr hmin, ?_, lower _ (add_pos hp ht).le hlo, ?_⟩
  · have hlt := arccos_lt_arccos hmin.le hhi (cos_le_one _)
    rw [← cos_abs, arccos_cos (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))] at hlt
    exact hlt
  · have hlt := lower (2 * π - (s.φ + s.t)) (by linarith) (by rw [cos_two_pi_sub]; exact hlo)
    linarith

namespace Cap

def Omega (γ φ θ : ℝ) : Prop := |γ - φ| < θ ∧ θ < π - |γ + φ|

theorem mem_omega (hs : s.IsInterior) :
    Omega (arcsin s.h) (s.φ - P_pi2) (π - s.t) := by
  obtain ⟨_, _, hd, hlo, hhi⟩ := interior_angles hs
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  rw [Omega, P_pi2, arcsin_eq_pi_div_two_sub_arccos, lt_sub_comm (a := π - s.t),
    sub_sub_cancel, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

structure FaceBounds (H : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  lip : ∀ γ φ θ ψ₁ ψ₂, |γ - φ| < θ → θ < π - |γ + φ| →
    |H γ φ θ ψ₂ - H γ φ θ ψ₁| ≤ |ψ₂ - ψ₁|
  mono : ∀ γ φ₁ θ₁ φ₂ θ₂ ψ,
    |γ - φ₁| < θ₁ → θ₁ < π - |γ + φ₁| →
    |γ - φ₂| < θ₂ → θ₂ < π - |γ + φ₂| →
    |φ₂ - φ₁| ≤ θ₂ - θ₁ → H γ φ₁ θ₁ ψ ≤ H γ φ₂ θ₂ ψ
  entry : ∀ γ φ θ, |γ - φ| < θ → θ < π - |γ + φ| →
    P_pi2 - U0_cap * cos γ ≤ H γ φ θ γ
  exit : ∀ γ φ θ, |γ - φ| < θ → θ < π - |γ + φ| →
    H γ φ θ (-γ) ≤ U0_cap * cos γ - P_pi2

theorem faceBounds_of_cert (d : PreliminaryCap) : FaceBounds d.H_cap :=
  ⟨d.hH_lip_psi, d.hH_face_mono, d.hH_ends_in, d.hH_ends_out⟩

variable {H : ℝ → ℝ → ℝ → ℝ → ℝ}

def offset (H : ℝ → ℝ → ℝ → ℝ → ℝ) (s : PhysState) : ℝ :=
  if s.t = π then P_pi2 - U0_cap * cos (arcsin s.h)
  else if s.t = 0 then U0_cap * cos (arcsin s.h) - P_pi2
  else H (arcsin s.h) (s.φ - P_pi2) (π - s.t) (s.alpha - P_pi2)

def price (H : ℝ → ℝ → ℝ → ℝ → ℝ) (s : PhysState) : ℝ := s.t - P_pi2 - offset H s

private theorem offset_entry (hs : s.IsEntry) :
    offset H s = P_pi2 - U0_cap * cos (arcsin s.h) := by
  rw [offset, ite_eq_left hs.2.2.1]

private theorem offset_exit (hs : s.IsExit) :
    offset H s = U0_cap * cos (arcsin s.h) - P_pi2 := by
  rw [offset, hs.2.2.1, ite_eq_right pi_ne_zero.symm, ite_eq_left rfl]

theorem offset_interior (hs : s.IsInterior) :
    offset H s = H (arcsin s.h) (s.φ - P_pi2) (π - s.t) (s.alpha - P_pi2) := by
  rw [offset, ite_eq_right hs.2.2.2.1.ne, ite_eq_right hs.2.2.1.ne']

private theorem entry_data (hs : s.IsEntry) :
    s.alpha - P_pi2 = arcsin s.h ∧ cos (arcsin s.h) = sin s.φ ∧ |arcsin s.h| < P_pi2 := by
  obtain ⟨hp, hp', _, he, hh⟩ := hs
  have hg : arcsin s.h = s.φ - π / 2 :=
    arcsin_eq_of_sin_eq ((sin_sub_pi_div_two _).trans hh.symm) (by constructor <;> linarith)
  rw [hg, PhysState.alpha, he, add_zero, P_pi2, cos_sub_pi_div_two]
  exact ⟨rfl, rfl, abs_lt.mpr (by constructor <;> linarith)⟩

private theorem exit_data (hs : s.IsExit) :
    s.alpha - P_pi2 = -arcsin s.h ∧ cos (arcsin s.h) = sin s.φ := by
  obtain ⟨hp, hp', _, he, hh⟩ := hs
  have hg : arcsin s.h = π / 2 - s.φ :=
    arcsin_eq_of_sin_eq ((sin_pi_div_two_sub _).trans hh.symm) (by constructor <;> linarith)
  rw [hg, PhysState.alpha, he, add_zero, P_pi2, cos_pi_div_two_sub]
  exact ⟨by ring, rfl⟩

theorem price_entry (hs : s.IsEntry) : price H s = U0_cap * sin s.φ := by
  rw [price, offset_entry hs, (entry_data hs).2.1, hs.2.2.1, P_pi2]
  ring

theorem price_exit (hs : s.IsExit) : price H s = -U0_cap * sin s.φ := by
  rw [price, offset_exit hs, (exit_data hs).2, hs.2.2.1]
  ring

theorem face (hf : FaceBounds H) (h : IsFaceStep s s') :
    faceGain s s' + price H s' ≤ price H s := by
  obtain ⟨hs, hs', hh, hg⟩ := h
  have hγ := congrArg arcsin hh
  have ht := (abs_nonneg _).trans hg
  suffices hle : offset H s - offset H s' ≤ |s'.alpha - s.alpha| by
    unfold faceGain price
    linarith only [hle]
  have via {γ φ θ : ℝ} (hd : Omega γ φ θ)
      (hin : offset H s ≤ H γ φ θ (s.alpha - P_pi2))
      (hout : H γ φ θ (s'.alpha - P_pi2) ≤ offset H s') :
      offset H s - offset H s' ≤ |s'.alpha - s.alpha| := by
    have hl := (abs_sub_le_iff.mp
      (hf.lip γ φ θ (s.alpha - P_pi2) (s'.alpha - P_pi2) hd.1 hd.2)).2
    rw [sub_sub_sub_cancel_right] at hl
    exact (sub_le_sub hin hout).trans hl
  rcases hs with he | hx | hi <;> rcases hs' with he' | hx' | hi'
  · rw [offset_entry he, offset_entry he', hγ, sub_self]
    exact abs_nonneg _
  · have hd : Omega (arcsin s.h) 0 P_pi2 := by
      have ha := (entry_data he).2.2
      rw [Omega, sub_zero, add_zero]
      exact ⟨ha, by unfold P_pi2 at *; linarith only [ha]⟩
    apply via hd
    · rw [offset_entry he, (entry_data he).1]
      exact hf.entry _ _ _ hd.1 hd.2
    · rw [offset_exit hx', (exit_data hx').1, ← hγ]
      exact hf.exit _ _ _ hd.1 hd.2
  · have hd := mem_omega hi'
    apply via hd _ (offset_interior hi').ge
    rw [offset_entry he, (entry_data he).1, hγ]
    exact hf.entry _ _ _ hd.1 hd.2
  · linarith only [ht, hx.2.2.1, he'.2.2.1, pi_pos]
  · rw [offset_exit hx, offset_exit hx', hγ, sub_self]
    exact abs_nonneg _
  · linarith only [ht, hx.2.2.1, hi'.2.2.1]
  · linarith only [ht, hi.2.2.2.1, he'.2.2.1]
  · have hd := mem_omega hi
    apply via hd (offset_interior hi).le
    rw [offset_exit hx', (exit_data hx').1, ← hγ]
    exact hf.exit _ _ _ hd.1 hd.2
  · have hd := mem_omega hi
    have hd' := mem_omega hi'
    rw [hγ] at hd
    apply via hd' _ (offset_interior hi').ge
    rw [offset_interior hi, hγ]
    apply hf.mono _ _ _ _ _ _ hd.1 hd.2 hd'.1 hd'.2
    rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]

end Cap

end

end DelaunayDirect.WordTransfer
