import DelaunayChains.SaturatedGates.SignedMoves

noncomputable section
namespace DelaunayChains.SaturatedGates.SignedState
open Interfaces ODEModel Real Set

variable {σ : Bool} {γ φ η θ θ' h U : ℝ}

private theorem sin_lt_iff {x z : ℝ} (hx : x ∈ Icc (-(π / 2)) (π / 2))
    (hz : z ∈ Ioo (-(π / 2)) (3 * π / 2)) :
    sin x < sin z ↔ x < z ∧ x < π - z := by
  rcases le_total z (π / 2) with he | he
  · rw [strictMonoOn_sin.lt_iff_lt hx ⟨hz.1.le, he⟩]
    exact ⟨fun h => ⟨h, by linarith⟩, And.left⟩
  · have hm : π - z ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hz.2], by linarith⟩
    rw [← sin_pi_sub z, strictMonoOn_sin.lt_iff_lt hx hm]
    exact ⟨fun h => ⟨by linarith, h⟩, And.right⟩

theorem valid_iff_straddle {s : SignedState} (hγ : γ ∈ Icc (-(π / 2)) (π / 2))
    (hφ : |s.φ| < L_pi2) (hθ : s.θ ∈ Ioo 0 π) :
    s.Valid γ ↔ -sin γ < sin (s.θ - s.φ) ∧ sin γ < sin (s.θ + s.φ) := by
  obtain ⟨ha, hb⟩ := abs_lt.mp hφ
  unfold L_pi2 at ha hb
  obtain ⟨hc, hd⟩ := hθ
  have hn : -γ ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hm : s.θ - s.φ ∈ Ioo (-(π / 2)) (3 * π / 2) := ⟨by linarith, by linarith⟩
  have hp : s.θ + s.φ ∈ Ioo (-(π / 2)) (3 * π / 2) := ⟨by linarith, by linarith⟩
  rw [← sin_neg, sin_lt_iff hn hm, sin_lt_iff hγ hp, valid_iff]
  unfold qPlus qMinus
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

def onPencil (σ : Bool) (φ θ : ℝ) : SignedState :=
  ⟨σ, φ + (if σ then 1 else -1) * sin θ, θ⟩

@[simp] theorem φ_onPencil : (onPencil σ φ θ).φ = φ := by simp [onPencil, SignedState.φ]

def pencilGamma (φ η θ : ℝ) : ℝ := arcsin (η * sin θ + cos θ * sin φ)

theorem pencil_valid (σ : Bool) (hφ : |φ| < L_pi2) (hη : |η| < cos φ) (ht : θ ∈ Ioo 0 π) :
    (onPencil σ φ θ).Valid (pencilGamma φ η θ) ∧
    sin (pencilGamma φ η θ) = η * sin θ + cos θ * sin φ := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have ha : -(η * sin θ + cos θ * sin φ) < sin (θ - φ) := by
    rw [sin_sub]
    linarith [mul_lt_mul_of_pos_right (abs_lt.mp hη).1 hs]
  have hb : η * sin θ + cos θ * sin φ < sin (θ + φ) := by
    rw [sin_add]
    linarith [mul_lt_mul_of_pos_right (abs_lt.mp hη).2 hs]
  have he : sin (pencilGamma φ η θ) = η * sin θ + cos θ * sin φ :=
    sin_arcsin (by linarith [sin_le_one (θ - φ)]) (hb.le.trans (sin_le_one _))
  refine ⟨?_, he⟩
  have hγ : pencilGamma φ η θ ∈ Icc (-(π / 2)) (π / 2) := arcsin_mem_Icc _
  rw [valid_iff_straddle (s := onPencil σ φ θ) hγ (by simpa using hφ) ht, φ_onPencil, he]
  exact ⟨ha, hb⟩

theorem δ_onPencil (ht : θ ∈ Ioo 0 π) :
    (onPencil σ φ θ).δ (h / sin θ) = (if σ then 1 else -1) * (2 * h) := by
  rw [δ_eq]
  change (if σ then 1 else -1) * (2 * (h / sin θ * sin θ)) = _
  rw [div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']

def pencilX (h θ : ℝ) : ℝ := h * (cos θ / sin θ)

theorem pencilX_strictAntiOn (hh : 0 < h) : StrictAntiOn (pencilX h) (Ioo 0 π) := by
  intro a ha b hb hab
  apply mul_lt_mul_of_pos_left _ hh
  rw [div_lt_div_iff₀ (sin_pos_of_pos_of_lt_pi hb.1 hb.2) (sin_pos_of_pos_of_lt_pi ha.1 ha.2)]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith [ha.1, hb.2])
  rw [sin_sub] at hs
  linarith

def pencilExpr (H : Potential) (U : ℝ) (σ : Bool) (φ η θ : ℝ) : ℝ :=
  let s := onPencil σ φ θ
  (L_pi2 - θ - H σ (pencilGamma φ η θ) s.ψ θ) / sin θ +
    U * (η * tan φ - (cos θ / sin θ) * cos φ)

def pencilW (H : Potential) (U : ℝ) (σ : Bool) (φ η h m θ : ℝ) : ℝ :=
  (onPencil σ φ θ).W H U (pencilGamma φ η θ) (h / sin θ)
    (m + pencilX h θ * cos φ) (m + h * η * tan φ)

theorem pencilW_eq (H : Potential) (m : ℝ) :
    pencilW H U σ φ η h m θ = h * pencilExpr H U σ φ η θ := by
  simp only [pencilW, W, pencilX, pencilExpr, onPencil]
  ring

theorem pencil_iff (H : Potential) (m : ℝ) (hh : 0 < h) :
    MonotoneOn (pencilExpr H U σ φ η) (Ioo 0 π) ↔
    ∀ ⦃a b⦄, a ∈ Ioo 0 π → b ∈ Ioo 0 π → pencilX h a < pencilX h b →
      pencilW H U σ φ η h m b ≤ pencilW H U σ φ η h m a := by
  constructor
  · intro hm a b ha hb hx
    rw [pencilW_eq, pencilW_eq, mul_le_mul_iff_of_pos_left hh]
    exact hm hb ha ((pencilX_strictAntiOn hh).lt_iff_gt ha hb |>.mp hx).le
  · intro hw a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    have he := hw hb ha (pencilX_strictAntiOn hh ha hb hab)
    rwa [pencilW_eq, pencilW_eq, mul_le_mul_iff_of_pos_left hh] at he

theorem pencil_le (K : SignedPotentialCriterion U) (σ : Bool) (m : ℝ)
    (hφ : |φ| < L_pi2) (hη : |η| < cos φ) (hh : 0 < h)
    (ha : θ ∈ Ioo 0 π) (hb : θ' ∈ Ioo 0 π) (hx : pencilX h θ < pencilX h θ') :
    pencilW K.H U σ φ η h m θ' ≤ pencilW K.H U σ φ η h m θ := by
  refine (pencil_iff K.H m hh).mp ?_ ha hb hx
  intro a ha' b hb' hab
  exact K.pencil σ φ η a b hφ hη ha'.1 hab hb'.2

end DelaunayChains.SaturatedGates.SignedState
