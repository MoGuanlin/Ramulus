import DelaunayDirect.EndRegions.HeightRectangle

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

structure IsTrialData (φ z ω : ℝ) : Prop where
  hφ : φ ∈ Icc 0 π
  hz : z ∈ Icc (-1) 1
  hω : ω ∈ Icc (-1) 1

def trialPoint (φ z ω t : ℝ) : PhysState :=
  ⟨φ, t, z * sin t, cos φ * cos t + ω * sin φ * sin t⟩

inductive IsClosedTrial : PhysState → PhysState → Prop where
  | mk {φ z ω a b : ℝ} (hp : IsTrialData φ z ω) (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
      IsClosedTrial (trialPoint φ z ω a) (trialPoint φ z ω b)

variable {φ z ω a b t w w' : ℝ} {s r : PhysState}

lemma continuous_trialPoint (φ z ω : ℝ) : Continuous (coordsOfState ∘ trialPoint φ z ω) := by
  unfold Function.comp coordsOfState trialPoint
  fun_prop

lemma IsTrialData.closed (hp : IsTrialData φ z ω) (ht : t ∈ Icc 0 π) :
    IsClosedState (trialPoint φ z ω t) := by
  have hs := sin_nonneg_of_mem_Icc ht
  have h := mul_nonneg (sin_nonneg_of_mem_Icc hp.hφ) hs
  refine ⟨hp.hφ, ht, abs_label_mul_sin hp.hz hs, ?_⟩
  dsimp only [trialPoint]
  rw [cos_add, cos_sub, mul_assoc ω, mem_Icc]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hp.hω.1 h]
  · exact add_le_add_right (mul_le_of_le_one_left h hp.hω.2) _

lemma IsClosedTrial.angle_le (h : IsClosedTrial s r) : s.t ≤ r.t := by
  cases h with | mk _ _ hab _ => exact hab

theorem IsClosedTrial.of_physical (h : IsTrialStep w w' s r) : IsClosedTrial s r := by
  obtain ⟨_, hw', hs, hr, hφ, hab, hw, hd, hh⟩ := h
  obtain ⟨hφ₀, hφπ, ht₀, htπ, he, hl, hu⟩ := hs
  have ht := sin_pos_of_pos_of_lt_pi ht₀ htπ
  have hp := mul_pos (sin_pos_of_pos_of_lt_pi hφ₀ hφπ) ht
  let z := s.e / sin s.t
  let ω := (s.h - cos s.φ * cos s.t) / (sin s.φ * sin s.t)
  have data : IsTrialData s.φ z ω := by
    refine ⟨⟨hφ₀.le, hφπ.le⟩, (label_div_sin_mem_iff ht).mpr he, ?_⟩
    rw [cos_add] at hl
    rw [cos_sub] at hu
    rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith only [hl, hu]
  have transport {k x y : ℝ} (hx : k * sin s.t = x) (hy : w * x = w' * y) :
      k * sin r.t = y := by
    apply mul_left_cancel₀ hw'.ne'
    rw [mul_left_comm, ← hw, mul_left_comm, hx, hy]
  have hz : z * sin s.t = s.e := div_mul_cancel₀ _ ht.ne'
  have hω : ω * sin s.φ * sin s.t = s.h - cos s.φ * cos s.t := by
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
  have hsrc : trialPoint s.φ z ω s.t = s := by
    rw [trialPoint, hz, hω, add_sub_cancel]
  have hdst : trialPoint s.φ z ω r.t = r := by
    rw [trialPoint, transport hz hd, transport hω hh, hφ, add_sub_cancel]
  have hm := IsClosedTrial.mk data ht₀ hab hr.2.2.2.1
  rwa [hsrc, hdst] at hm

theorem isTrialStep_iff_closedTrial :
    IsTrialStep w w' s r ↔ 0 < w ∧ 0 < w' ∧ s.IsInterior ∧ r.IsInterior ∧
      w * sin s.t = w' * sin r.t ∧ IsClosedTrial s r := by
  constructor
  · intro h
    have hc := IsClosedTrial.of_physical h
    obtain ⟨hw, hw', hs, hr, _, _, he, _⟩ := h
    exact ⟨hw, hw', hs, hr, he, hc⟩
  · rintro ⟨hw, hw', hs, hr, he, h⟩
    cases h with
    | @mk φ z ω a b _ _ hab _ =>
      refine ⟨hw, hw', hs, hr, rfl, hab, he, ?_, ?_⟩
      · dsimp only [trialPoint] at he ⊢
        rw [mul_left_comm, he, mul_left_comm]
      · dsimp only [trialPoint] at he ⊢
        rw [add_sub_cancel_left, add_sub_cancel_left, mul_left_comm, he, mul_left_comm]

def trialI (C : ℝ) (K : PhysState → ℝ) (s : PhysState) : ℝ :=
  (s.t - P_pi2 + K s + C * cos s.t * sin s.φ) / sin s.t

lemma trialI_mono {C : ℝ} {K L : PhysState → ℝ} (ht : s.t ∈ Icc 0 π) (h : K s ≤ L s) :
    trialI C K s ≤ trialI C L s :=
  div_le_div_of_nonneg_right (add_le_add_left (add_le_add_right h _) _) (sin_nonneg_of_mem_Icc ht)

end DelaunayDirect.EndRegions
