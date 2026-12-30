import DelaunayChains.Interfaces

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces ODEModel Real Set

structure SignedState where
  σ : Bool
  ψ : ℝ
  θ : ℝ

namespace SignedState

variable {s t u : SignedState} {γ θ θ' J : ℝ}

def φ (s : SignedState) : ℝ := s.ψ - (if s.σ then 1 else -1) * sin s.θ
def Valid (s : SignedState) (γ : ℝ) : Prop := SignedDomain s.σ γ s.ψ s.θ

def qPlus (s : SignedState) (γ : ℝ) : ℝ := s.θ + γ - s.φ
def qMinus (s : SignedState) (γ : ℝ) : ℝ := s.θ - γ + s.φ

theorem valid_iff : s.Valid γ ↔
    (0 < s.qPlus γ ∧ s.qPlus γ < π + 2 * γ) ∧
    (0 < s.qMinus γ ∧ s.qMinus γ < π - 2 * γ) := by
  change (|γ - s.φ| < s.θ ∧ s.θ < π - |γ + s.φ|) ↔ _
  rw [lt_sub_comm, abs_lt, abs_lt]
  unfold qPlus qMinus
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem Valid.bounds (hs : s.Valid γ) :
    |γ| < L_pi2 ∧ |s.φ| < L_pi2 ∧ s.θ ∈ Ioo 0 π := by
  change |γ - s.φ| < s.θ ∧ s.θ < π - |γ + s.φ| at hs
  rw [lt_sub_comm, abs_lt, abs_lt] at hs
  rw [abs_lt, abs_lt, L_pi2]
  rcases hs with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

def Ordered (s t : SignedState) : Prop := |t.φ - s.φ| ≤ t.θ - s.θ

theorem ordered_iff (γ : ℝ) : s.Ordered t ↔
    s.qPlus γ ≤ t.qPlus γ ∧ s.qMinus γ ≤ t.qMinus γ := by
  rw [Ordered, abs_le]
  unfold qPlus qMinus
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

theorem valid_between (hs : s.Valid γ) (ht : t.Valid γ) (h₁ : s.Ordered u)
    (h₂ : u.Ordered t) : u.Valid γ := by
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := valid_iff.mp hs
  obtain ⟨⟨_, hc⟩, ⟨_, hd⟩⟩ := valid_iff.mp ht
  obtain ⟨h₁a, h₁b⟩ := (ordered_iff γ).mp h₁
  obtain ⟨h₂a, h₂b⟩ := (ordered_iff γ).mp h₂
  exact valid_iff.mpr ⟨⟨ha.trans_le h₁a, h₂a.trans_lt hc⟩, hb.trans_le h₁b, h₂b.trans_lt hd⟩

theorem sin_gap (hx : 0 ≤ θ) (hy : θ' ≤ π) (h : θ < θ') :
    |sin θ' - sin θ| < θ' - θ := by
  obtain ⟨c, ⟨hc, hd⟩, he⟩ := exists_hasDerivAt_eq_slope sin cos h
    continuous_sin.continuousOn (fun x _ => hasDerivAt_sin x)
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi le_rfl (hd.le.trans hy) (hx.trans_lt hc)
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi (hx.trans hc.le) le_rfl (hd.trans_le hy)
  rw [cos_zero] at h₁
  rw [cos_pi] at h₂
  have ha := abs_lt.mpr ⟨h₂, h₁⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr h), div_lt_iff₀ (sub_pos.mpr h), one_mul] at ha
  exact ha

theorem strictMono_sub_sin : StrictMonoOn (fun x => x - sin x) (Icc 0 π) := by
  intro x hx y hy h
  linarith [(abs_lt.mp (sin_gap hx.1 hy.2 h)).2]

theorem strictMono_add_sin : StrictMonoOn (fun x => x + sin x) (Icc 0 π) := by
  intro x hx y hy h
  linarith [(abs_lt.mp (sin_gap hx.1 hy.2 h)).1]

theorem existsUnique_switch (hθ : θ ∈ Ioo 0 π) : ∃! J, IsSwitchForward θ J := by
  have ht := strictMono_add_sin (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr pi_pos.le) hθ.2
  simp only [sin_pi, add_zero] at ht
  have hm : θ + sin θ ∈ Ioo (θ - sin θ) (π - sin π) :=
    ⟨by linarith [sin_pos_of_pos_of_lt_pi hθ.1 hθ.2], by simpa using ht⟩
  obtain ⟨J, hJ, he⟩ := intermediate_value_Ioo hθ.2.le
    (continuous_id.sub continuous_sin).continuousOn hm
  refine ⟨J, ⟨hJ.1, hJ.2, he⟩, fun k hk => ?_⟩
  exact strictMono_sub_sin.injOn ⟨(hθ.1.trans hk.1).le, hk.2.1.le⟩
    ⟨(hθ.1.trans hJ.1).le, hJ.2.le⟩ (hk.2.2.trans he.symm)

theorem ordered_same (σ : Bool) (ψ : ℝ) (hx : 0 ≤ θ) (hy : θ' ≤ π) (h : θ ≤ θ') :
    Ordered ⟨σ, ψ, θ⟩ ⟨σ, ψ, θ'⟩ := by
  rcases h.eq_or_lt with rfl | h
  · simp [Ordered]
  have hs := abs_lt.mp (sin_gap hx hy h)
  cases σ <;> simp [Ordered, φ, abs_le] <;> constructor <;> linarith

theorem opposite_gap (σ : Bool) (ψ : ℝ) (hx : θ ∈ Ioo 0 π) (hy : θ' ∈ Ioo 0 π) :
    |φ ⟨!σ, ψ, θ'⟩ - φ ⟨σ, ψ, θ⟩| = sin θ' + sin θ := by
  have hp := add_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have he : φ ⟨!σ, ψ, θ'⟩ - φ ⟨σ, ψ, θ⟩ =
      (if σ then 1 else -1) * (sin θ' + sin θ) := by
    cases σ <;> simp [φ]
    ring
  rw [he, abs_mul, abs_of_pos hp]
  cases σ <;> simp

theorem ordered_opposite_iff (σ : Bool) (ψ : ℝ) (hx : θ ∈ Ioo 0 π)
    (hy : θ' ∈ Ioo 0 π) (hJ : IsSwitchForward θ J) :
    Ordered ⟨σ, ψ, θ⟩ ⟨!σ, ψ, θ'⟩ ↔ J ≤ θ' := by
  rw [Ordered, opposite_gap σ ψ hx hy, ← strictMono_sub_sin.le_iff_le
    ⟨(hx.1.trans hJ.1).le, hJ.2.1.le⟩ (Ioo_subset_Icc_self hy)]
  change sin θ' + sin θ ≤ θ' - θ ↔ J - sin J ≤ θ' - sin θ'
  rw [hJ.2.2]
  constructor <;> intro h <;> linarith

theorem switch_positions (σ : Bool) (ψ γ : ℝ) (hJ : IsSwitchForward θ J) :
    let s : SignedState := ⟨σ, ψ, θ⟩
    let t : SignedState := ⟨!σ, ψ, J⟩
    if σ then s.qPlus γ = t.qPlus γ ∧ s.qMinus γ < t.qMinus γ
    else s.qPlus γ < t.qPlus γ ∧ s.qMinus γ = t.qMinus γ := by
  cases σ <;> simp [qPlus, qMinus, φ] <;> constructor <;> linarith [hJ.1, hJ.2.2]

abbrev Potential := Bool → ℝ → ℝ → ℝ → ℝ

theorem ordered_tests_iff (H : Potential) :
    ((∀ σ γ ψ a b, SignedDomain σ γ ψ a → SignedDomain σ γ ψ b → a ≤ b →
        H σ γ ψ a ≤ H σ γ ψ b) ∧
     (∀ σ γ ψ a b, 0 < a → a < π → IsSwitchForward a b →
        SignedDomain σ γ ψ a → SignedDomain (!σ) γ ψ b → H σ γ ψ a ≤ H (!σ) γ ψ b)) ↔
    ∀ {s t : SignedState} {γ}, s.Valid γ → t.Valid γ → s.Ordered t → s.ψ = t.ψ →
      H s.σ γ s.ψ s.θ ≤ H t.σ γ t.ψ t.θ := by
  constructor
  · rintro ⟨hone, hswitch⟩ s t γ hs ht ho hψ
    obtain ⟨σ, ψ, θ⟩ := s
    obtain ⟨τ, ψ', θ'⟩ := t
    change ψ = ψ' at hψ
    subst ψ'
    by_cases he : τ = σ
    · subst τ
      exact hone σ γ ψ θ θ' hs ht (sub_nonneg.mp ((abs_nonneg _).trans ho))
    have he' := Bool.eq_not_of_ne he
    subst τ
    have hx := hs.bounds.2.2
    have hy := ht.bounds.2.2
    obtain ⟨J, hJ, _⟩ := existsUnique_switch hx
    have hj : J ∈ Ioo 0 π := ⟨hx.1.trans hJ.1, hJ.2.1⟩
    have hle := (ordered_opposite_iff σ ψ hx hy hJ).mp ho
    have hm := valid_between hs ht ((ordered_opposite_iff σ ψ hx hj hJ).mpr le_rfl)
      (ordered_same (!σ) ψ hj.1.le hy.2.le hle)
    exact (hswitch σ γ ψ θ J hx.1 hx.2 hJ hs hm).trans (hone _ γ ψ J θ' hm ht hle)
  · intro h
    constructor
    · intro σ γ ψ a b ha hb hab
      have hs : Valid ⟨σ, ψ, a⟩ γ := ha
      have ht : Valid ⟨σ, ψ, b⟩ γ := hb
      exact h hs ht (ordered_same σ ψ hs.bounds.2.2.1.le ht.bounds.2.2.2.le hab) rfl
    · intro σ γ ψ a b ha ha' hJ hs ht
      have hb : b ∈ Ioo 0 π := ⟨ha.trans hJ.1, hJ.2.1⟩
      have ho := (ordered_opposite_iff σ ψ ⟨ha, ha'⟩ hb hJ).mpr le_rfl
      exact @h ⟨σ, ψ, a⟩ ⟨!σ, ψ, b⟩ γ hs ht ho rfl

end SignedState
end DelaunayChains.SaturatedGates
