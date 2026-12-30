import DelaunayDirect.WordTransfer.ReducedAndCap
import DelaunayDirect.WordTransfer.CapClosedCover
import DelaunayDirect.WordTransfer.CapTrialCurve

namespace DelaunayDirect.WordTransfer.Cap

open DirectModel Real Set

noncomputable section

def eval (H : ℝ → ℝ → ℝ → ℝ → ℝ) (s : Args) : ℝ :=
  H s.1 s.2.1 s.2.2.1 s.2.2.2

def domain : Set Args := {s | Omega s.1 s.2.1 s.2.2.1}

def sigma : Set Args := {s ∈ domain | |s.2.2.2 - s.2.1| ≤ sin s.2.2.1}

structure Pieces (H : ℝ → ℝ → ℝ → ℝ → ℝ) (ι : Type*) where
  Z : ι → Set Args
  formula : ι → ℝ → ℝ → ℝ → ℝ → ℝ
  closed : ∀ j, IsClosed (Z j)
  cover : ∀ s ∈ domain, ∃ j, s ∈ Z j
  agree : ∀ j, ∀ s ∈ domain, s ∈ Z j → eval (formula j) s = eval H s
  smooth : ∀ j, ∀ s ∈ domain, s ∈ Z j → ContDiffAt ℝ 1 (eval (formula j)) s
  continuous : ContinuousOn (eval H) domain

namespace TrialParams

variable {φ z a θ : ℝ} (p : TrialParams φ z a) (ht : θ ∈ Ioo 0 π)

include p ht

theorem curve_mem_domain : curve φ z a θ ∈ domain := p.angle_bounds ht

theorem curve_mem_sigma : curve φ z a θ ∈ sigma := by
  refine ⟨p.curve_mem_domain ht, ?_⟩
  change |φ + z * sin θ - φ| ≤ sin θ
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hs]
  exact mul_le_of_le_one_left hs.le p.label

end TrialParams

variable {ι : Type*} [Finite ι] {H : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem Pieces.trialMono_of_incident (P : Pieces H ι)
    (hd : ∀ {φ z a θ}, TrialParams φ z a → θ ∈ Ioo 0 π →
      ∀ j, curve φ z a θ ∈ P.Z j →
        ∃ d, HasDerivAt (expr (P.formula j) φ z a) d θ ∧ 0 ≤ d) :
    TrialMono H := by
  intro φ z a l r hp hp' hz ha hl hlr hr
  have p : TrialParams φ z a := ⟨⟨hp, hp'⟩, hz, ha⟩
  have sub : Icc l r ⊆ Ioo 0 π := fun _ ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
  have hdom : MapsTo (curve φ z a) (Icc l r) domain :=
    fun _ ht => p.curve_mem_domain (sub ht)
  have hcurve := continuous_curve φ z a
  have heval := P.continuous.comp hcurve.continuousOn hdom
  have hc : ContinuousOn (expr H φ z a) (Icc l r) := by
    have hnum : ContinuousOn (fun t => P_pi2 - t - (eval H ∘ curve φ z a) t -
        U0_cap * cos t * cos φ) (Icc l r) := by fun_prop
    exact hnum.div continuous_sin.continuousOn fun t ht =>
      (sin_pos_of_pos_of_lt_pi (sub ht).1 (sub ht).2).ne'
  refine monotoneOn_of_closed_cover hc (fun j => curve φ z a ⁻¹' P.Z j)
    (fun j => expr (P.formula j) φ z a) (fun j => (P.closed j).preimage hcurve)
    (fun _ ht => P.cover _ (hdom ht)) ?_ (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  intro j θ hθ hj
  refine ⟨?_, hd p (sub hθ) j hj⟩
  have he := P.agree j _ (hdom hθ) hj
  change (P_pi2 - θ - eval (P.formula j) (curve φ z a θ) - U0_cap * cos θ * cos φ) /
    sin θ = _
  rw [he]
  rfl

end

end DelaunayDirect.WordTransfer.Cap
