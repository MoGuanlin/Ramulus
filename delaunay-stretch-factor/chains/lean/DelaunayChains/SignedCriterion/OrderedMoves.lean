import DelaunayChains.SignedCriterion.ForwardSwitch
import DelaunayChains.SignedCriterion.GateOrder

noncomputable section

namespace DelaunayChains.SignedCriterion.Gate
open Real Side Ladder Interfaces ODEModel

variable (G G' : Gate) {O : Disk} {σ τ : Bool} {U : ℝ}

def W (U : ℝ) (H : Bool → ℝ → ℝ → ℝ → ℝ) (O : Disk) (σ : Bool) : ℝ :=
  O.radius * (L_pi2 - G.theta O - H σ (gamma O) (G.psi O σ) (G.theta O)) +
    U * (G.crossingX - x O.center)

def alpha (O : Disk) : ℝ := O.radius * (O.arcPos upper G'.a - O.arcPos upper G.a)
def beta (O : Disk) : ℝ := O.radius * (O.arcPos lower G'.b - O.arcPos lower G.b)

theorem alpha_eq (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G.alpha G' O = O.radius * (G'.theta O - G.theta O - G'.phi + G.phi) := by
  rw [alpha, G.arcPos_upper hG, G'.arcPos_upper hG']
  ring

theorem beta_eq (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G.beta G' O = O.radius * (G'.theta O - G.theta O + G'.phi - G.phi) := by
  rw [beta, G.arcPos_lower hG, G'.arcPos_lower hG']
  ring

theorem mean_eq (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    (G.alpha G' O + G.beta G' O) / 2 = O.radius * (G'.theta O - G.theta O) := by
  rw [G.alpha_eq G' hG hG', G.beta_eq G' hG hG']
  ring

theorem unclipped_iff_psi_eq (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G'.delta τ = G.delta σ + (G.alpha G' O - G.beta G' O) ↔ G'.psi O τ = G.psi O σ := by
  rw [G.psi_eq hG, G'.psi_eq hG', G.alpha_eq G' hG hG', G.beta_eq G' hG hG']
  have hr := O.radius_pos.ne'
  field_simp
  constructor <;> intro h <;> linarith only [h]

private theorem phi_of_psi {ψ : ℝ} (he : G.psi O σ = ψ) :
    ψ - signValue σ * sin (G.theta O) = G.phi := by
  rw [← he, psi, add_sub_cancel_right]

theorem same_sign_move (hG : G.OnCircle O) (hG' : G'.OnCircle O)
    (he : G'.psi O σ = G.psi O σ) (hle : G.theta O ≤ G'.theta O) :
    G.Ordered G' O ∧ G'.delta σ = G.delta σ + (G.alpha G' O - G.beta G' O) ∧
      (G.theta O = G'.theta O → G = G') := by
  have hid (ht : G.theta O = G'.theta O) : G = G' :=
    (existsUnique_gate_on (O := O) (G.signedDomain hG σ)).unique
      ⟨hG, rfl, rfl⟩ ⟨hG', he, ht.symm⟩
  refine ⟨?_, (G.unclipped_iff_psi_eq G' hG hG').mpr he, hid⟩
  rcases hle.eq_or_lt with ht | ht
  · rw [hid ht]
    exact ⟨le_rfl, le_rfl⟩
  have h := same_sign_order_lt σ (G.psi O σ) (G.theta_mem hG) (G'.theta_mem hG') ht
  rw [G'.phi_of_psi he, G.phi_of_psi (O := O) (σ := σ) rfl] at h
  exact (G.ordered_iff G' hG hG').mpr h.le

theorem switch_move (hG : G.OnCircle O) (hG' : G'.OnCircle O)
    (he : G'.psi O (!σ) = G.psi O σ) (hJ : IsSwitchForward (G.theta O) (G'.theta O)) :
    G.Ordered G' O ∧ G'.delta (!σ) = G.delta σ + (G.alpha G' O - G.beta G' O) ∧
      (G.alpha G' O = 0 ∨ G.beta G' O = 0) ∧ 0 < G.alpha G' O + G.beta G' O := by
  have h := switch_order_eq σ (G.psi O σ) (G.theta_mem hG) hJ
  rw [G'.phi_of_psi he, G.phi_of_psi (O := O) (σ := σ) rfl] at h
  refine ⟨(G.ordered_iff G' hG hG').mpr h.le, (G.unclipped_iff_psi_eq G' hG hG').mpr he, ?_, ?_⟩
  · rw [G.alpha_eq G' hG hG', G.beta_eq G' hG hG']
    rcases (abs_eq (sub_nonneg.mpr hJ.1.le)).mp h with h | h
    · exact Or.inl (mul_eq_zero_of_right _ (by linarith only [h]))
    · exact Or.inr (mul_eq_zero_of_right _ (by linarith only [h]))
  · linarith only [G.mean_eq G' hG hG', mul_pos O.radius_pos (sub_pos.mpr hJ.1)]

theorem move_identity (U : ℝ) (H : Bool → ℝ → ℝ → ℝ → ℝ) (hG : G.OnCircle O) (hG' : G'.OnCircle O)
    (hδ : G'.delta τ = G.delta σ + (G.alpha G' O - G.beta G' O)) :
    (G.alpha G' O + G.beta G' O) / 2 - U * (G'.crossingX - G.crossingX) +
        G'.W U H O τ - G.W U H O σ =
      O.radius * (H σ (gamma O) (G.psi O σ) (G.theta O) -
        H τ (gamma O) (G.psi O σ) (G'.theta O)) := by
  rw [G.mean_eq G' hG hG', W, W, (G.unclipped_iff_psi_eq G' hG hG').mp hδ]
  ring

theorem move_le_iff (U : ℝ) (H : Bool → ℝ → ℝ → ℝ → ℝ) (hG : G.OnCircle O) (hG' : G'.OnCircle O)
    (hδ : G'.delta τ = G.delta σ + (G.alpha G' O - G.beta G' O)) :
    (G.alpha G' O + G.beta G' O) / 2 - U * (G'.crossingX - G.crossingX) +
      G'.W U H O τ ≤ G.W U H O σ ↔
    H σ (gamma O) (G.psi O σ) (G.theta O) ≤ H τ (gamma O) (G.psi O σ) (G'.theta O) := by
  rw [← sub_nonpos, G.move_identity G' U H hG hG' hδ, mul_sub, sub_nonpos,
    mul_le_mul_iff_right₀ O.radius_pos]

theorem ordered_move_le (crit : SignedPotentialCriterion U)
    (hG : G.OnCircle O) (hG' : G'.OnCircle O) (ho : G.Ordered G' O)
    (hδ : G'.delta τ = G.delta σ + (G.alpha G' O - G.beta G' O)) :
    (G.alpha G' O + G.beta G' O) / 2 - U * (G'.crossingX - G.crossingX) +
      G'.W U crit.H O τ ≤ G.W U crit.H O σ := by
  have he := (G.unclipped_iff_psi_eq G' hG hG').mp hδ
  have hs' := G'.signedDomain hG' τ
  rw [he] at hs'
  rw [G.move_le_iff G' U crit.H hG hG' hδ]
  apply H_le_of_ordered crit (G.signedDomain hG σ) hs'
  rw [G'.phi_of_psi he, G.phi_of_psi (O := O) (σ := σ) rfl]
  exact (G.ordered_iff G' hG hG').mp ho

theorem chain_move_le (crit : SignedPotentialCriterion U) {n : ℕ} (C : DiskChain n)
    (hs : C.IsSigned) (i j : Fin n) (hij : i.succ = j.castSucc) :
    (C.rail i.succ upper + C.rail i.succ lower) / 2 -
        U * (x (C.contact i.succ.succ) - x (C.contact i.succ.castSucc)) +
        (ofChain C j).W U crit.H (C.disk i.succ) (prefixSign C j) ≤
      (ofChain C i).W U crit.H (C.disk i.succ) (prefixSign C i) := by
  have hj : (ofChain C j).OnCircle (C.disk i.succ) := by rw [hij]; exact ofChain_left C j
  have hexit (s : Side) : tag i.succ.succ s = .gate j s := by rw [hij, tag_gate]
  have ho := C.ordered i.succ
  simp only [hexit, Fin.castSucc_succ, tag_gate] at ho
  have horder : (ofChain C i).Ordered (ofChain C j) (C.disk i.succ) := ⟨ho upper, ho lower⟩
  have ha : (ofChain C i).alpha (ofChain C j) (C.disk i.succ) = C.rail i.succ upper := by
    rw [DiskChain.rail, hexit, Fin.castSucc_succ, tag_gate]
    rfl
  have hb : (ofChain C i).beta (ofChain C j) (C.disk i.succ) = C.rail i.succ lower := by
    rw [DiskChain.rail, hexit, Fin.castSucc_succ, tag_gate]
    rfl
  have h := (ofChain C i).ordered_move_le (ofChain C j) (σ := prefixSign C i)
    (τ := prefixSign C j) crit (ofChain_right C i) hj horder (by
      rw [ha, hb, delta_prefixSign C i hs, delta_prefixSign C j hs, ← hij, C.d_succ,
        Fin.castSucc_succ])
  rwa [ha, hb, ofChain_crossingX, ofChain_crossingX, ← hij, ← Fin.castSucc_succ] at h

end DelaunayChains.SignedCriterion.Gate
