import DelaunayChains.Switches.Pencil

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set Filter Topology

noncomputable section

variable {σ : Bool} {γ ψ θ a b : ℝ}

def arcPos (side σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  θ + sgn side * (γ - normal σ ψ θ)

theorem signedDomain_iff_arcs :
    SignedDomain σ γ ψ θ ↔
      ∀ side, arcPos side σ γ ψ θ ∈ Ioo 0 (π + 2 * sgn side * γ) := by
  change |γ - normal σ ψ θ| < θ ∧ θ < π - |γ + normal σ ψ θ| ↔ _
  rw [lt_sub_comm, abs_lt, abs_lt, Bool.forall_bool]
  simp only [mem_Ioo, arcPos, show sgn false = -1 from rfl, show sgn true = 1 from rfl]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem arcPos_strictMono (side σ : Bool) (γ ψ : ℝ) :
    StrictMono (arcPos side σ γ ψ) := by
  intro x y hxy
  have hp := angle_maps_strictMono.1 hxy
  have hm := angle_maps_strictMono.2 hxy
  dsimp only at hp hm
  cases side <;> cases σ <;> simp [arcPos, normal, sgn] <;> linarith

theorem signedDomain_between (ha : SignedDomain σ γ ψ a) (hb : SignedDomain σ γ ψ b)
    (hθ : θ ∈ Icc a b) : SignedDomain σ γ ψ θ := by
  apply signedDomain_iff_arcs.mpr
  intro side
  have hm := (arcPos_strictMono side σ γ ψ).monotone
  exact ⟨(signedDomain_iff_arcs.mp ha side).1.trans_le (hm hθ.1),
    (hm hθ.2).trans_lt (signedDomain_iff_arcs.mp hb side).2⟩

theorem signedDomain_to_zero (h : SignedDomain σ γ γ θ) (ha : a ∈ Ioc 0 θ) :
    SignedDomain σ γ γ a := by
  apply signedDomain_iff_arcs.mpr
  intro side
  have hm := arcPos_strictMono side σ γ γ
  have he : arcPos side σ γ γ 0 = 0 := by simp [arcPos, normal]
  exact ⟨he.symm.trans_lt (hm ha.1),
    (hm.monotone ha.2).trans_lt (signedDomain_iff_arcs.mp h side).2⟩

theorem signedDomain_to_pi (h : SignedDomain σ γ (-γ) θ) (ha : a ∈ Ico θ π) :
    SignedDomain σ γ (-γ) a := by
  apply signedDomain_iff_arcs.mpr
  intro side
  have hm := arcPos_strictMono side σ γ (-γ)
  have he : arcPos side σ γ (-γ) π = π + 2 * sgn side * γ := by
    simp [arcPos, normal]
    ring
  exact ⟨(signedDomain_iff_arcs.mp h side).1.trans_le (hm.monotone ha.1),
    (hm ha.2).trans_eq he⟩

variable {S : ShootingBounds} (B : BoxBounds S)

private theorem Bo_one_le {z : ℝ} (hz : -1 ≤ z) : Bo B 1 z ≤ S.C := by
  have hC := level_pos S
  rcases le_total z 0 with h | h
  · rw [Bo, ite_eq_left h]
    have hb := dual_le B (-z) (left_mem_Icc.mpr (b_mem B).2)
    rw [B.hb_zero] at hb
    have hs := mul_le_mul_of_nonneg_left (neg_one_le_sin B.b_zero)
      (mul_nonneg hC.le (neg_nonneg.mpr h))
    exact le_trans (by linarith only [hb, hs] : S.R_dual B.b_zero (-z) ≤ S.C * (-z))
      (mul_le_of_le_one_right hC.le (neg_le.mpr hz))
  rw [Bo_of_nonneg B 1 h]
  simpa using (neg_nonpos.mpr h).trans hC.le

theorem abs_f_le {c z : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    |f B c z| ≤ S.C := by
  have hm := f_antitone B hz
  apply abs_le.mpr
  constructor
  · refine le_trans ?_ (hm hc.2)
    dsimp only
    rw [f_of_nonneg B zero_le_one]
    exact neg_le_neg (Bo_one_le B (neg_le_neg hz.2))
  · refine le_trans (hm hc.1) ?_
    simpa [f] using Bo_one_le B hz.1

theorem potential_tendsto_end {l : Filter ℝ} {x : ℝ} (hl : l ≤ 𝓝 x) (hx : sin x = 0)
    (hd : ∀ᶠ θ in l, SignedDomain σ γ ψ θ) :
    Tendsto (potential B σ γ ψ) l (𝓝 (L_pi2 - x - S.C * cos x * cos ψ)) := by
  have ht : Tendsto sin l (𝓝 0) := by
    simpa only [hx] using (continuous_sin.tendsto x).mono_left hl
  have hz : Tendsto (fun θ => sin θ * height σ γ ψ θ) l (𝓝 0) := by
    refine ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := 1) ?_)
    filter_upwards [hd] with θ hθ
    simpa only [Function.comp_apply, Real.norm_eq_abs] using (abs_lt.mpr (height_mem hθ)).le
  have hf : Tendsto (fun θ => sin θ * f B (cos θ) (height σ γ ψ θ)) l (𝓝 0) := by
    refine ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := S.C) ?_)
    filter_upwards [hd] with θ hθ
    simpa only [Function.comp_apply, Real.norm_eq_abs] using
      abs_f_le B ⟨neg_one_le_cos θ, cos_le_one θ⟩ (Ioo_subset_Icc_self (height_mem hθ))
  let main := fun θ => L_pi2 - θ - S.C * cos θ * cos (sgn σ * normal σ ψ θ)
  let coeff := fun θ => S.C * sin (sgn σ * normal σ ψ θ)
  have hm : Continuous main := by unfold main normal; fun_prop
  have hc : Continuous coeff := by unfold coeff normal; fun_prop
  have he : main x = L_pi2 - x - S.C * cos x * cos ψ := by
    cases σ <;> simp [main, normal, hx, sgn]
  have h := (((hm.tendsto x).mono_left hl).add (((hc.tendsto x).mono_left hl).mul hz)).sub hf
  rw [he, mul_zero, add_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun θ => ?_)
  dsimp only [main, coeff, potential]
  ring

theorem potential_tendsto_zero (h : SignedDomain σ γ γ θ) :
    Tendsto (potential B σ γ γ) (𝓝[>] 0) (𝓝 (L_pi2 - S.C * cos γ)) := by
  have hd : ∀ᶠ a in 𝓝[>] (0 : ℝ), SignedDomain σ γ γ a := by
    filter_upwards [Ioo_mem_nhdsGT (signed_angles h).1.1] with a ha
    exact signedDomain_to_zero h ⟨ha.1, ha.2.le⟩
  simpa using potential_tendsto_end B nhdsWithin_le_nhds sin_zero hd

theorem potential_tendsto_pi (h : SignedDomain σ γ (-γ) θ) :
    Tendsto (potential B σ γ (-γ)) (𝓝[<] π) (𝓝 (S.C * cos γ - L_pi2)) := by
  have hd : ∀ᶠ a in 𝓝[<] π, SignedDomain σ γ (-γ) a := by
    filter_upwards [Ioo_mem_nhdsLT (signed_angles h).1.2] with a ha
    exact signedDomain_to_pi h ⟨ha.1.le, ha.2⟩
  have ht := potential_tendsto_end B nhdsWithin_le_nhds sin_pi hd
  rw [cos_pi, cos_neg, show L_pi2 - π - S.C * -1 * cos γ = S.C * cos γ - L_pi2 by
    unfold L_pi2; ring] at ht
  exact ht

theorem ends_in_of_monotone (h : SignedDomain σ γ γ θ)
    (hm : MonotoneOn (potential B σ γ γ) {a | SignedDomain σ γ γ a}) :
    L_pi2 - S.C * cos γ ≤ potential B σ γ γ θ := by
  apply le_of_tendsto (potential_tendsto_zero B h)
  filter_upwards [Ioo_mem_nhdsGT (signed_angles h).1.1] with a ha
  exact hm (signedDomain_to_zero h ⟨ha.1, ha.2.le⟩) h ha.2.le

theorem ends_out_of_monotone (h : SignedDomain σ γ (-γ) θ)
    (hm : MonotoneOn (potential B σ γ (-γ)) {a | SignedDomain σ γ (-γ) a}) :
    potential B σ γ (-γ) θ ≤ S.C * cos γ - L_pi2 := by
  apply ge_of_tendsto (potential_tendsto_pi B h)
  filter_upwards [Ioo_mem_nhdsLT (signed_angles h).1.2] with a ha
  exact hm h (signedDomain_to_pi h ⟨ha.1.le, ha.2⟩) ha.1.le

end

end DelaunayChains.Switches
