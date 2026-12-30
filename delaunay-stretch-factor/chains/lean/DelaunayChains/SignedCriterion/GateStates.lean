import DelaunayChains.SignedCriterion.GateCoordinates

noncomputable section

namespace DelaunayChains.SignedCriterion
open Real Set Side Ladder Interfaces

theorem existsUnique_gate_on {O : Disk} {σ : Bool} {ψ θ : ℝ}
    (hs : SignedDomain σ (gamma O) ψ θ) :
    ∃! G : Gate, G.OnCircle O ∧ G.psi O σ = ψ ∧ G.theta O = θ := by
  obtain ⟨hγ, hφ, hθ⟩ := signedDomain_bounds hs
  let φ := ψ - signValue σ * sin θ
  have hψ : φ + signValue σ * sin θ = ψ := sub_add_cancel _ _
  have hw := (abs_gamma_lt_iff O).mp hγ
  have hab := (signedDomain_iff_straddle hw σ hφ hθ).mp (by rwa [hψ])
  let G : Gate := ⟨O.arcPoint upper (θ - φ - π / 2), O.arcPoint lower (θ + φ - π / 2),
    hab.1, hab.2⟩
  have hG : G.OnCircle O :=
    ⟨O.arcPoint_mem_circle upper (θ - φ - π / 2), O.arcPoint_mem_circle lower (θ + φ - π / 2)⟩
  obtain ⟨hu, hl⟩ := arcParams_mem hφ hθ
  have ha : O.arcPos upper G.a = θ - φ - π / 2 :=
    O.arcPos_arcPoint upper (Ioo_subset_Ioc_self hu)
  have hb : O.arcPos lower G.b = θ + φ - π / 2 :=
    O.arcPos_arcPoint lower (Ioo_subset_Ioc_self hl)
  rw [G.arcPos_upper hG] at ha
  rw [G.arcPos_lower hG] at hb
  have ht : G.theta O = θ := by linarith only [ha, hb]
  have hp : G.phi = φ := by linarith only [ha, hb]
  have he : G.psi O σ = ψ := by rw [Gate.psi, ht, hp, hψ]
  refine ⟨G, ⟨hG, he, ht⟩, ?_⟩
  rintro G' ⟨hG', hψ', hθ'⟩
  rw [Gate.psi, hθ'] at hψ'
  have hp' : G'.phi = φ := eq_sub_of_add_eq hψ'
  apply Gate.ext
  · rw [← G'.upper_endpoint hG', hθ', hp']
  · rw [← G'.lower_endpoint hG', hθ', hp']

theorem existsUnique_gate {σ : Bool} {γ ψ θ : ℝ} (hs : SignedDomain σ γ ψ θ)
    (x₀ r : ℝ) (hr : 0 < r) :
    let O : Disk := ⟨!₂[x₀, r * sin γ], r, hr⟩
    gamma O = γ ∧ ∃! G : Gate, G.OnCircle O ∧ G.psi O σ = ψ ∧ G.theta O = θ := by
  intro O
  have hg : gamma O = γ := by
    change arcsin (r * sin γ / r) = γ
    rw [mul_div_cancel_left₀ _ hr.ne',
      arcsin_sin' (Ioo_subset_Icc_self (abs_lt.mp (signedDomain_bounds hs).1))]
  exact ⟨hg, existsUnique_gate_on (O := O) (by rwa [hg])⟩

namespace Gate
variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def ofChain : Gate :=
  ⟨C.pos (.gate j upper), C.pos (.gate j lower), (C.straddle j).1, (C.straddle j).2⟩

theorem ofChain_left : (ofChain C j).OnCircle (C.disk j.castSucc) :=
  ⟨(C.gate_on j upper).1, (C.gate_on j lower).1⟩

theorem ofChain_right : (ofChain C j).OnCircle (C.disk j.succ) :=
  ⟨(C.gate_on j upper).2, (C.gate_on j lower).2⟩

theorem ofChain_length : dist (ofChain C j).a (ofChain C j).b = C.g j.castSucc.succ := by
  rw [DiskChain.g, tag_gate, tag_gate]
  rfl

theorem ofChain_normal :
    x (C.normal j.castSucc.succ) = cos (ofChain C j).phi ∧
    y (C.normal j.castSucc.succ) = sin (ofChain C j).phi := by
  let G := ofChain C j
  simp only [DiskChain.normal, tag_gate]
  change (C.g j.castSucc.succ)⁻¹ * (y G.a - y G.b) = cos G.phi ∧
    (C.g j.castSucc.succ)⁻¹ * (x G.b - x G.a) = sin G.phi
  rw [← G.length_mul_cos_phi, ← G.length_mul_sin_phi, ← ofChain_length,
    inv_mul_cancel_left₀ G.length_pos.ne', inv_mul_cancel_left₀ G.length_pos.ne']
  exact ⟨rfl, rfl⟩

def prefixSign : Bool := decide (0 ≤ C.d j.castSucc.succ)

theorem delta_prefixSign (hs : C.IsSigned) :
    (ofChain C j).delta (prefixSign C j) = C.d j.castSucc.succ := by
  rw [delta, ofChain_length, ← hs.2 j]
  by_cases hd : 0 ≤ C.d j.castSucc.succ
  · simp [signValue, prefixSign, hd, abs_of_nonneg hd]
  · simp [signValue, prefixSign, hd, abs_of_neg (lt_of_not_ge hd)]

theorem signed_states (hs : C.IsSigned) :
    let G := ofChain C j
    let σ := prefixSign C j
    let valid := fun O => SignedDomain σ (gamma O) (G.psi O σ) (G.theta O)
    G.delta σ = C.d j.castSucc.succ ∧ valid (C.disk j.castSucc) ∧ valid (C.disk j.succ) :=
  ⟨delta_prefixSign C j hs, (ofChain C j).signedDomain (ofChain_left C j) _,
    (ofChain C j).signedDomain (ofChain_right C j) _⟩

end Gate
end DelaunayChains.SignedCriterion
