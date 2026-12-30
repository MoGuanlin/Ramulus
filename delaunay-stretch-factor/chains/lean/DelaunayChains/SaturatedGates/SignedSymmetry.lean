import DelaunayChains.SaturatedGates.SignedRealization

noncomputable section
namespace DelaunayChains.SaturatedGates.SignedChord
open ODEModel SignedState

def axisMap (k u : ℝ) : Pt →ᵃ[ℝ] Pt :=
  k • AffineMap.id ℝ Pt + AffineMap.const ℝ Pt (!₂[u, 0] : Pt)

variable {k : ℝ}

theorem axisMap_apply (k u : ℝ) (p : Pt) :
    axisMap k u p = k • p + (!₂[u, 0] : Pt) := rfl

theorem axisMap_y (k u : ℝ) (p : Pt) : y (axisMap k u p) = k * y p :=
  add_zero _

theorem axisMap_sub (k u : ℝ) (p q : Pt) :
    axisMap k u p - axisMap k u q = k • (p - q) := by
  rw [axisMap_apply, axisMap_apply, add_sub_add_right_eq_sub, smul_sub]

theorem axisMap_dist (hk : 0 < k) (u : ℝ) (p q : Pt) :
    dist (axisMap k u p) (axisMap k u q) = k * dist p q := by
  rw [axisMap_apply, axisMap_apply, dist_add_right, dist_smul₀, Real.norm_of_nonneg hk.le]

def transform (G : SignedChord) (hk : 0 < k) (u : ℝ) : SignedChord where
  disk := ⟨axisMap k u G.disk.center, k * G.disk.radius, mul_pos hk G.disk.radius_pos⟩
  a := axisMap k u G.a
  b := axisMap k u G.b
  d := k * G.d
  a_on := by
    rw [Disk.mem_circle]
    exact (axisMap_dist hk u _ _).trans (congrArg (k * ·) ((G.disk.mem_circle _).mp G.a_on))
  b_on := by
    rw [Disk.mem_circle]
    exact (axisMap_dist hk u _ _).trans (congrArg (k * ·) ((G.disk.mem_circle _).mp G.b_on))
  straddle := by
    rw [axisMap_y, axisMap_y]
    exact ⟨mul_pos hk G.straddle.1, mul_neg_of_pos_of_neg hk G.straddle.2⟩
  signed := by rw [abs_mul, abs_of_pos hk, G.signed, axisMap_dist hk]

theorem transform_contact (G : SignedChord) (hk : 0 < k) (u : ℝ) :
    (G.transform hk u).contact = axisMap k u G.contact := by
  simp only [contact, transform, axisCrossing, axisMap_y, ← mul_sub, mul_div_mul_left _ _ hk.ne',
    axisMap_sub]
  rw [axisMap_apply, axisMap_apply, smul_add, smul_comm k, add_right_comm]

variable {G : SignedChord} {s : SignedState} {γ : ℝ}

theorem HasCoordinates.transform (h : G.HasCoordinates s γ) (hk : 0 < k) (u : ℝ) :
    (G.transform hk u).HasCoordinates s γ := by
  refine ⟨?_, h.normal_mem, h.angle_mem, ?_, ?_, ?_, ?_⟩
  · change Real.arcsin (y (axisMap k u G.disk.center) / (k * G.disk.radius)) = γ
    rw [axisMap_y, mul_div_mul_left _ _ hk.ne']
    exact h.angle
  · simp only [SignedChord.transform, axisMap_sub, axisMap_dist hk, h.direction, smul_smul]
  · simp only [SignedChord.transform]
    rw [← AffineMap.map_midpoint, axisMap_apply, axisMap_apply, h.center, smul_add, smul_smul,
      mul_assoc, add_right_comm]
  · simp only [SignedChord.transform, axisMap_dist hk, mul_assoc, h.half, mul_div_assoc]
  · change s.φ + k * G.d / (2 * (k * G.disk.radius)) = s.ψ
    rw [mul_left_comm 2, mul_div_mul_left _ _ hk.ne', h.psi]

theorem HasCoordinates.exists_transform {G' : SignedChord} (h : G.HasCoordinates s γ)
    (h' : G'.HasCoordinates s γ) :
    ∃ (k : ℝ) (hk : 0 < k) (u : ℝ), G.transform hk u = G' := by
  let k := G'.disk.radius / G.disk.radius
  have hk : 0 < k := div_pos G'.disk.radius_pos G.disk.radius_pos
  let u := x G'.disk.center - k * x G.disk.center
  refine ⟨k, hk, u, (h.valid.existsUnique_realization (x G'.disk.center) G'.disk.radius_pos).unique
    ⟨h.transform hk u, div_mul_cancel₀ _ G.disk.radius_pos.ne', ?_⟩ ⟨h', rfl, rfl⟩⟩
  exact add_sub_cancel _ _

theorem diskW_transform (s : SignedState) (H : Potential) (U : ℝ) (G : SignedChord)
    (hk : 0 < k) (u : ℝ) :
    s.diskW H U (G.transform hk u).disk (G.transform hk u).contact =
      k * s.diskW H U G.disk G.contact := by
  have ha : diskAngle (G.transform hk u).disk = diskAngle G.disk := by
    simp only [diskAngle, transform, axisMap_y, mul_div_mul_left _ _ hk.ne']
  rw [diskW, ha, transform_contact, diskW]
  exact W_affine H U _ _ k u

def HasSymmetries (F : SignedChord → ℝ) : Prop :=
  ∀ (G : SignedChord) ⦃k : ℝ⦄ (hk : 0 < k) (u : ℝ), F (G.transform hk u) = k * F G

def Represents (U : ℝ) (F : SignedChord → ℝ) (H : Potential) : Prop :=
  ∀ ⦃G : SignedChord⦄ ⦃s : SignedState⦄ ⦃γ : ℝ⦄, G.HasCoordinates s γ →
    s.diskW H U G.disk G.contact = F G

def recoverH (U : ℝ) (F : SignedChord → ℝ) : Potential := by
  classical
  exact fun σ γ ψ θ =>
    if hs : Valid ⟨σ, ψ, θ⟩ γ then
      let G := hs.realize 0 one_pos
      L_pi2 - θ - (F G - U * x G.contact)
    else 0

variable {F : SignedChord → ℝ} {H : Potential} {U : ℝ}

theorem HasSymmetries.represents (hF : HasSymmetries F) (U : ℝ) :
    Represents U F (recoverH U F) := by
  intro G s γ h
  let G₀ := h.valid.realize 0 one_pos
  have h₀ : G₀.HasCoordinates s γ := h.valid.realize_coordinates 0 one_pos
  have he : s.diskW (recoverH U F) U G₀.disk G₀.contact = F G₀ := by
    rw [diskW, h₀.angle, W, recoverH, dite_eq_left h.valid]
    change 1 * (L_pi2 - s.θ - (L_pi2 - s.θ - (F G₀ - U * x G₀.contact))) +
      U * (x G₀.contact - 0) = F G₀
    rw [sub_sub_cancel, one_mul, sub_zero, sub_add_cancel]
  obtain ⟨k, hk, u, heq⟩ := h₀.exists_transform h
  rw [← heq, diskW_transform, he, hF G₀ hk u]

theorem Represents.hasSymmetries (h : Represents U F H) : HasSymmetries F := by
  intro G k hk u
  obtain ⟨s, hs, _⟩ := G.existsUnique_coordinates
  rw [← h (hs.transform hk u), ← h hs, diskW_transform]

theorem HasSymmetries.recoverH_eq (hF : HasSymmetries F) (U : ℝ) (h : G.HasCoordinates s γ) :
    recoverH U F s.σ γ s.ψ s.θ =
      L_pi2 - s.θ - (F G - U * (x G.contact - x G.disk.center)) / G.disk.radius := by
  have he := hF.represents U h
  rw [diskW, h.angle] at he
  rw [H_of_W (s := s) (recoverH U F) U (x G.disk.center) (x G.contact) G.disk.radius_pos, he]

theorem Represents.eq_recoverH (h : Represents U F H) (hs : s.Valid γ) :
    H s.σ γ s.ψ s.θ = recoverH U F s.σ γ s.ψ s.θ := by
  have h₀ := hs.realize_coordinates 0 one_pos
  rw [h.hasSymmetries.recoverH_eq U h₀, ← h h₀, diskW, h₀.angle]
  exact H_of_W H U _ _ (hs.realize 0 one_pos).disk.radius_pos

end DelaunayChains.SaturatedGates.SignedChord
