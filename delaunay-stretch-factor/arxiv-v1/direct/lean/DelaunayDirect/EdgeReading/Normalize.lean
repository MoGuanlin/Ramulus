module

public import DelaunayDirect.EdgeReading.Boundary

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open EuclideanGeometry Real Set

variable {A B C X Y : Point} {hA hB hC : ℝ}

def faceDiameter (A B C : Point) : ℝ := dist A B / sin (∠ A C B)

theorem faceDiameter_pos (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    0 < faceDiameter A B C :=
  div_pos (dist_pos.mpr (ne₁₂_of_not_collinear hn))
    (sin_pos_of_not_collinear (by rwa [Set.pair_comm C B]))

theorem angle_gap (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    (π - ∠ A B C) - ∠ A C B = ∠ B A C := by
  have h := angle_add_angle_add_angle_eq_pi C (ne₁₂_of_not_collinear hn).symm
  rw [angle_comm B C A, angle_comm C A B] at h
  linarith only [h]

theorem dist_ab_eq (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    dist A B = faceDiameter A B C * sin (∠ A C B) := by
  rw [faceDiameter, div_mul_cancel₀ _ (sin_ne_zero_of_not_collinear
    (by rwa [Set.pair_comm C B]))]

theorem dist_ac_eq (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    dist A C = faceDiameter A B C * sin (π - ∠ A B C) := by
  rw [faceDiameter, sin_pi_sub, div_mul_eq_mul_div, dist_comm A B, angle_comm A B C]
  exact dist_eq_dist_mul_sin_angle_div_sin_angle (by rwa [Set.pair_comm C B])

theorem dist_bc_eq (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    dist B C = faceDiameter A B C * sin ((π - ∠ A B C) - ∠ A C B) := by
  rw [faceDiameter, angle_gap hn, div_mul_eq_mul_div, angle_comm B A C, angle_comm A C B]
  exact dist_eq_dist_mul_sin_angle_div_sin_angle (by
    rwa [Set.pair_comm C A, Set.insert_comm B A])

private theorem scaled_bound {x D l : ℝ} (hD : 0 < D) (hx : |x| ≤ D * l) :
    |x / D| ≤ l := by
  rwa [abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_comm l]

def NormalizedFace.ofTriangle (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hab : |hA - hB| ≤ dist A B) (hac : |hA - hC| ≤ dist A C)
    (hbc : |hB - hC| ≤ dist B C) : NormalizedFace where
  α := ∠ A C B
  γ := π - ∠ A B C
  hB := (hB - hA) / faceDiameter A B C
  hC := (hC - hA) / faceDiameter A B C
  α_pos := angle_pos_of_not_collinear (by rwa [Set.pair_comm C B])
  α_lt_γ := by
    rw [← sub_pos, angle_gap hn]
    exact angle_pos_of_not_collinear (by rwa [Set.insert_comm B A])
  γ_lt_pi := sub_lt_self _ (angle_pos_of_not_collinear hn)
  ab := by
    apply scaled_bound (faceDiameter_pos hn)
    rwa [abs_sub_comm, ← dist_ab_eq hn]
  ac := by
    apply scaled_bound (faceDiameter_pos hn)
    rwa [abs_sub_comm, ← dist_ac_eq hn]
  bc := by
    rw [div_sub_div_same, sub_sub_sub_cancel_right]
    exact scaled_bound (faceDiameter_pos hn) (hbc.trans_eq (dist_bc_eq hn))

theorem scaled_radius_mem {D θ : ℝ} (hD : 0 < D) (hl : dist A B = D * sin θ)
    (hx : Wbtw ℝ A X B) : dist A X / D ∈ Icc 0 (sin θ) := by
  refine ⟨div_nonneg dist_nonneg hD.le, ?_⟩
  rw [div_le_iff₀ hD, mul_comm, ← hl, ← dist_add_dist_eq_iff.mpr hx]
  exact le_add_of_nonneg_right dist_nonneg

theorem dist_marks_sq (hx : Wbtw ℝ A X B) (hy : Wbtw ℝ A Y C) :
    dist X Y ^ 2 = dist A X ^ 2 + dist A Y ^ 2 -
      2 * dist A X * dist A Y * cos (∠ B A C) := by
  by_cases hx' : X = A
  · simp [hx']
  by_cases hy' : Y = A
  · simp [hy', dist_comm X A]
  rw [sq, law_cos X A Y, dist_comm X A, dist_comm Y A,
    hx.angle_eq_left Y hx', hy.angle_eq_right B hy', sq, sq]

theorem dist_marks_eq_scaled_polar (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hx : Wbtw ℝ A X B) (hy : Wbtw ℝ A Y C) :
    dist X Y = faceDiameter A B C *
      dist (polar (dist A X / faceDiameter A B C) (∠ A C B))
        (polar (dist A Y / faceDiameter A B C) (π - ∠ A B C)) := by
  have hD := faceDiameter_pos hn
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hD.le dist_nonneg), dist_marks_sq hx hy,
    mul_pow, dist_polar_sq, ← neg_sub (π - ∠ A B C) (∠ A C B), cos_neg, angle_gap hn]
  field_simp

def SideComparison (f : Profile) (U : ℝ) : Prop :=
  ∀ ⦃A B C X Y : Point⦄ ⦃hA hB hC : ℝ⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
    |hA - hB| ≤ dist A B → |hA - hC| ≤ dist A C → |hB - hC| ≤ dist B C →
    Wbtw ℝ A X B → Wbtw ℝ A Y C →
    onSide f A C Y hA hC (π - ∠ A B C) - onSide f A B X hA hB (∠ A C B) ≤ U * dist X Y

def NormalizedFace.RadialComparison (T : NormalizedFace) (f : Profile) (U : ℝ) : Prop :=
  ∀ ⦃r s : ℝ⦄, r ∈ Icc 0 (sin T.α) → s ∈ Icc 0 (sin T.γ) →
    T.radial f s T.γ - T.radial f r T.α ≤ U * dist (polar r T.α) (polar s T.γ)

theorem onSide_eq_scaled_value (f : Profile) (X : Point) (hA hB : ℝ) {D θ : ℝ}
    (hD : 0 < D) (hl : dist A B = D * sin θ) :
    onSide f A B X hA hB θ =
      hA + D * value f (sin θ) (dist A X / D) 0 ((hB - hA) / D) θ := by
  have h := value_affine f (sin θ) (dist A X / D) 0 ((hB - hA) / D) θ hA hD
  rw [← hl, mul_div_cancel₀ _ hD.ne', mul_zero, add_zero, mul_div_cancel₀ _ hD.ne',
    add_sub_cancel] at h
  exact h

variable {f : Profile} {U : ℝ}

theorem sideComparison_of_radial (h : ∀ T : NormalizedFace, T.RadialComparison f U) :
    SideComparison f U := by
  intro A B C X Y hA hB hC hn hab hac hbc hx hy
  let T := NormalizedFace.ofTriangle hn hab hac hbc
  have hD := faceDiameter_pos hn
  have hr := scaled_radius_mem hD (dist_ab_eq hn) hx
  have hs := scaled_radius_mem hD (dist_ac_eq hn) hy
  have hc := h T hr hs
  rw [NormalizedFace.radial, T.b_last, NormalizedFace.radial, T.b_first] at hc
  rw [onSide_eq_scaled_value f Y hA hC hD (dist_ac_eq hn),
    onSide_eq_scaled_value f X hA hB hD (dist_ab_eq hn), add_sub_add_left_eq_sub, ← mul_sub,
    dist_marks_eq_scaled_polar hn hx hy, mul_left_comm U]
  exact mul_le_mul_of_nonneg_left hc hD.le

theorem NormalizedFace.radialComparison_of_interior (T : NormalizedFace)
    (hc : ContinuousOn (fun p : ℝ × ℝ => T.radial f p.1 p.2) T.sector)
    (h : ∀ ⦃r s : ℝ⦄, r ∈ Ioo 0 (sin T.α) → s ∈ Ioo 0 (sin T.γ) →
      T.radial f s T.γ - T.radial f r T.α ≤ U * dist (polar r T.α) (polar s T.γ)) :
    T.RadialComparison f U := by
  intro r s hr hs
  have hα := left_mem_Icc.mpr T.α_lt_γ.le
  have hγ := right_mem_Icc.mpr T.α_lt_γ.le
  have hcl : closure (Ioo 0 (sin T.α) ×ˢ Ioo 0 (sin T.γ)) =
      Icc 0 (sin T.α) ×ˢ Icc 0 (sin T.γ) := by
    rw [closure_prod_eq, closure_Ioo (T.sin_pos hα).ne, closure_Ioo (T.sin_pos hγ).ne]
  refine le_on_closure (s := Ioo 0 (sin T.α) ×ˢ Ioo 0 (sin T.γ))
    (f := fun p : ℝ × ℝ => T.radial f p.2 T.γ - T.radial f p.1 T.α)
    (g := fun p : ℝ × ℝ => U * dist (polar p.1 T.α) (polar p.2 T.γ))
    (fun _ hp => h hp.1 hp.2) ?_ ?_ (x := (r, s)) (by rw [hcl]; exact ⟨hr, hs⟩)
  · rw [hcl]
    refine ContinuousOn.sub ?_ ?_
    · exact hc.comp (f := fun p : ℝ × ℝ => (p.2, T.γ))
        (continuousOn_snd.prodMk continuousOn_const) (fun _ hp => ⟨hγ, hp.2⟩)
    · exact hc.comp (f := fun p : ℝ × ℝ => (p.1, T.α))
        (continuousOn_fst.prodMk continuousOn_const) (fun _ hp => ⟨hα, hp.1⟩)
  · apply Continuous.continuousOn
    unfold polar
    fun_prop

end DelaunayDirect.EdgeReading
