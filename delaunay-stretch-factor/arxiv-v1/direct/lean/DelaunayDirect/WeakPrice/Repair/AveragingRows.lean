module

public import DelaunayDirect.WeakPrice.Repair.NodalSampling

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p τ a b : ℝ} {X : Triple}

theorem lipschitzWith_tanh : LipschitzWith 1 tanh := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun U => (hasDerivAt_tanh U).differentiableAt)
  intro U
  rw [(hasDerivAt_tanh U).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one, abs_of_pos (d_pos (abs_tanh_lt_one U))]
  exact sub_le_self _ (sq_nonneg _)

theorem dist_rowCoefficients_le (X Y : Triple) :
    dist (X.1, X.2.1, tanh X.2.2) (Y.1, Y.2.1, tanh Y.2.2) ≤ dist X Y := by
  simp only [Prod.dist_eq]
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  simpa only [NNReal.coe_one, one_mul] using lipschitzWith_tanh.dist_le_mul X.2.2 Y.2.2

theorem Level.rowDomain_of_mem_extendedBox (l : Level) (hX : X ∈ l.extendedBox) :
    RowDomain X.1 X.2.1 (tanh X.2.2) :=
  ⟨⟨l.s_pos.le.trans hX.1.1, hX.1.2.trans (sub_le_self _ l.s_pos.le)⟩,
    abs_le.mpr hX.2.1, (abs_tanh_lt_one _).le⟩

theorem Level.rowDomain_of_mem_programBox (l : Level) (hX : X ∈ l.programBox) :
    RowDomain X.1 X.2.1 (tanh X.2.2) :=
  l.rowDomain_of_mem_extendedBox (l.box_subset_extendedBox (l.programBox_subset_box hX))

theorem Input.abs_price_le_two (hf : Input f p) : |p| ≤ 2 :=
  (abs_of_nonneg (zero_le_one.trans hf.price.1)).trans_le hf.price.2

theorem Input.ae_extendedRows_le (hf : Input f p) (l : Level) (hτ : IsSign τ)
    (hab : UpperUnit a b) :
    ∀ᵐ y ∂volume.restrict l.extendedBox,
      extendedRows τ p a b y.1 y.2.1 (tanh y.2.2) (jetAt (extendedP f) y) ≤
        (extendedD f p y, extendedD f p y) := by
  filter_upwards [hf.ae_extended_transverse_bounds l] with y hy
  exact ⟨(neg_nonpos.mpr (hy.2 τ hτ)).trans (extendedD_nonneg f p y),
    sub_le_iff_le_add'.mpr ((hab.dot_le_cone ..).trans (cone_le_add_extendedD f p y hτ))⟩

theorem Input.ae_extendedRows_at_programPoint_le (hf : Input f p) (l : Level)
    (hX : X ∈ l.programBox) (hτ : IsSign τ) (hab : UpperUnit a b) :
    ∀ᵐ y ∂volume.restrict (l.averagingCube X),
      let J := jetAt (extendedP f) y
      let e := extendedD f p y + 100 * l.α * J.size
      extendedRows τ p a b X.1 X.2.1 (tanh X.2.2) J ≤ (e, e) := by
  have hs := l.averagingCube_subset_extendedBox hX
  filter_upwards [ae_restrict_mem (l.measurableSet_averagingCube X),
    ae_restrict_of_ae_restrict_of_subset hs (hf.ae_extendedRows_le l hτ hab)] with y hy hr
  have hd := (dist_rowCoefficients_le y X).trans (l.dist_le_of_mem_averagingCube hX hy)
  exact (l.rowDomain_of_mem_extendedBox (hs hy)).rows_le_of_change
    (l.rowDomain_of_mem_programBox hX) hτ hf.abs_price_le_two hab le_rfl hd
    (dist_self _).le (dist_self _).le hr (by apply le_of_eq; ring)

theorem extendedRows_affine (τ p a b W k R : ℝ) :
    ∃ (L : (ℝ × Triple) →L[ℝ] ℝ × ℝ) (c₀ : ℝ × ℝ),
      ∀ J : Jet, extendedRows τ p a b W k R J = L J.entries + c₀ := by
  let F := fun y : ℝ × Triple => extendedRows τ p a b W k R ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  let L : (ℝ × Triple) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => F y - F 0
      map_add' := by
        intro y z
        ext <;> simp [F, extendedRows, extendedC, extendedR, v, G] <;> ring
      map_smul' := by
        intro r y
        ext <;> simp [F, extendedRows, extendedC, extendedR, v, G] <;> ring }
  exact ⟨L.toContinuousLinearMap, F 0, fun J => (sub_add_cancel (F J.entries) (F 0)).symm⟩

theorem Input.cubeMean_extendedRows (hf : Input f p) (l : Level) (hX : X ∈ l.programBox)
    (τ a b W k R : ℝ) :
    IntegrableOn (fun y => extendedRows τ p a b W k R (jetAt (extendedP f) y))
      (l.averagingCube X) ∧
    (⨍ y in l.averagingCube X, extendedRows τ p a b W k R (jetAt (extendedP f) y)) =
      extendedRows τ p a b W k R (l.cubeMeanJet (extendedP f) X) := by
  obtain ⟨L, c₀, he⟩ := extendedRows_affine τ p a b W k R
  have hi := (hf.integrableOn_extendedJet_entries l).mono_set (l.averagingCube_subset_extendedBox hX)
  have hc : IntegrableOn (fun _ => c₀) (l.averagingCube X) :=
    integrableOn_const (l.volume_averagingCube_lt_top X).ne
  simp only [he]
  refine ⟨(L.integrable_comp hi).fun_add hc, ?_⟩
  rw [setAverage_fun_add (L.integrable_comp hi) hc,
    setAverage_const (l.volume_averagingCube_pos X).ne' (l.volume_averagingCube_lt_top X).ne,
    hf.cubeMeanJet_entries l hX]
  exact congrArg (· + c₀) (L.integral_comp_comm hi.to_average)

theorem Input.extendedRows_cubeMeanJet_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox)
    (hτ : IsSign τ) (hab : UpperUnit a b) :
    let e := 8 * l.θ + 100 * l.B * l.α
    extendedRows τ p a b X.1 X.2.1 (tanh X.2.2) (l.cubeMeanJet (extendedP f) X) ≤ (e, e) := by
  have hD := hf.integrableOn_averagingCube_extendedD l hA hX
  have hM := (hf.integrableOn_extendedJet_size l).mono_set (l.averagingCube_subset_extendedBox hX)
  have hi := hD.fun_add (hM.const_mul (100 * l.α))
  have hmean : l.cubeMean (fun y => extendedD f p y + 100 * l.α * (jetAt (extendedP f) y).size) X ≤
      8 * l.θ + 100 * l.B * l.α := by
    rw [Level.cubeMean, setAverage_fun_add hD (hM.const_mul (100 * l.α)), average_const_mul]
    have hsize := (hf.cubeMean_extendedJet_size_lt_half_B l hA hX).le.trans (half_le_self l.B_pos.le)
    have hα : 0 ≤ 100 * l.α := mul_nonneg (by norm_num) l.α_pos.le
    exact (add_le_add (hf.cubeMean_extendedD_le l hA hX)
      (mul_le_mul_of_nonneg_left hsize hα)).trans_eq (by ring)
  have hr := hf.ae_extendedRows_at_programPoint_le l hX hτ hab
  obtain ⟨hrows, he⟩ := hf.cubeMean_extendedRows l hX τ a b X.1 X.2.1 (tanh X.2.2)
  dsimp only
  rw [← he]
  refine (average_pair hrows.fst hrows.snd).trans_le ?_
  exact ⟨(l.cubeMean_mono_ae hrows.fst hi (hr.mono fun _ h => h.1)).trans hmean,
    (l.cubeMean_mono_ae hrows.snd hi (hr.mono fun _ h => h.2)).trans hmean⟩

theorem Level.dist_contractJet_le (l : Level) (J : Jet) :
    dist (l.contractJet J).entries J.entries ≤ J.size * l.α := by
  have h₀ := mul_nonneg (zero_le_one.trans J.one_le_size) l.α_pos.le
  have hc {y : ℝ} (hy : |y| ≤ J.size) : |(1 - l.α) * y - y| ≤ J.size * l.α := by
    rw [sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_mul, abs_of_pos l.α_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hy l.α_pos.le
  obtain ⟨_, _, h₁, h₂, _⟩ := Jet.size_le_iff.mp (le_refl J.size)
  simp only [Jet.dist_entries_le_iff, contractJet, sub_self, abs_zero]
  exact ⟨h₀, hc h₁, hc h₂, h₀⟩

theorem Input.dist_cubeMeanJet_tiltedP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    dist (l.cubeMeanJet (extendedP f) X).entries (jetAt (l.tiltedP f) X).entries ≤
      l.B * l.α + l.ρ / 1000 := by
  have hsize := (hf.size_cubeMeanJet_lt_half_B l hA hX).le.trans (half_le_self l.B_pos.le)
  rw [hf.jetAt_tiltedP l hX, hf.jetAt_meanP l hX, dist_comm, add_comm]
  refine (dist_triangle _ (l.contractJet (l.cubeMeanJet (extendedP f) X)).entries _).trans ?_
  exact add_le_add (l.dist_tiltJet_le hX.1 _)
    ((l.dist_contractJet_le _).trans (mul_le_mul_of_nonneg_right hsize l.α_pos.le))

theorem Input.extendedRows_tiltedP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox)
    (hτ : IsSign τ) (hab : UpperUnit a b) :
    let e := 8 * l.θ + 120 * l.B * l.α + l.ρ / 50
    extendedRows τ p a b X.1 X.2.1 (tanh X.2.2) (jetAt (l.tiltedP f) X) ≤ (e, e) := by
  have hd := l.rowDomain_of_mem_programBox hX
  exact hd.rows_le_of_change hd hτ hf.abs_price_le_two hab le_rfl (dist_self _).le
    (hf.dist_cubeMeanJet_tiltedP_le l hA hX) (dist_self _).le
    (hf.extendedRows_cubeMeanJet_le l hA hX hτ hab) (by apply le_of_eq; ring)

end DelaunayDirect.WeakPrice.Repair
