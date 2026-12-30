module

public import DelaunayDirect.WeakPrice.Repair.AveragingDerivatives
public import DelaunayDirect.WeakPrice.Repair.RowSensitivity

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p : ℝ} {X : Triple}

namespace Level

theorem B_pos (l : Level) : 0 < l.B := inv_pos.mpr (pow_pos l.ε_pos _)

theorem twenty_le_gradientFactor (l : Level) : 20 ≤ 20 / l.s ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos l.s_pos)]
  exact mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ l.s_pos.le (by linarith only [l.s_lt_half]))

theorem gradientFactor_eq (l : Level) : 20 / l.s ^ 2 = 20 * l.ε * l.B := by
  have he := l.ε_pos
  rw [s, B]
  field_simp

theorem meanSizeBound_lt_half_B (l : Level) :
    (20 / l.s ^ 2) * (1 + 8 * l.θ) < l.B / 2 := by
  have hθ : 1 + 8 * l.θ ≤ 2 := by linarith only [l.eight_mul_θ_lt, l.ρ_lt_one]
  calc
    _ ≤ (20 / l.s ^ 2) * 2 := mul_le_mul_of_nonneg_left hθ (by positivity)
    _ = (40 * l.ε) * l.B := by rw [l.gradientFactor_eq]; ring
    _ < (1 / 2) * l.B := mul_lt_mul_of_pos_right (by linarith only [l.ε_le]) l.B_pos
    _ = _ := by ring

theorem twenty_lt_half_B (l : Level) : 20 < l.B / 2 := by
  have hθ := l.θ_pos
  exact l.twenty_le_gradientFactor.trans_lt
    ((le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))).trans_lt
      l.meanSizeBound_lt_half_B)

end Level

theorem Input.integrableOn_extendedJet_entries (hf : Input f p) (l : Level) :
    IntegrableOn (fun y => (jetAt (extendedP f) y).entries) l.extendedBox := by
  obtain ⟨h₁, h₂, h₃⟩ := hf.integrableOn_extended_partials l
  exact (hf.integrableOn_extendedP l).prodMk (h₁.prodMk (h₂.prodMk h₃))

theorem Input.integrableOn_extendedJet_size (hf : Input f p) (l : Level) :
    IntegrableOn (fun y => (jetAt (extendedP f) y).size) l.extendedBox := by
  have hc : IntegrableOn (fun _ => (1 : ℝ)) l.extendedBox :=
    integrableOn_const l.isCompact_extendedBox.measure_lt_top.ne
  exact hc.sup (hf.integrableOn_extendedJet_entries l).norm

theorem Input.ae_extendedJet_size_le (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.extendedBox,
      (jetAt (extendedP f) y).size ≤ (20 / l.s ^ 2) * (1 + extendedD f p y) := by
  filter_upwards [ae_restrict_mem l.measurableSet_extendedBox, hf.ae_extended_gradient_bound l]
    with y hy hg
  have h := l.twenty_le_gradientFactor.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (extendedD_nonneg f p y)))
  simp only [Jet.size, Jet.entries, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by linarith only [h]) (max_le
    ((hf.abs_extendedP_le_three l hy).trans (by linarith only [h])) hg)

theorem Input.integrableOn_averagingCube_extendedD (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    IntegrableOn (extendedD f p) (l.averagingCube X) :=
  (hf.integrableOn_extendedD l (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA)).mono_set
    (l.averagingCube_subset_extendedBox hX)

theorem Input.cubeMean_extendedJet_size_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    l.cubeMean (fun y => (jetAt (extendedP f) y).size) X ≤ (20 / l.s ^ 2) * (1 + 8 * l.θ) := by
  have hs := l.averagingCube_subset_extendedBox hX
  have hD := hf.integrableOn_averagingCube_extendedD l hA hX
  have hc : IntegrableOn (fun _ => (1 : ℝ)) (l.averagingCube X) :=
    integrableOn_const (l.volume_averagingCube_lt_top X).ne
  refine (l.cubeMean_mono_ae ((hf.integrableOn_extendedJet_size l).mono_set hs)
    ((hc.fun_add hD).const_mul (20 / l.s ^ 2))
    (ae_restrict_of_ae_restrict_of_subset hs (hf.ae_extendedJet_size_le l))).trans ?_
  rw [Level.cubeMean, average_const_mul, setAverage_fun_add hc hD]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (l.cubeMean_const 1 X).le (hf.cubeMean_extendedD_le l hA hX)) (by positivity)

theorem Input.cubeMean_extendedJet_size_lt_half_B (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    l.cubeMean (fun y => (jetAt (extendedP f) y).size) X < l.B / 2 :=
  (hf.cubeMean_extendedJet_size_le l hA hX).trans_lt l.meanSizeBound_lt_half_B

theorem Input.cubeMeanJet_entries (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    (l.cubeMeanJet (extendedP f) X).entries =
      ⨍ y in l.averagingCube X, (jetAt (extendedP f) y).entries := by
  have h₀ := (hf.integrableOn_extendedP l).mono_set (l.averagingCube_subset_extendedBox hX)
  obtain ⟨h₁, h₂, h₃⟩ := hf.integrableOn_averagingCube_partials l hX
  simp only [Jet.entries, Level.cubeMeanJet, Level.cubeMean]
  rw [← average_pair h₂ h₃, ← average_pair h₁ (h₂.prodMk h₃),
    ← average_pair h₀ (h₁.prodMk (h₂.prodMk h₃))]
  rfl

theorem Input.size_cubeMeanJet_le (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    (l.cubeMeanJet (extendedP f) X).size ≤
      l.cubeMean (fun y => (jetAt (extendedP f) y).size) X := by
  have hi := (hf.integrableOn_extendedJet_size l).mono_set (l.averagingCube_subset_extendedBox hX)
  refine max_le ((l.cubeMean_const 1 X).symm.trans_le ?_) ?_
  · exact l.cubeMean_mono_ae (integrableOn_const (l.volume_averagingCube_lt_top X).ne) hi
      (.of_forall fun y => (jetAt (extendedP f) y).one_le_size)
  · rw [hf.cubeMeanJet_entries l hX]
    exact norm_integral_le_of_norm_le hi.to_average (.of_forall fun _ => le_max_right _ _)

theorem Level.size_contractJet_le (l : Level) (J : Jet) : (l.contractJet J).size ≤ J.size := by
  have hc (a : ℝ) : |(1 - l.α) * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr l.α_lt_one)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ l.α_pos.le)
  obtain ⟨h, h₀, h₁, h₂, h₃⟩ := Jet.size_le_iff.mp (le_refl J.size)
  exact Jet.size_le_iff.mpr ⟨h, h₀, (hc _).trans h₁, (hc _).trans h₂, h₃⟩

theorem Input.size_cubeMeanJet_lt_half_B (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    (l.cubeMeanJet (extendedP f) X).size < l.B / 2 :=
  (hf.size_cubeMeanJet_le l hX).trans_lt (hf.cubeMean_extendedJet_size_lt_half_B l hA hX)

theorem Input.size_jetAt_meanP_lt_half_B (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    (jetAt (l.meanP f) X).size < l.B / 2 := by
  rw [hf.jetAt_meanP l hX]
  exact (l.size_contractJet_le _).trans_lt (hf.size_cubeMeanJet_lt_half_B l hA hX)

theorem Input.d₁_meanP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    (jetAt (l.meanP f) X).d₁ ≤ 8 * l.θ := by
  have h := l.cubeMean_mono_ae (hf.integrableOn_averagingCube_partials l hX).1
    (hf.integrableOn_averagingCube_extendedD l hA hX) (.of_forall (d₁_le_extendedD f p))
  rw [hf.jetAt_meanP l hX]
  refine (mul_le_mul_of_nonneg_left (h.trans (hf.cubeMean_extendedD_le l hA hX))
    (sub_nonneg.mpr l.α_lt_one.le)).trans ?_
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) l.θ_pos.le) (sub_le_self _ l.α_pos.le)

def Level.tiltJet (l : Level) (W : ℝ) (J : Jet) : Jet :=
  ⟨J.val + l.ρ / 1000 * (1 - W), J.d₁ - l.ρ / 1000, J.d₂, J.d₃⟩

theorem Input.hasJet_tiltedP (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    HasJet (l.tiltedP f) X.1 X.2.1 X.2.2 (l.tiltJet X.1 (jetAt (l.meanP f) X)) := by
  have hj := hf.hasJet_meanP l hX
  rw [← hf.jetAt_meanP l hX] at hj
  have ht := ((hasDerivAt_id' X.1).const_sub 1).const_mul (l.ρ / 1000)
  refine ⟨rfl, ?_, hj.second.add_const _, hj.third.add_const _⟩
  exact (hj.first.add ht).congr_deriv (by simp [Level.tiltJet, sub_eq_add_neg])

theorem Input.jetAt_tiltedP (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    jetAt (l.tiltedP f) X = l.tiltJet X.1 (jetAt (l.meanP f) X) :=
  (hf.hasJet_tiltedP l hX).jet_eq

theorem Level.dist_tiltJet_le (l : Level) {W : ℝ} (hW : W ∈ Icc l.s 1) (J : Jet) :
    dist (l.tiltJet W J).entries J.entries ≤ l.ρ / 1000 := by
  have hρ := div_pos l.ρ_pos (by norm_num : (0 : ℝ) < 1000)
  simp only [Jet.dist_entries_le_iff, tiltJet, add_sub_cancel_left, sub_self, abs_zero]
  refine ⟨l.abs_tilt_le hW, ?_, hρ.le, hρ.le⟩
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hρ]

theorem Jet.size_le_add_of_dist_le {J K : Jet} {δ : ℝ} (h : dist J.entries K.entries ≤ δ) :
    J.size ≤ K.size + δ :=
  max_le (K.one_le_size.trans (le_add_of_nonneg_right (dist_nonneg.trans h)))
    ((norm_le_norm_add_const_of_dist_le h).trans (add_le_add (le_max_right _ _) le_rfl))

theorem Input.size_jetAt_tiltedP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    (jetAt (l.tiltedP f) X).size ≤ l.B := by
  rw [hf.jetAt_tiltedP l hX]
  refine (Jet.size_le_add_of_dist_le (l.dist_tiltJet_le hX.1 _)).trans ?_
  linarith only [hf.size_jetAt_meanP_lt_half_B l hA hX, l.twenty_lt_half_B, l.ρ_lt_one]

theorem Input.d₁_tiltedP_neg (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    (jetAt (l.tiltedP f) X).d₁ < 0 := by
  rw [hf.jetAt_tiltedP l hX]
  exact sub_neg.mpr ((hf.d₁_meanP_le l hA hX).trans_lt l.eight_mul_θ_lt)

theorem Input.tiltedP_partial_bounds (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (hX : X ∈ l.programBox) :
    let J := jetAt (l.tiltedP f) X
    |J.d₁| ≤ l.B ∧ J.d₁ ≤ 0 ∧ |J.d₂| ≤ l.B ∧ |J.d₃| ≤ l.B := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := Jet.size_le_iff.mp (hf.size_jetAt_tiltedP_le l hA hX)
  exact ⟨h₁, (hf.d₁_tiltedP_neg l hA hX).le, h₂, h₃⟩

end DelaunayDirect.WeakPrice.Repair
