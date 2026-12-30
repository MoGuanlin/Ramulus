import DelaunayDirect.EndRegions.ProfileShape
import DelaunayDirect.EndRegions.TrialAngle

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z σ x a d : ℝ}

def w (φ z σ : ℝ) := sin (j z σ) / sin σ * G P (r φ z σ)

def A₁ (φ z : ℝ) := z - M.C_circ * cos φ + B P φ

lemma w_nonneg (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    0 ≤ w P φ z σ :=
  mul_nonneg (div_pos (sin_pos_on_cap (j_mem hz hs)) (sin_pos_on_cap hs)).le
    (G_nonneg P (r_mem hφ hz hs).2)

lemma w_continuousOn_label (hφ : φ ∈ Icc 0 π) (hs : σ ∈ Ioc 0 bCap) :
    ContinuousOn (fun z => w P φ z σ) (Icc (-1) 1) := by
  have hj : ContinuousOn (fun z => j z σ) (Icc (-1) 1) :=
    fun _ hz => (j_hasDerivAt hz hs).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun z => r φ z σ) (Icc (-1) 1) :=
    fun _ hz => (r_hasDerivAt φ hz hs).continuousAt.continuousWithinAt
  exact ((continuous_sin.comp_continuousOn hj).div_const (sin σ)).mul
    ((G_continuous P).comp hr (fun _ hz => r_mem hφ hz hs))

lemma w_monotone (hφ : φ ∈ Icc 0 π) (hs : σ ∈ Ioc 0 bCap) :
    MonotoneOn (fun z => w P φ z σ) (Icc (-1) 1) := by
  intro z hz y hy hzy
  have hj := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (j_mem hz hs).1.le)
    ((j_mem hy hs).2.trans bCap_lt_half_pi.le) ((j_strictMono hs).monotone hzy)
  exact mul_le_mul (div_le_div_of_nonneg_right hj (sin_pos_on_cap hs).le)
    (G_monotone P (r_mem hφ hz hs) (r_mem hφ hy hs) ((r_strictMono φ hs).monotone hzy))
    (G_nonneg P (r_mem hφ hz hs).2)
    (div_pos (sin_pos_on_cap (j_mem hy hs)) (sin_pos_on_cap hs)).le

lemma w_one (φ : ℝ) (hs : σ ∈ Ioc 0 bCap) : w P φ 1 σ = G P φ := by
  rw [w, j_one, r_one, div_self (sin_pos_on_cap hs).ne', one_mul]

lemma w_one_sub (φ z : ℝ) (hs : σ ∈ Ioc 0 bCap) :
    w P φ 1 σ - (1 - z) = A₁ P φ z := by
  rw [w_one P φ hs, G, G_of, A₁]
  ring

def Gslope (x : ℝ) :=
  if x < T M then 0 else if x ≤ F M then G' P x else M.C_circ * sin x

lemma Gslope_middle (hx : x ∈ Icc (T M) (F M)) : Gslope P x = G' P x := by
  rw [Gslope, ite_eq_right hx.1.not_gt, ite_eq_left hx.2]

lemma Gslope_nonneg (hx : x ≤ π) : 0 ≤ Gslope P x := by
  unfold Gslope
  split_ifs with ht hf
  · exact le_rfl
  · linarith [(G'_bounds P ⟨le_of_not_gt ht, hf⟩).1]
  exact mul_nonneg (C_pos M).le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [M.hr0_bounds]) hx)

def massWith (x a d : ℝ) := (cos a * G P x + sin a * d) / (1 + cos a)

def m (x a : ℝ) := massWith P x a (Gslope P x)

lemma massWith_nonneg (hx : x ≤ π) (ha : a ∈ Ioc 0 bCap) (hd : 0 ≤ d) :
    0 ≤ massWith P x a d := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  exact div_nonneg (add_nonneg (mul_nonneg hc.le (G_nonneg P hx))
    (mul_nonneg (sin_pos_on_cap ha).le hd)) (by positivity)

lemma m_nonneg (hx : x ≤ π) (ha : a ∈ Ioc 0 bCap) : 0 ≤ m P x a :=
  massWith_nonneg P hx ha (Gslope_nonneg P hx)

lemma m_below (hx : x < T M) (a : ℝ) : m P x a = 0 := by
  simp [m, massWith, G_left P hx.le, Gslope, hx]

lemma mass_test_middle (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap) :
    (1 + cos a) * (m P x a - 1) =
      -1 - M.C_circ * cos (x + a) + cos a * B P x + sin a * B' P x := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rw [m, Gslope_middle P hx, massWith, mul_sub, mul_div_cancel₀ _ (by positivity : 1 + cos a ≠ 0),
    G, G_of, G', cos_add]
  ring

lemma mass_test_right (hx : F M ≤ x) (ha : a ∈ Ioc 0 bCap) :
    (1 + cos a) * (massWith P x a (M.C_circ * sin x) - 1) =
      -1 - M.C_circ * cos (x + a) := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rw [massWith, mul_sub, mul_div_cancel₀ _ (by positivity : 1 + cos a ≠ 0),
    G_right P hx, cos_add]
  ring

lemma G_hasDerivAt_of_ne (ht : x ≠ T M) (hf : x ≠ F M) : HasDerivAt (G P) (Gslope P x) x := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [Gslope, ite_eq_left h]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy using G_left P (le_of_lt hy)
  rcases lt_or_gt_of_ne hf with k | k
  · rw [Gslope_middle P ⟨h.le, k.le⟩]
    exact (G_hasDerivWithinAt P ⟨h.le, k.le⟩).hasDerivAt (Icc_mem_nhds h k)
  rw [Gslope, ite_eq_right h.not_gt, ite_eq_right k.not_ge]
  have hd := ((hasDerivAt_cos x).const_mul M.C_circ).const_sub 1
  rw [mul_neg, neg_neg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds k] with y hy using G_right P (le_of_lt hy)

lemma w_hasDerivWithinAt_of_slope {s t : Set ℝ}
    (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hg : HasDerivWithinAt (G P) d t (r φ z σ))
    (hmap : MapsTo (fun ζ => r φ ζ σ) s t) :
    HasDerivWithinAt (fun ζ => w P φ ζ σ) (massWith P (r φ z σ) (j z σ) d) s z := by
  have h₁ := ((j_hasDerivAt hz hs).sin.div_const (sin σ)).hasDerivWithinAt (s := s)
  have h₂ := hg.comp_of_eq z (r_hasDerivAt φ hz hs).hasDerivWithinAt hmap rfl
  have hd := h₁.mul h₂
  have hsin := sin_pos_on_cap hs
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem hz hs))
  have he : cos (j z σ) * (sin σ / (1 + cos (j z σ))) / sin σ * G P (r φ z σ) +
      sin (j z σ) / sin σ * (d * (sin σ / (1 + cos (j z σ)))) =
      massWith P (r φ z σ) (j z σ) d := by
    unfold massWith
    field_simp
  rw [← he]
  exact hd

lemma w_hasDerivAt (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (ht : r φ z σ ≠ T M) (hf : r φ z σ ≠ F M) :
    HasDerivAt (fun ζ => w P φ ζ σ) (m P (r φ z σ) (j z σ)) z :=
  (w_hasDerivWithinAt_of_slope P hz hs (G_hasDerivAt_of_ne P ht hf).hasDerivWithinAt
    (mapsTo_univ _ univ)).hasDerivAt Filter.univ_mem

private lemma w_incident {dL dR : ℝ} (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hr : r φ z σ = x) (hL : HasDerivWithinAt (G P) dL (Iic x) x)
    (hR : HasDerivWithinAt (G P) dR (Ici x) x) :
    HasDerivWithinAt (fun ζ => w P φ ζ σ) (massWith P x (j z σ) dL) (Iic z) z ∧
    HasDerivWithinAt (fun ζ => w P φ ζ σ) (massWith P x (j z σ) dR) (Ici z) z := by
  subst x
  have hm := (r_strictMono φ hs).monotone
  exact ⟨w_hasDerivWithinAt_of_slope P hz hs hL (fun _ hy => hm hy),
    w_hasDerivWithinAt_of_slope P hz hs hR (fun _ hy => hm hy)⟩

lemma w_hasDerivWithinAt_T (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hr : r φ z σ = T M) :
    HasDerivWithinAt (fun ζ => w P φ ζ σ) 0 (Iic z) z ∧
    HasDerivWithinAt (fun ζ => w P φ ζ σ) (m P (T M) (j z σ)) (Ici z) z := by
  have hL : HasDerivWithinAt (G P) 0 (Iic (T M)) (T M) :=
    (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem (fun _ hy => G_left P hy) self_mem_Iic
  have hR : HasDerivWithinAt (G P) (G' P (T M)) (Ici (T M)) (T M) :=
    (G_hasDerivWithinAt P ⟨le_rfl, (cuts M).2.1.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (cuts M).2.1)
  have hd := w_incident P hz hs hr hL hR
  rw [m, Gslope_middle P ⟨le_rfl, (cuts M).2.1.le⟩]
  refine ⟨?_, hd.2⟩
  simpa only [massWith, G_left P le_rfl, mul_zero, add_zero, zero_div] using hd.1

lemma w_hasDerivWithinAt_F (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hr : r φ z σ = F M) :
    HasDerivWithinAt (fun ζ => w P φ ζ σ) (m P (F M) (j z σ)) (Iic z) z ∧
    HasDerivWithinAt (fun ζ => w P φ ζ σ)
      (massWith P (F M) (j z σ) (M.C_circ * sin (F M))) (Ici z) z := by
  rw [m, Gslope_middle P ⟨(cuts M).2.1.le, le_rfl⟩]
  exact w_incident P hz hs hr
    ((G_hasDerivWithinAt P ⟨(cuts M).2.1.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (cuts M).2.1))
    ((G_hasDeriv_right P ⟨le_rfl, (cuts M).2.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (cuts M).2.2))

end DelaunayDirect.EndRegions
