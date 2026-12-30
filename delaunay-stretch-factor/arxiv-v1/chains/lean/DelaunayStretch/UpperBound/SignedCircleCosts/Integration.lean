module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Differential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Filter
open scoped Topology

variable {R : ODERootData} (C : UpperNumericCertificate R) {O : Disk} {a b φ ψ e : ℝ}

section Comparison
include C

theorem continuousOn_sweepPrice (hg : ∀ t ∈ Icc a b, Gate O t (sweepDir a φ t)) :
    ContinuousOn (sweepPrice R O a φ) (Icc a b) := by
  have hmap : MapsTo (sweepParam O a φ) (Icc a b) (Icc (-1 : ℝ) 1) :=
    fun t ht => Ioo_subset_Icc_self (hg t ht).param_mem
  intro θ hθ
  have hh := (hasDerivAt_halfWidth O θ).continuousAt.continuousWithinAt (s := Icc a b)
  rcases hg θ hθ with ⟨_, hs⟩ | ⟨hp, _, _⟩
  · have hl := (hasDerivAt_sweepParam hs).continuousAt.continuousWithinAt (s := Icc a b)
    exact hh.mul ((C.continuousOn_g _ (hmap hθ)).comp hl hmap)
  · have hz : halfWidth O θ = 0 := by rcases hp with rfl | rfl <;> simp [halfWidth]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn C.continuousOn_g
    have ht : Tendsto (halfWidth O) (𝓝[Icc a b] θ) (𝓝 0) := hz ▸ hh.tendsto
    rw [ContinuousWithinAt, sweepPrice, hz, zero_mul]
    refine ht.zero_mul_isBoundedUnder_le (g := R.g ∘ sweepParam O a φ)
      (isBoundedUnder_of_eventually_le (a := B) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hB _ (hmap ht)

theorem continuousOn_sweepExcess (hg : ∀ t ∈ Icc a b, Gate O t (sweepDir a φ t)) :
    ContinuousOn (sweepExcess R O a φ) (Icc a b) :=
  ((continuousOn_const.mul continuousOn_id).add (continuousOn_sweepPrice C hg)).sub
    (continuousOn_const.mul (continuousOn_x_sweepVisit hg))

theorem differentialGap_near_one :
    ∀ᶠ c in 𝓝[≤] (1 : ℝ), ∀ v m, R.IncidentSlope v m → 1 / 2000 ≤ R.differentialGap v m c := by
  let K := {p : ℝ × ℝ | R.IncidentSlope p.1 p.2}
  let F := fun (c : ℝ) (p : ℝ × ℝ) => R.differentialGap p.1 p.2 c
  have hF : ContinuousOn F.uncurry (Icc 0 1 ×ˢ K) := by
    have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ => R.g q.2.1) (Icc 0 1 ×ˢ K) :=
      C.continuousOn_g.comp continuous_snd.fst.continuousOn fun _ h => C.incidentSlope_mem h.2
    dsimp only [Function.uncurry, F, ODERootData.differentialGap, Calibration.d]
    fun_prop
  obtain ⟨s, hs, hclose⟩ := C.isCompact_incidentSlope.mem_uniformity_of_prod hF
    (right_mem_Icc.mpr zero_le_one) (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1 / 2000))
  rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at hs
  filter_upwards [hs] with c hc v m hm
  have hd : dist (R.differentialGap v m c) (R.differentialGap v m 1) < 1 / 2000 :=
    hclose c hc (v, m) hm
  rw [Real.dist_eq, abs_lt] at hd
  linarith only [hd.1, C.differentialGap_one_ge hm]

end Comparison

private theorem le_affine_of_rightDeriv_le {f : ℝ → ℝ} {s t M : ℝ}
    (hst : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Ico s t, HasDerivWithinAt f (derivWithin f (Ici u) u) (Ici u) u ∧
      derivWithin f (Ici u) u ≤ M) :
    f t ≤ f s + M * (t - s) := by
  have hB (u : ℝ) : HasDerivAt (fun x => f s + M * (x - s)) M u := by
    simpa only [mul_one] using (((hasDerivAt_id' u).sub_const s).const_mul M).const_add (f s)
  exact image_le_of_deriv_right_le_deriv_boundary hc (fun u hu => (hd u hu).1)
    (by simp) (fun u _ => (hB u).continuousAt.continuousWithinAt)
    (fun u _ => (hB u).hasDerivWithinAt) (fun u hu => (hd u hu).2) (right_mem_Icc.mpr hst)

section Integration
include C

theorem antitoneOn_sweepExcess (ha : π / 2 ≤ a)
    (hg : ∀ t ∈ Icc a b, Gate O t (sweepDir a φ t)) :
    AntitoneOn (sweepExcess R O a φ) (Icc a b) := by
  intro s hs t ht hst
  have hc := (continuousOn_sweepExcess C hg).mono (Icc_subset_Icc hs.1 ht.2)
  simpa only [zero_mul, add_zero] using le_affine_of_rightDeriv_le hst hc
    (fun _ hu => sweepExcess_rightDeriv_nonpos C ha hg ⟨hs.1.trans hu.1, hu.2.trans_le ht.2⟩)

theorem sweepExcess_terminal_drop (ha : π / 2 ≤ a) (haπ : a < π)
    (hg : ∀ t ∈ Icc a π, Gate O t (sweepDir a φ t)) :
    ∃ s ∈ Ioo a π, sweepExcess R O a φ π ≤
      sweepExcess R O a φ s - O.radius * (1 / 2000) * (π - s) := by
  have hcos : Tendsto (fun t => -cos t) (𝓝 π) (𝓝[≤] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_cos.neg.tendsto' _ _ (by simp),
      Eventually.of_forall fun t => neg_le.mpr (neg_one_le_cos t)⟩
  have hnear := (eventually_gt_nhds haπ).and (hcos.eventually (differentialGap_near_one C))
  obtain ⟨s, hsπ, hs⟩ := nhdsLE_basis_Icc.eventually_iff.mp (hnear.filter_mono nhdsWithin_le_nhds)
  have has := (hs (left_mem_Icc.mpr hsπ.le)).1
  have hc := (continuousOn_sweepExcess C hg).mono (Icc_subset_Icc has.le le_rfl)
  refine ⟨s, ⟨has, hsπ⟩, ?_⟩
  rw [sub_eq_add_neg, ← neg_mul]
  refine le_affine_of_rightDeriv_le hsπ.le hc fun t ht => ?_
  have hst := hs (Ico_subset_Icc_self ht)
  obtain ⟨_, hgate⟩ := sweep_straddles hg ⟨hst.1, ht.2⟩
  obtain ⟨hd, m, hm, hbound⟩ := sweepExcess_rightDeriv C ⟨ha.trans hst.1.le, ht.2⟩ hgate
  exact ⟨hd.hasDerivWithinAt, hbound.trans (neg_le_neg
    (mul_le_mul_of_nonneg_left (hst.2 _ m hm) O.radius_pos.le))⟩

theorem sweepExcess_terminal_lt (ha : π / 2 ≤ a) (haπ : a < π)
    (hg : ∀ t ∈ Icc a π, Gate O t (sweepDir a φ t)) :
    sweepExcess R O a φ π < sweepExcess R O a φ a := by
  obtain ⟨s, hs, hdrop⟩ := sweepExcess_terminal_drop C ha haπ hg
  have hle := antitoneOn_sweepExcess C ha hg (left_mem_Icc.mpr haπ.le)
    (Ioo_subset_Icc_self hs) hs.1.le
  exact (hdrop.trans_lt (sub_lt_self _ (mul_pos (mul_pos O.radius_pos (by norm_num))
    (sub_pos.mpr hs.2)))).trans_le hle

end Integration

def gatePrice (R : ODERootData) (O : Disk) (θ φ e : ℝ) : ℝ :=
  halfWidth O θ * R.g (e * visitParam O θ φ)

@[simp] theorem gatePrice_zero (R : ODERootData) (O : Disk) (φ e : ℝ) :
    gatePrice R O 0 φ e = 0 := by simp [gatePrice, halfWidth]

@[simp] theorem gatePrice_pi (R : ODERootData) (O : Disk) (φ e : ℝ) :
    gatePrice R O π φ e = 0 := by simp [gatePrice, halfWidth]

theorem gatePrice_reflected (R : ODERootData) (O : Disk) (θ φ e : ℝ) :
    gatePrice R (reflected O) θ (-φ) (-e) = gatePrice R O θ φ e := by
  rw [gatePrice, visitParam_reflected, neg_mul_neg]
  rfl

theorem gatePrice_reversed (R : ODERootData) (O : Disk) (θ φ e : ℝ) :
    gatePrice R (reversed O) (π - θ) φ e = gatePrice R O θ φ (-e) := by
  rw [gatePrice, visitParam_reversed, mul_neg, gatePrice, neg_mul]
  simp [halfWidth, reversed, sin_pi_sub]

def circleExcess (R : ODERootData) (O : Disk) (a φ b ψ : ℝ) : ℝ :=
  O.radius * (b - a) - R.U_star * (x (visit O b ψ) - x (visit O a φ))

theorem circleExcess_reflected (R : ODERootData) (O : Disk) (a φ b ψ : ℝ) :
    circleExcess R (reflected O) a (-φ) b (-ψ) = circleExcess R O a φ b ψ := by
  rw [circleExcess, x_visit_reflected, x_visit_reflected]
  rfl

theorem circleExcess_reversed (R : ODERootData) (O : Disk) (a φ b ψ : ℝ) :
    circleExcess R (reversed O) (π - b) ψ (π - a) φ = circleExcess R O a φ b ψ := by
  rw [circleExcess, x_visit_reversed, x_visit_reversed, circleExcess]
  change O.radius * _ - _ = _
  ring

theorem circleExcess_add (R : ODERootData) (O : Disk) (a φ θ χ b ψ : ℝ) :
    circleExcess R O a φ θ χ + circleExcess R O θ χ b ψ = circleExcess R O a φ b ψ := by
  unfold circleExcess
  ring

theorem sweepExcess_sub (R : ODERootData) (O : Disk) (hturn : ψ - φ = sin a - sin b) :
    sweepExcess R O a φ b - sweepExcess R O a φ a =
      circleExcess R O a φ b ψ - (gatePrice R O a φ 1 - gatePrice R O b ψ 1) := by
  simp only [sweepExcess, sweepPrice, sweepParam, sweepVisit, sweepDir_start, sweepDir_end hturn,
    circleExcess, gatePrice, one_mul]
  ring

private theorem same_sign_sweep (R : ODERootData) (he : |e| = 1)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - e * sin b) :
    ∃ O' φ', (∀ t ∈ Icc a b, Gate O' t (sweepDir a φ' t)) ∧
      circleExcess R O a φ b ψ - (gatePrice R O a φ e - gatePrice R O b ψ e) =
        sweepExcess R O' a φ' b - sweepExcess R O' a φ' a := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · simp only [one_mul] at hturn
    exact ⟨O, φ, sweep_gates ha hb hφ hψ hturn, (sweepExcess_sub R O hturn).symm⟩
  · have ht : -ψ - -φ = sin a - sin b := by linarith
    refine ⟨reflected O, -φ, sweep_gates ha.reflect hb.reflect (by rwa [abs_neg])
      (by rwa [abs_neg]) ht, ?_⟩
    rw [sweepExcess_sub R _ ht, circleExcess_reflected, ← gatePrice_reflected R O a φ (-1),
      ← gatePrice_reflected R O b ψ (-1), neg_neg]

include C

theorem same_sign_cost (he : |e| = 1) (hna : π / 2 ≤ a) (hab : a ≤ b)
    (ha : Gate O a φ) (hb : Gate O b ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a - e * sin b) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ e := by
  obtain ⟨_, _, hg, hdiff⟩ := same_sign_sweep R he ha hb hφ hψ hturn
  rw [← sub_nonpos, hdiff, sub_nonpos]
  exact antitoneOn_sweepExcess C hna hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem same_sign_terminal_cost (he : |e| = 1) (hna : π / 2 ≤ a) (haπ : a < π)
    (ha : Gate O a φ) (hb : Gate O π ψ) (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2)
    (hturn : ψ - φ = e * sin a) :
    circleExcess R O a φ π ψ < gatePrice R O a φ e := by
  obtain ⟨_, _, hg, hdiff⟩ := same_sign_sweep R he ha hb hφ hψ (by simpa using hturn)
  rw [gatePrice_pi, sub_zero] at hdiff
  rw [← sub_neg, hdiff, sub_neg]
  exact sweepExcess_terminal_lt C hna haπ hg

end DelaunayStretch.SignedCircleCosts
