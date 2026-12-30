module

public import DelaunayDirect.WeakPrice.Repair.ReadingChart

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open MeasureTheory Set

variable {l : Level} {R : Rounding l} {F : Nodal l} {V T U k k' Y Z : ℝ}

def repairedReading (F : Nodal l) (V : ℝ) : Reading := fun T k Z =>
  (k + repairedH F V (a T) k (r Z)) / 2

theorem H_repairedReading (F : Nodal l) (V T k S : ℝ) :
    H (repairedReading F V) T k S = repairedH F V (a T) k S := by
  rw [H, repairedReading, r_z]
  ring

theorem repairedReading_ends (F : Nodal l) (V T k : ℝ) :
    repairedReading F V T k 0 = 0 ∧ repairedReading F V T k 1 = k := by
  unfold repairedReading
  rw [show r 0 = -1 by norm_num [r], show r 1 = 1 by norm_num [r],
    repairedH_endpoint F V _ _ isSign_neg_one, repairedH_endpoint F V _ _ isSign_one]
  constructor <;> ring

namespace Feasible

theorem repairedReading_reverse (hF : Feasible R F V) (T k Z : ℝ) :
    repairedReading F V T k Z = k + repairedReading F V T (-k) (1 - Z) := by
  unfold repairedReading
  rw [r_one_sub, hF.repairedH_reverse]
  ring

theorem repairedReading_label (hF : Feasible R F V) (ht : T ∈ Icc 0 1) (hz : Z ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hk' : k' ∈ Icc k 1) :
    repairedReading F V T k' Z - repairedReading F V T k Z ∈ Icc 0 (k' - k) := by
  have h := hF.repairedH_label (a_mem ht) (r_mem hz) ⟨hk.1.trans hk'.1, hk'.2⟩ hk
  rw [abs_of_nonneg (sub_nonneg.mpr hk'.1)] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold repairedReading
  constructor <;> linarith only [hl, hu]

theorem repairedReading_position (hF : Feasible R F V) (ht : T ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hy : Y ∈ Icc 0 1) (hz : Z ∈ Icc 0 1) :
    |repairedReading F V T k Y - repairedReading F V T k Z| ≤ (V + 3 * l.ε) * |Y - Z| := by
  have h := hF.repairedH_position (a_mem ht) hk (r_mem hy) (r_mem hz)
  rw [abs_r_sub_r] at h
  unfold repairedReading
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two, div_le_iff₀ two_pos]
  linarith only [h]

theorem monotoneOn_repairedReading_angle (hF : Feasible R F V) (hk : k ∈ Icc (-1) 1)
    (hz : Z ∈ Icc 0 1) : MonotoneOn (fun T => repairedReading F V T k Z) (Icc 0 1) := by
  intro T ht U hu htu
  have h := hF.antitoneOn_repairedH_angle hk (r_mem hz) (a_mem hu) (a_mem ht)
    (strictAntiOn_a.antitoneOn ht hu htu)
  exact div_le_div_of_nonneg_right (add_le_add_right h k) two_pos.le

theorem lipschitzOnWith_repairedReading (hF : Feasible R F V) :
    LipschitzOnWith (8 * l.B).toNNReal (onTriple (repairedReading F V)) Q := by
  have hk : LipschitzOnWith 1 (fun q : Triple => q.2.1) Q :=
    LipschitzOnWith.mk_one fun _ _ _ _ => (le_max_left _ _).trans (le_max_right _ _)
  have hH := hF.lipschitzOnWith_repairedH.comp lipschitzOnWith_readingChart
    readingChart_mapsTo_centeredBox
  have hK : 0 ≤ 2 * l.B + 1 + (V + 3 * l.ε) := by
    linarith only [l.B_pos, hF.price.1, l.ε_pos]
  refine LipschitzOnWith.of_dist_le' fun q hq q' hq' => ?_
  unfold onTriple repairedReading
  rw [Real.dist_eq, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos,
    ← Real.dist_eq, mul_right_comm (8 * l.B)]
  refine ((hk.add hH).dist_le_mul q hq q' hq').trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  norm_num [Real.coe_toNNReal _ hK]
  linarith only [l.twenty_lt_half_B, l.V₃_lt_two hF.price]

theorem input_repairedReading (hF : Feasible R F V) :
    Input (repairedReading F V) (V + 3 * l.ε) where
  price := ⟨by linarith only [hF.price.1, l.ε_pos], (l.V₃_lt_two hF.price).le⟩
  ends := fun T _ k _ => repairedReading_ends F V T k
  reverse := fun T _ k _ Z _ => hF.repairedReading_reverse T k Z
  label := fun _ ht _ hz _ hk _ hk' => hF.repairedReading_label ht hz hk hk'
  position := fun _ ht _ hk _ hy _ hz => hF.repairedReading_position ht hk hy hz
  regular := fun _ _ => ⟨_, _, self_mem_nhdsWithin, hF.lipschitzOnWith_repairedReading.mono
    fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩⟩

theorem repairedReading_tests (hF : Feasible R F V) {q : Triple} (hq : q ∈ Q) :
    (∃ p : FullPiece l, readingChart q ∈ p.region) ∧
    ∀ p : FullPiece l, readingChart q ∈ p.region →
      let J := jetAt (p.formula F V) (readingChart q)
      2 * onTriple (repairedReading F V) q - q.2.1 = J.val ∧
      HasJet (p.formula F V) (a q.1) q.2.1 (r q.2.2) J ∧
      CenteredTests (V + 3 * l.ε) (ell q.1) (-cosPhi q.1) q.2.1 (r q.2.2) J ∧
      |J.d₁| ≤ 2 * l.B := by
  have hX : (a q.1, q.2.1, r q.2.2) ∈ centeredBox := readingChart_mapsTo_centeredBox hq
  obtain ⟨hcover, hparts⟩ := hF.repairedH_tests hX
  refine ⟨hcover, fun p hp => ?_⟩
  obtain ⟨he, hj, hc, _, hd⟩ := hparts p hp
  rw [sin_a hq.1, cos_a hq.1] at hc
  refine ⟨?_, hj, hc, hd⟩
  have hv := H_repairedReading F V q.1 q.2.1 (r q.2.2)
  rw [H, z_r] at hv
  exact hv.trans (he.trans hj.value)

end Feasible

def readingJet (T k : ℝ) (J : Jet) : Jet :=
  ⟨(k + J.val) / 2, -J.d₁ / lambda T, (1 + J.d₂) / 2, J.d₃⟩

theorem HasJet.repairedReading {J : Jet} (h : HasJet (repairedH F V) (a T) k (r Z) J)
    (ht : T ∈ Ioo 0 1) : HasJet (repairedReading F V) T k Z (readingJet T k J) := by
  refine ⟨by rw [Repair.repairedReading, h.value]; rfl, ?_, ?_, ?_⟩
  · refine (((h.first.comp T (hasDerivAt_a ht)).const_add k).div_const 2).congr_deriv ?_
    simp only [readingJet]
    ring
  · exact ((hasDerivAt_id' k).add h.second).div_const 2
  · refine (((h.third.comp Z (hasDerivAt_r Z)).const_add k).div_const 2).congr_deriv ?_
    simp only [readingJet]
    ring

theorem Bf_readingJet (T k Z : ℝ) (J : Jet) :
    2 * Bf T k Z (readingJet T k J) = N (-1) (ell T) (-cosPhi T) k (r Z) J := by
  simp only [Bf, readingJet, N, ell, r]
  ring

theorem CenteredTests.readingJet_residuals {p : ℝ} {J : Jet}
    (h : CenteredTests p (ell T) (-cosPhi T) k (r Z) J) (ht : T ∈ Ioo 0 1) (hz : 0 < Z) :
    E p T k Z (readingJet T k J) = 0 ∧ M (readingJet T k J) = 0 := by
  constructor
  · have hp := (abs_nonneg _).trans h.2.2.1
    refine max_eq_right (sub_nonpos.mpr ((cone_le_iff (mul_pos (ell_pos ht) hz) hp).mpr
      ⟨h.2.2.1, ?_⟩))
    have hn := h.2.2.2 (-1) isSign_neg_one
    rw [← Bf_readingJet, show 1 - -1 * r Z = 2 * Z by unfold r; ring] at hn
    change Bf T k Z (readingJet T k J) ≤ ell T * Z * Real.sqrt (p ^ 2 - J.d₃ ^ 2)
    linarith only [hn]
  · exact max_eq_right (neg_nonpos.mpr (div_nonneg (neg_nonneg.mpr h.2.1) (lambda_pos T).le))

theorem Feasible.ae_repairedReading_identities (hF : Feasible R F V) :
    ∀ᵐ q ∂volume.restrict Q,
      let J := jetAt (repairedH F V) (readingChart q)
      let Y := jetAt (repairedReading F V) q
      Y = readingJet q.1 q.2.1 J ∧
      2 * Bf q.1 q.2.1 q.2.2 Y = N (-1) (ell q.1) (-cosPhi q.1) q.2.1 (r q.2.2) J ∧
      E (V + 3 * l.ε) q.1 q.2.1 q.2.2 Y = 0 ∧ M Y = 0 := by
  filter_upwards [ae_mem_interior_Q, hF.ae_repairedH_tests_readingChart] with q hq h
  rw [interior_Q] at hq
  have he := (h.1.repairedReading hq.1).jet_eq
  change jetAt (repairedReading F V) q = _ at he
  refine ⟨he, ?_⟩
  rw [he]
  exact ⟨Bf_readingJet _ _ _ _, h.2.1.readingJet_residuals hq.1 hq.2.2.1⟩

theorem Feasible.weakReading_repairedReading (hF : Feasible R F V) :
    WeakReading (repairedReading F V) (V + 3 * l.ε) :=
  ⟨hF.input_repairedReading, hF.ae_repairedReading_identities.mono fun _ h => h.2.2⟩

end DelaunayDirect.WeakPrice.Repair
