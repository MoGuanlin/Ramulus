module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.CompactValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set Core

variable {b j : ℕ} {σ t k z V k₁ k₂ z₁ z₂ : ℝ}

namespace Continuation

variable (r : Continuation b j σ t z)

theorem payoff_le_endpoint (bound : LiftBound b) (scores : CappedScoreBound b V)
    (hV : 3 / 2 ≤ V) {f : Vertex r.n → ℝ} (hf : f ∈ r.core.extensions k) (a : Bool) :
    r.payoff V f ≤ (if a then k else 0) + V * dist z (endpointFraction a : ℝ) := by
  have path := (r.core.travel_along 0 (endpointFraction a) (r.frac 0)).join r.travel id
  rw [mark_endpointFraction, endpoint_zero, r.initial, r.start, dist_comm] at path
  have hg := r.core.d_G_le_mul_travel bound scores hV path
  have h := (abs_sub_le_iff.mp (r.core.d_G_le_iff_labels.mp hg f hf.1)).2
  have he : f (.inl a) = exp σ * (if a then k else 0) := by
    cases a
    · simpa using hf.2.1
    · rw [hf.2.2, r.initial]; rfl
  rw [he] at h
  rw [payoff, div_le_iff₀ (exp_pos σ)]
  linarith only [h]

theorem score_k_secant (V : ℝ) (h : k₁ ≤ k₂) :
    r.score V k₂ - r.score V k₁ ∈ Icc 0 (k₂ - k₁) := by
  have hL := exp_pos σ
  have hd := mul_nonneg (sub_nonneg.mpr h) hL.le
  rw [score, score, payoff, payoff, ← sub_div, sub_sub_sub_cancel_right,
    maxLabel, maxLabel, r.initial]
  refine ⟨div_nonneg (sub_nonneg.mpr ?_) hL.le, (div_le_iff₀ hL).mpr ?_⟩
  · exact min_le_min le_rfl (add_le_add (mul_le_mul_of_nonneg_left h hL.le) le_rfl)
  · rw [sub_le_iff_le_add, add_min]
    exact min_le_min (le_add_of_nonneg_left hd) (le_of_eq (by ring))

def withStart (u : unitInterval) : Continuation b j σ t u :=
  { r with
    frac := Function.update r.frac 0 u
    start := by simp }

theorem length_withStart (u : unitInterval) :
    |(r.withStart u).length - r.length| ≤ dist (u : ℝ) z * exp σ := by
  obtain ⟨n, _, _, C, hL, _, a, w, rfl⟩ := r
  dsimp only [length, withStart]
  rw [← hL]
  cases n with
  | zero =>
    simp only [Finset.sum_of_isEmpty, zero_add, Fin.last_zero, Function.update_self]
    have hp := (R_pos b).le.trans (C.hL 0).1
    rw [← sub_mul, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le _ _ _) hp
  | succ n =>
    have hl : Fin.last (n + 1) ≠ 0 := by simp [Fin.ext_iff]
    simp only [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ,
      Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
      Function.update_of_ne hl, add_sub_add_right_eq_sub]
    rw [← C.dist_develop_across, ← C.dist_develop_across, ← C.dist_develop_along]
    exact abs_dist_sub_le _ _ _

theorem score_withStart (hV : 0 ≤ V) (k : ℝ) (u : unitInterval) :
    |r.score V k - (r.withStart u).score V k| ≤ V * |z - (u : ℝ)| := by
  have h := r.length_withStart u
  rw [dist_comm, Real.dist_eq] at h
  change |(_ - V * r.length) / exp σ -
    (r.core.maxLabel k r.vertex - V * (r.withStart u).length) / exp σ| ≤ _
  rw [← sub_div, sub_sub_sub_cancel_left, ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg hV, abs_of_pos (exp_pos σ), div_le_iff₀ (exp_pos σ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h hV

end Continuation

variable (hb : 32 ≤ b) (hj : j ≤ stepLimit b)
include hb hj

section Endpoints

variable (bound : LiftBound b) (scores : CappedScoreBound b V) (hV : 3 / 2 ≤ V)
include bound scores hV

theorem Qj_endpoints (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    |Qj b V j σ t k z| ≤ V * z ∧ |Qj b V j σ t k z - k| ≤ V * (1 - z) := by
  have hp : (σ, t, k, z) ∈ valueBox b := ⟨hσ, ht, hk, hz⟩
  obtain ⟨r, hr⟩ := exists_score_eq_Qj hb hj hp V
  have both (a : Bool) :
      |Qj b V j σ t k z - (if a then k else 0)| ≤ V * dist z (endpointFraction a : ℝ) := by
    have hi := r.payoff_le_endpoint bound scores hV (r.core.maxLabel_isGreatest hk).1 a
    have lo := (Continuation.stop hb hj hσ t hz a).score_le_Qj
      (show 0 ≤ V by linarith only [hV]) hk
    rw [Continuation.score_stop hb hj hσ hk hz] at lo
    rw [← hr] at lo ⊢
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hi, by linarith only [lo]⟩
  constructor
  · simpa [endpointFraction, Real.dist_eq, abs_of_nonneg hz.1] using both false
  · simpa [endpointFraction, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)] using both true

end Endpoints

theorem Qj_bound (bound : LiftBound b) (scores : CappedScoreBound b V)
    (hV : V ∈ Icc (3 / 2) (8 / 5)) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) : |Qj b V j σ t k z| ≤ 2 :=
  (Qj_endpoints hb hj bound scores hV.1 hσ ht hk hz).1.trans
    ((mul_le_of_le_one_right (by linarith only [hV.1]) hz.2).trans (by linarith only [hV.2]))

theorem Qj_mono_t (V : ℝ) (hσ : σ ∈ σRange b) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    MonotoneOn (fun t => Qj b V j σ t k z) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hp₁ : (σ, t₁, k, z) ∈ valueBox b := ⟨hσ, ht₁, hk, hz⟩
  obtain ⟨r, hr⟩ := exists_score_eq_Qj hb hj hp₁ V
  let s : Continuation b j σ t₂ z :=
    { r with first := fun i hi => (r.first i hi).trans (strictMonoOn_φ.monotoneOn ht₁ ht₂ h) }
  have hp₂ : (σ, t₂, k, z) ∈ valueBox b := ⟨hσ, ht₂, hk, hz⟩
  exact hr.symm.trans_le ((Qj_isGreatest hb hj hp₂).2 (s.score_mem hk))

theorem Qj_k_secant (V : ℝ) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk₁ : k₁ ∈ Icc (-1) 1) (hk₂ : k₂ ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) (h : k₁ ≤ k₂) :
    Qj b V j σ t k₂ z - Qj b V j σ t k₁ z ∈ Icc 0 (k₂ - k₁) := by
  have hp₁ : (σ, t, k₁, z) ∈ valueBox b := ⟨hσ, ht, hk₁, hz⟩
  have hp₂ : (σ, t, k₂, z) ∈ valueBox b := ⟨hσ, ht, hk₂, hz⟩
  obtain ⟨r, hr⟩ := exists_score_eq_Qj hb hj hp₁ V
  obtain ⟨s, hs⟩ := exists_score_eq_Qj hb hj hp₂ V
  constructor
  · rw [← hr]
    exact (r.score_k_secant V h).1.trans
      (sub_le_sub ((Qj_isGreatest hb hj hp₂).2 (r.score_mem hk₂)) le_rfl)
  · rw [← hs]
    exact (sub_le_sub le_rfl ((Qj_isGreatest hb hj hp₁).2 (s.score_mem hk₁))).trans
      (s.score_k_secant V h).2

theorem Qj_z_lipschitz (hV : 0 ≤ V) (hσ : σ ∈ σRange b) (ht : t ∈ Icc 0 1)
    (hk : k ∈ Icc (-1) 1) (hz₁ : z₁ ∈ Icc 0 1) (hz₂ : z₂ ∈ Icc 0 1) :
    |Qj b V j σ t k z₂ - Qj b V j σ t k z₁| ≤ V * |z₂ - z₁| := by
  have one {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      Qj b V j σ t k x - Qj b V j σ t k y ≤ V * |x - y| := by
    have hp : (σ, t, k, x) ∈ valueBox b := ⟨hσ, ht, hk, hx⟩
    obtain ⟨r, hr⟩ := exists_score_eq_Qj hb hj hp V
    rw [← hr]
    exact (sub_le_sub le_rfl ((r.withStart ⟨y, hy⟩).score_le_Qj hV hk)).trans
      ((le_abs_self _).trans (r.score_withStart hV k ⟨y, hy⟩))
  exact abs_sub_le_iff.mpr ⟨one hz₂ hz₁, by rw [abs_sub_comm z₂]; exact one hz₁ hz₂⟩

end DelaunayDirect.WeakPrice.UnitPolygon
