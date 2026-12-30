import DelaunayDirect.SignChanges.FaceGeometry
import DelaunayDirect.SignChanges.EqualSign

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ProfileGrid

noncomputable section

variable {s v : PhysState} {f : ℝ → ℝ}

theorem mixed_displacement (hs : ClosedSat s) (hv : ClosedSat v)
    (hp : s.e = sin s.t) (hn : v.e = -sin v.t) (ha : v.alpha = s.alpha) :
    |v.φ - s.φ| = sin s.t + sin v.t := by
  rw [PhysState.alpha, PhysState.alpha, hp, hn] at ha
  rw [show v.φ - s.φ = sin s.t + sin v.t by linarith only [ha],
    abs_of_pos (add_pos hs.sin_pos hv.sin_pos)]

theorem mixed_guard_iff (hs : ClosedSat s) (hv : ClosedSat v)
    (hp : s.e = sin s.t) (hn : v.e = -sin v.t) (ha : v.alpha = s.alpha) :
    |v.φ - s.φ| ≤ s.t - v.t ↔ v.t + sin v.t ≤ s.t - sin s.t := by
  rw [mixed_displacement hs hv hp hn ha]
  constructor <;> intro h <;> linarith only [h]

theorem strictMonoOn_add_sin : StrictMonoOn (fun x => x + sin x) (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_id.add continuous_sin).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h := cos_lt_cos_of_nonneg_of_le_pi hx.1.le le_rfl hx.2
  rw [cos_pi] at h
  have hd : HasDerivAt (fun y => y + sin y) (1 + cos x) x :=
    (hasDerivAt_id' x).add (Real.hasDerivAt_sin x)
  rw [hd.deriv]
  linarith

def negativeExit (f : ℝ → ℝ) (s : PhysState) : PhysState :=
  ⟨s.φ + s.t - f s.t, f s.t, -sin (f s.t), s.h⟩

namespace SatFace

variable {T : ℝ} (h : SatFace s v) (hp : s.e = sin s.t) (hn : v.e = -sin v.t)
  (hf : IsExitInverse T f) (ha : s.t ∈ Icc T (π - T))

include h hp hn hf ha

theorem exit_bound : v.t ≤ f s.t ∧ f s.t ≤ T := by
  have hb := (mixed_guard_iff h.src h.dst hp hn h.alpha).mp h.guard
  have ht := hf.value _ ha
  exact ⟨(strictMonoOn_add_sin.le_iff_le (Ioo_subset_Icc_self h.dst.angle)
    ⟨ht.1.le, ht.2.trans (ha.1.trans h.src.angle.2.le)⟩).mp
    (hb.trans_eq (hf.equation _ ha).symm), ht.2⟩

theorem tight_iff : |v.φ - s.φ| = s.t - v.t ↔ v.t = f s.t := by
  rw [mixed_displacement h.src h.dst hp hn h.alpha]
  have he := hf.equation _ ha
  have ht := hf.value _ ha
  constructor
  · intro eq
    exact strictMonoOn_add_sin.injOn (Ioo_subset_Icc_self h.dst.angle)
      ⟨ht.1.le, ht.2.trans (ha.1.trans h.src.angle.2.le)⟩ (by linarith only [eq, he])
  · intro eq
    rw [eq]
    linarith only [he]

theorem exit_eq_of_tight (hg : |v.φ - s.φ| = s.t - v.t) : negativeExit f s = v := by
  have ht := (h.tight_iff hp hn hf ha).mp hg
  have eq := hf.equation _ ha
  rw [← ht] at eq
  have hv := h.alpha
  rw [PhysState.alpha, PhysState.alpha, hp, hn] at hv
  have hφ : s.φ + s.t - v.t = v.φ := by linarith only [eq, hv]
  rw [negativeExit, ← ht, hφ, ← hn, ← h.height]

theorem split_exit :
    SatFace s (negativeExit f s) ∧ SatFace (negativeExit f s) v ∧
      |(negativeExit f s).φ - s.φ| = s.t - f s.t := by
  obtain ⟨hb, ht⟩ := h.exit_bound hp hn hf ha
  have hu := ht.trans ha.1
  have he := hf.equation _ ha
  have ht' : f s.t ∈ Ioo 0 π := ⟨(hf.value _ ha).1, hu.trans_lt h.src.angle.2⟩
  have hα : (negativeExit f s).alpha = s.alpha := by
    dsimp only [negativeExit, PhysState.alpha]
    linarith only [hp, he]
  have g₁ : |(negativeExit f s).φ - s.φ| = s.t - f s.t := by
    dsimp only [negativeExit]
    rw [show s.φ + s.t - f s.t - s.φ = s.t - f s.t by ring, abs_of_nonneg (sub_nonneg.mpr hu)]
  have g₂ : |v.φ - (negativeExit f s).φ| ≤ f s.t - v.t := by
    have eq := h.alpha.trans hα.symm
    dsimp only [PhysState.alpha, negativeExit] at eq ⊢
    rw [show v.φ - (s.φ + s.t - f s.t) = sin v.t - sin (f s.t) by linarith only [eq, hn],
      abs_sub_comm]
    exact (abs_sin_sub_sin_le _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr hb))
  obtain ⟨first, second⟩ := h.subfaces (w := negativeExit f s) ht'
    ((abs_neg _).trans (abs_of_pos (sin_pos_of_pos_of_lt_pi ht'.1 ht'.2))) rfl hα g₁.le g₂
  exact ⟨first, second, g₁⟩

end SatFace

variable {M : MatchingRootBounds} {P : ProfileBounds M} {n : SignChangeBounds}
  {K K₀ : PhysState → ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

def endCosts (P : ProfileBounds M) (φ t h : ℝ) : Set ℝ :=
  (fun y => rawK C (profileB P) t y - C * h * sin (φ - y)) '' Icc t (π - t)

def exitOffer (P : ProfileBounds M) (f : ℝ → ℝ) (φ u A : ℝ) :=
  (A - P_pi2 + C * cos A * sin φ +
    sInf (endCosts P (π - φ - A + f A) (f A) (-(cos A * cos φ + sin A * u)))) / sin A

def trialPrice (c : ℝ) (K : PhysState → ℝ) (s : PhysState) :=
  (s.t - P_pi2 + K s + c * cos s.t * sin s.φ) / sin s.t

structure PriceFormulas (P : ProfileBounds M)
    (f : ℝ → ℝ) (K K₀ : PhysState → ℝ) : Prop where
  inverse : IsExitInverse T f
  reflect : ∀ {s}, ClosedSat s → K (reflection s) = K s
  supp : ∀ {s}, ClosedSat s → K (supplement s) = -K s
  lower : ∀ {s}, ClosedSat s → s.e = sin s.t → s.t ≤ T →
    IsLeast (endCosts P s.φ s.t s.h) (K s)
  median : ∀ {s}, ClosedSat s → s.e = sin s.t → s.t ∈ Icc T F →
    ∀ u, |u| ≤ sin s.φ → s.h = cos s.t * cos s.φ + sin s.t * u →
    ∃ L U, IsGreatest (exitOffer P f s.φ u '' Icc s.t F) L ∧
      IsGreatest (exitOffer P f s.φ (-u) '' Icc (π - s.t) F) (-U) ∧ L ≤ U ∧
      trialPrice C K s = min (max L (trialPrice C K₀ s)) U

structure FaceInputs (n : SignChangeBounds) (P : ProfileBounds M)
    (f : ℝ → ℝ) (K K₀ : PhysState → ℝ) : Prop extends PriceFormulas P f K K₀ where
  ends : ∀ {s v}, SatFace s v → s.t ∈ Iic T ∪ Ici F → v.t ∈ Iic T ∪ Ici F → K v ≤ K s
  path : ∀ {s v}, SatFace s v → s.e = sin s.t → v.e = sin v.t →
    MiddlePath n P v.t s.t (K ∘ positiveAt s.alpha s.h) (K₀ ∘ positiveAt s.alpha s.h)

namespace FaceInputs

variable (d : FaceInputs n P f K K₀)
include d

theorem positive (h : SatFace s v) (hs : s.e = sin s.t) (hv : v.e = sin v.t) :
    K v ≤ K s := by
  have ends : MonotoneOn (K ∘ positiveAt s.alpha s.h) (Icc v.t s.t ∩ (Iic T ∪ Ici F)) :=
    fun _ hx _ hy hxy => d.ends (h.on_path hs hv hx.1 hy.1 hxy) hy.2 hx.2
  have hm := equal_sign n P d.inverse ends (d.path h hs hv)
  simpa only [Function.comp_apply, h.positiveAt_dst hv, positiveAt_eq hs] using
    hm (left_mem_Icc.mpr h.time) (right_mem_Icc.mpr h.time) h.time

theorem negative (h : SatFace s v) (hs : s.e = -sin s.t) (hv : v.e = -sin v.t) :
    K v ≤ K s := by
  have hp := d.positive h.reflect (by simp [reflection, hs]) (by simp [reflection, hv])
  rwa [d.reflect h.dst, d.reflect h.src] at hp

theorem lower_clamp (hs : ClosedSat s) (hp : s.e = sin s.t) (ha : s.t ∈ Icc T F)
    {u A : ℝ} (hu : |u| ≤ sin s.φ) (he : s.h = cos s.t * cos s.φ + sin s.t * u)
    (hA : A ∈ Icc s.t F) : exitOffer P f s.φ u A ≤ trialPrice C K s := by
  obtain ⟨L, U, hL, _, order, med⟩ := d.median hs hp ha u hu he
  rw [med]
  exact (hL.2 (mem_image_of_mem _ hA)).trans (le_min (le_max_left _ _) order)

theorem offer_eq (ha : s.t ∈ Icc T F) {u : ℝ} (he : s.h = cos s.t * cos s.φ + sin s.t * u)
    (hw : ClosedSat (negativeExit f s)) :
    exitOffer P f s.φ u s.t =
      (s.t - P_pi2 + C * cos s.t * sin s.φ + K (negativeExit f s)) / sin s.t := by
  have eq := (d.lower hw.reflect (by simp [reflection, negativeExit])
    (d.inverse.value _ ha).2).csInf_eq
  rw [d.reflect hw] at eq
  change sInf (endCosts P (π - (s.φ + s.t - f s.t)) (f s.t) (-s.h)) = K (negativeExit f s) at eq
  rw [show π - (s.φ + s.t - f s.t) = π - s.φ - s.t + f s.t by ring] at eq
  rw [exitOffer, ← he, eq]

theorem immediate (hs : ClosedSat s) (hp : s.e = sin s.t) (ha : s.t ∈ Icc T F)
    (hw : ClosedSat (negativeExit f s)) : K (negativeExit f s) ≤ K s := by
  obtain ⟨u, hu, he⟩ := hs.trial_coord
  have hi := d.lower_clamp hs hp ha hu he (left_mem_Icc.mpr ha.2)
  rw [d.offer_eq ha he hw, trialPrice, div_le_div_iff_of_pos_right hs.sin_pos] at hi
  linarith only [hi]

theorem from_middle (h : SatFace s v) (hp : s.e = sin s.t) (hn : v.e = -sin v.t)
    (ha : s.t ∈ Icc T F) : K v ≤ K s := by
  obtain ⟨first, second, _⟩ := h.split_exit hp hn d.inverse ha
  exact (d.negative second rfl hn).trans (d.immediate h.src hp ha first.dst)

theorem positive_negative (h : SatFace s v) (hp : s.e = sin s.t) (hn : v.e = -sin v.t) :
    K v ≤ K s := by
  by_cases ha : s.t ∈ Icc T F
  · exact d.from_middle h hp hn ha
  by_cases hb : v.t ∈ Icc T F
  · have hr := d.from_middle h.supp.reflect (by simp [reflection, supplement, hn])
      (by simp [reflection, supplement, hp])
      ⟨by dsimp [reflection, supplement]; linarith [hb.2], sub_le_sub_left hb.1 π⟩
    rwa [d.reflect h.src.supp, d.reflect h.dst.supp, d.supp h.src, d.supp h.dst,
      neg_le_neg_iff] at hr
  have outside {x : ℝ} (hx : x ∉ Icc T F) : x ∈ Iic T ∪ Ici F :=
    (lt_or_ge x T).elim (fun h => .inl h.le) fun h => .inr (le_of_not_ge fun k => hx ⟨h, k⟩)
  exact d.ends h (outside ha) (outside hb)

theorem sat_face (h : SatFace s v) : K v ≤ K s := by
  rcases eq_or_eq_neg_of_abs_eq h.src.label with hs | hs <;>
    rcases eq_or_eq_neg_of_abs_eq h.dst.label with hv | hv
  · exact d.positive h hs hv
  · exact d.positive_negative h hs hv
  · have hr := d.positive_negative h.reflect (by simp [reflection, hs]) (by simp [reflection, hv])
    rwa [d.reflect h.dst, d.reflect h.src] at hr
  · exact d.negative h hs hv

theorem saturated (hs : s.IsSaturated) (hv : v.IsSaturated) (h : IsFaceStep s v)
    (ha : v.alpha = s.alpha) : K v ≤ K s :=
  d.sat_face (.of_physical hs hv h ha)

end FaceInputs

end

end DelaunayDirect.SignChanges
