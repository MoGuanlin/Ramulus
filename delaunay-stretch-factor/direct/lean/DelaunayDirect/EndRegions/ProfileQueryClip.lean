import DelaunayDirect.EndRegions.ProfileClip
import DelaunayDirect.EndRegions.ProfileQuerySharp

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set ProfileInterval

variable {a b c r t : ℝ} {U f : ℝ → ℝ} {J : Set ℝ}
    {T C R₀ A B Δ : ProfileInterval}

abbrev ProfileGEval := ProfileInterval × ProfileInterval × ProfileInterval

abbrev ProfileGEval.g (D : ProfileGEval) := D.1
abbrev ProfileGEval.gp (D : ProfileGEval) := D.2.1
abbrev ProfileGEval.gpp (D : ProfileGEval) := D.2.2

def ProfileEval.smoothG (E : ProfileEval) (A B : ProfileInterval) : ProfileGEval :=
  (1 - A + E.v, B + E.vp, A + E.vpp)

namespace ProfileGEval

variable {D W : ProfileGEval}

def clip (D : ProfileGEval) (T R₀ : ProfileInterval) : ProfileGEval :=
  if T.snd < R₀.fst then 0 else if R₀.snd < T.fst then D else D ⊔ 0

lemma clip_below (D : ProfileGEval) (h : T.snd < R₀.fst) : D.clip T R₀ = 0 :=
  ite_eq_left h

lemma clip_above (D : ProfileGEval) (h : R₀.snd < T.fst) : D.clip T R₀ = D := by
  have hn := (R₀.fst_le_snd.trans (h.le.trans T.fst_le_snd)).not_gt
  rw [clip, ite_eq_right hn, ite_eq_left h]

lemma clip_overlap (D : ProfileGEval) (hl : R₀.fst ≤ T.snd) (hu : T.fst ≤ R₀.snd) :
    D.clip T R₀ = D ⊔ 0 := by
  rw [clip, ite_eq_right hl.not_gt, ite_eq_right hu.not_gt]

lemma zero_le_clip (D : ProfileGEval) (ht : t ∈ R₀) (hr : r ∈ T) (hl : r ≤ t) :
    0 ≤ D.clip T R₀ := by
  rcases lt_or_ge T.snd R₀.fst with h | h
  · rw [clip_below D h]
  rw [clip_overlap D h (hr.1.trans (hl.trans ht.2))]
  exact le_sup_right

lemma le_clip (D : ProfileGEval) (ht : t ∈ R₀) (hr : r ∈ T) (hu : t ≤ r) :
    D ≤ D.clip T R₀ := by
  rcases lt_or_ge R₀.snd T.fst with h | h
  · rw [clip_above D h]
  rw [clip_overlap D (ht.1.trans (hu.trans hr.2)) h]
  exact le_sup_left

structure OnBranch (D : ProfileGEval) (f : ℝ → ℝ) (J : Set ℝ) (r : ℝ) : Prop where
  value : f r ∈ D.g
  slope : ∃ d ∈ D.gp, HasDerivWithinAt f d J r
  second : ∃ k ∈ D.gpp, HasDerivWithinAt (derivWithin f J) k J r

lemma OnBranch.mono (h : D.OnBranch f J r) (hw : D ≤ W) : W.OnBranch f J r := by
  obtain ⟨d, hd, hd'⟩ := h.slope
  obtain ⟨k, hk, hk'⟩ := h.second
  exact ⟨widen hw.1 h.value, ⟨d, widen hw.2.1 hd, hd'⟩, k, widen hw.2.2 hk, hk'⟩

theorem OnBranch.ranges (h : D.OnBranch f J r) (hu : UniqueDiffWithinAt ℝ J r) :
    f r ∈ D.g ∧ derivWithin f J r ∈ D.gp ∧ derivWithin (derivWithin f J) J r ∈ D.gpp := by
  obtain ⟨d, hd, hd'⟩ := h.slope
  obtain ⟨k, hk, hk'⟩ := h.second
  rw [hd'.derivWithin hu, hk'.derivWithin hu]
  exact ⟨h.value, hd, hk⟩

structure Encloses (D : ProfileGEval) (f : ℝ → ℝ) (t b r : ℝ) : Prop where
  left : r ≤ t → D.OnBranch f (Iic t) r
  right : t ≤ r → D.OnBranch f (Icc t b) r

lemma Encloses.mono (h : D.Encloses f t b r) (hw : D ≤ W) : W.Encloses f t b r :=
  ⟨fun hl => (h.left hl).mono hw, fun hu => (h.right hu).mono hw⟩

lemma Encloses.value (h : D.Encloses f t b r) : f r ∈ D.g :=
  (le_total r t).elim (fun hl => (h.left hl).value) (fun hu => (h.right hu).value)

theorem Encloses.slope_left (h : D.Encloses f t b r) (hr : r ≤ b) :
    ∃ d ∈ D.gp, HasDerivWithinAt f d (Iic r) r := by
  rcases le_or_gt r t with hl | hu
  · obtain ⟨d, hd, hf⟩ := (h.left hl).slope
    exact ⟨d, hd, hf.mono (Iic_subset_Iic.mpr hl)⟩
  obtain ⟨d, hd, hf⟩ := (h.right hu.le).slope
  exact ⟨d, hd, hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨hu, hr⟩)⟩

theorem Encloses.slope_right (h : D.Encloses f t b r) (hr : r < b) :
    ∃ d ∈ D.gp, HasDerivWithinAt f d (Ici r) r := by
  rcases lt_or_ge r t with hl | hu
  · obtain ⟨d, hd, hf⟩ := (h.left hl.le).slope
    exact ⟨d, hd, (hf.hasDerivAt (Iic_mem_nhds hl)).hasDerivWithinAt⟩
  obtain ⟨d, hd, hf⟩ := (h.right hu).slope
  exact ⟨d, hd, hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hu, hr⟩)⟩

end ProfileGEval

def ProfileQuery.G (q : ProfileQuery) (n : ℕ) (R : ℕ → ProfileRowData)
    (H : ProfileHulls) (C R₀ Δ A B : ProfileInterval) : ProfileGEval :=
  ((q.eval n R H C R₀ Δ).smoothG A B).clip q.time R₀

lemma stripG_eq_zero_of_le (hi : U (r0_of a) = c * cos (r0_of a) - 1) (hr : r ≤ r0_of a) :
    stripG a c U r = 0 := by
  rw [stripG_eq_comp_max hi, Function.comp_apply, max_eq_left hr, G_of, hi]
  ring

lemma stripG_zero_branch (hi : U (r0_of a) = c * cos (r0_of a) - 1) (hr : r ≤ r0_of a) :
    (0 : ProfileGEval).OnBranch (stripG a c U) (Iic (r0_of a)) r := by
  have hd (x : ℝ) (hx : x ∈ Iic (r0_of a)) :
      HasDerivWithinAt (stripG a c U) 0 (Iic (r0_of a)) x :=
    (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem (fun _ hy => stripG_eq_zero_of_le hi hy) hx
  have h₀ : (0 : ℝ) ∈ (0 : ProfileInterval) := NonemptyInterval.zero_mem_zero
  refine ⟨by rw [stripG_eq_zero_of_le hi hr]; exact h₀, ⟨0, h₀, hd r hr⟩, 0, h₀, ?_⟩
  exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem
    (fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Iic _ x hx)) hr

theorem stripG_query_below (hi : U (r0_of a) = c * cos (r0_of a) - 1)
    (ha : r0_of a ∈ R₀) (hr : r ∈ T) (hl : T.snd < R₀.fst) :
    (0 : ProfileGEval).Encloses (stripG a c U) (r0_of a) b r :=
  ⟨stripG_zero_branch hi, fun hu => ((hr.2.trans_lt (hl.trans_le ha.1)).not_ge hu).elim⟩

lemma stripG_second_within (hV : IsRegularODE a c (Icc (r0_of a) b) U)
    (hJ : UniqueDiffOn ℝ (Icc (r0_of a) b)) (hr : r ∈ Icc (r0_of a) b)
    (hb : 1 < c * sin r) :
    let J := Icc (r0_of a) b
    HasDerivWithinAt (derivWithin (stripG a c U) J) (c * cos r + profileVpp c r (U r)) J r := by
  have he : IsIntegralCurveOn U (odeRHS c) (Icc (r0_of a) b) := fun x hx => (hV.2 x hx).2
  apply (profileG_second_within he hJ hr (hV.2 r hr).1 hb).congr_of_mem _ hr
  intro x hx
  rw [(stripG_slope_within hV hx).derivWithin (hJ x hx),
    (profileG_slope_within (he x hx)).derivWithin (hJ x hx)]

namespace IsProfileTable

variable {n : ℕ} {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ} {q : ProfileQuery}
    {H : ProfileHulls} {E : ProfileEval} (h : IsProfileTable a n R V Y)
include h

theorem smoothG (hc : c ∈ boxI) (hr : r ∈ Icc (r0_of a) (profileTime a n))
    (he : E.Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r)
    (ha : c * cos r ∈ A) (hb : c * sin r ∈ B) :
    (E.smoothG A B).OnBranch (stripG a c (V c)) (Icc (r0_of a) (profileTime a n)) r := by
  have hv := h.regular c hc
  have hu := h.uniqueDiff r hr
  have hd := he.slope
  have hk := he.second
  rw [(hv.2 r hr).2.derivWithin hu] at hd
  rw [(h.variations hc hr).1.derivWithin hu] at hk
  refine ⟨?_, ⟨_, mem_add hb hd, stripG_slope_within hv hr⟩, _, mem_add ha hk,
    stripG_second_within hv h.uniqueDiff hr (h.bounds hc hr).regular⟩
  rw [stripG, ite_eq_right hr.1.not_gt, G_of]
  exact mem_add (NonemptyInterval.sub_mem_sub _ _ NonemptyInterval.one_mem_one ha) he.state

theorem eval_G (ha : r0_of a ∈ R₀) (hc : c ∈ boxI) (hC : c ∈ C)
    (hr : r ∈ q.time) (hu : r ≤ profileTime a n)
    (ht : R₀.fst ≤ q.time.snd → q.Covers a ∧ IsProfileQueryHull n R q H ∧
      q.offset n ∈ Δ ∧ IsProfileQueryProducts q.time C A B) :
    (q.G n R H C R₀ Δ A B).Encloses
      (stripG a c (V c)) (r0_of a) (profileTime a n) r := by
  refine ⟨fun hl => (stripG_zero_branch (h.regular c hc).1 hl).mono
    (ProfileGEval.zero_le_clip _ ha hr hl), fun hl => ?_⟩
  obtain ⟨hy, hh, hδ, hp⟩ := ht (ha.1.trans (hl.trans hr.2))
  obtain ⟨hcos, hsin⟩ := hp.mem hC hr
  have he := h.eval hy hh ha hδ hc hC ⟨hr, hl, hu⟩
  exact (h.smoothG hc ⟨hl, hu⟩ he hcos hsin).mono (ProfileGEval.le_clip _ ha hr hl)

theorem slopes_at_clip {D : ProfileGEval} (hc : c ∈ boxI)
    (he : D.Encloses (stripG a c (V c)) (r0_of a) (profileTime a n) (r0_of a)) :
    let t := r0_of a
    let g := stripG a c (V c)
    let d := c * sin t + odeRHS c t (V c t)
    g t = 0 ∧ 0 ∈ D.g ∧ 0 ∈ D.gp ∧ HasDerivWithinAt g 0 (Iic t) t ∧
      d ∈ Ioo (0.95 : ℝ) 1.6 ∧ d ∈ D.gp ∧ HasDerivWithinAt g d (Ici t) t := by
  have ht : r0_of a < profileTime a n := by
    simpa only [profileTime_zero] using (profileTime_strictMono a) h.nonempty
  have hv := h.regular c hc
  have hz := stripG_eq_zero_of_le hv.1 le_rfl
  have hl : HasDerivWithinAt (stripG a c (V c)) 0 (Iic (r0_of a)) (r0_of a) :=
    (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem
      (fun _ hy => stripG_eq_zero_of_le hv.1 hy) self_mem_Iic
  have hr := (stripG_slope_within hv (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE ht)
  obtain ⟨l, hL, hdl⟩ := he.slope_left ht.le
  obtain ⟨d, hD, hdd⟩ := he.slope_right ht
  rw [(uniqueDiffWithinAt_Iic _).eq_deriv _ hdl hl] at hL
  rw [(uniqueDiffWithinAt_Ici _).eq_deriv _ hdd hr] at hD
  exact ⟨hz, hz ▸ he.value, hL, hl, (h.bounds hc (left_mem_Icc.mpr ht.le)).gSlope, hD, hr⟩

end IsProfileTable
end DelaunayDirect.EndRegions
