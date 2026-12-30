import DelaunayDirect.EndRegions.ProfileQueryHull

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set ProfileInterval
open scoped ContDiff Pointwise

variable {J : Set ℝ} {f : ℝ → ℝ} {t r a c : ℝ} {n : ℕ}
    {X D B O C Z Δ R₀ : ProfileInterval}

theorem profile_query_taylor (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f J)
    (hseg : uIcc t r ⊆ J) :
    (∃ s ∈ uIcc t r, f r = f t + (r - t) *
      (derivWithin f J t + (r - t) * derivWithin (derivWithin f J) J s / 2)) ∧
    (∃ u ∈ uIcc t r, derivWithin f J r =
      derivWithin f J t + (r - t) * derivWithin (derivWithin f J) J u) := by
  obtain ⟨s, hs, _, hv⟩ := profile_lagrange hJ hf hseg 1
  obtain ⟨u, hu, _, hd⟩ := profile_lagrange hJ (hf.derivWithin hJ le_rfl) hseg 0
  simp [profilePoly, Finset.sum_range_succ, profileCoeff_succ] at hv hd
  exact ⟨⟨s, hs, hv.trans (by ring)⟩, u, hu, hd.trans (by ring)⟩

theorem profile_query_taylor_mem (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f J)
    (hseg : uIcc t r ⊆ J) (hx : f t ∈ X) (hd : derivWithin f J t ∈ D)
    (ho : r - t ∈ O) (hb : ∀ s ∈ uIcc t r, derivWithin (derivWithin f J) J s ∈ B) :
    f r ∈ X + mul O (D + half (mul O B)) ∧ derivWithin f J r ∈ D + mul O B := by
  obtain ⟨⟨s, hs, he⟩, ⟨u, hu, he'⟩⟩ := profile_query_taylor hJ hf hseg
  rw [he, he']
  exact ⟨mem_add hx (mem_mul ho (mem_add hd (mem_half (mem_mul ho (hb s hs))))),
    mem_add hd (mem_mul ho (hb u hu))⟩

theorem profile_query_level_correction (hd : DifferentiableOn ℝ f boxI)
    (hz : ∀ d ∈ boxI, derivWithin f boxI d ∈ Z) (hx : f profileRef ∈ X)
    (hc : c ∈ boxI) (hC : c ∈ C) :
    f c ∈ X + mul (C - NonemptyInterval.pure profileRef) Z := by
  let L := C - NonemptyInterval.pure profileRef
  have hl : c - profileRef ∈ L :=
    NonemptyInterval.sub_mem_sub _ _ hC (NonemptyInterval.mem_pure_self _)
  have hi : f c - f profileRef ∈ (L : Set ℝ) * (Z : Set ℝ) :=
    profile_increment_mem (fun d h => (hd d h).hasDerivWithinAt) (convex_Icc _ _)
      profileRef_mem hc hl (fun _ h => hz _ (uIcc_subset_Icc profileRef_mem hc h))
  have hm : f c - f profileRef ∈ mul L Z := mul_subset Subset.rfl Subset.rfl hi
  simpa only [add_sub_cancel] using mem_add hx hm

def ProfileRowData.centerState (row : ProfileRowData) (H : ProfileHulls)
    (C Δ : ProfileInterval) : ProfileInterval :=
  horner row.vc Δ 14 + mul (C - NonemptyInterval.pure profileRef) H.z

def ProfileRowData.centerSlope (row : ProfileRowData) (H : ProfileHulls)
    (C Δ : ProfileInterval) : ProfileInterval :=
  horner (dc row.vc) Δ 13 + mul (C - NonemptyInterval.pure profileRef) H.zp

def ProfileQuery.off (q : ProfileQuery) (n : ℕ) (R₀ Δ : ProfileInterval) : ProfileInterval :=
  q.time - (R₀ + NonemptyInterval.pure ((q.centerRow n : ℝ) / 1024) + Δ)

lemma ProfileQuery.mem_off {q : ProfileQuery} (ha : r0_of a ∈ R₀)
    (hδ : q.offset n ∈ Δ) (hr : r ∈ q.time) :
    r - q.center a n ∈ q.off n R₀ Δ :=
  NonemptyInterval.sub_mem_sub _ _ hr (mem_add (mem_add ha (NonemptyInterval.mem_pure_self _)) hδ)

structure ProfileEval where
  v : ProfileInterval
  vp : ProfileInterval
  vpp : ProfileInterval
  z : ProfileInterval
  zp : ProfileInterval

structure ProfileEval.Contains (E : ProfileEval) (J : Set ℝ) (v z : ℝ → ℝ) (r : ℝ) : Prop where
  state : v r ∈ E.v
  slope : derivWithin v J r ∈ E.vp
  second : derivWithin (derivWithin v J) J r ∈ E.vpp
  level : z r ∈ E.z
  levelSlope : derivWithin z J r ∈ E.zp

def ProfileQuery.eval (q : ProfileQuery) (n : ℕ) (R : ℕ → ProfileRowData)
    (H : ProfileHulls) (C R₀ Δ : ProfileInterval) : ProfileEval :=
  let row := R (q.centerRow n)
  let dv := row.centerSlope H C Δ
  let off := q.off n R₀ Δ
  ⟨row.centerState H C Δ + mul off (dv + half (mul off H.vpp)),
    dv + mul off H.vpp, H.vpp, H.z, H.zp⟩

namespace IsProfileTable

variable {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ} {q : ProfileQuery}
    {H : ProfileHulls} (h : IsProfileTable a n R V Y)
include h

theorem center_reference (hδ : q.offset n ∈ Δ) :
    let row := R (q.centerRow n)
    let t := q.center a n
    let J := Icc (r0_of a) (profileTime a n)
    V profileRef t ∈ horner row.vc Δ 14 ∧
      derivWithin (V profileRef) J t ∈ horner (dc row.vc) Δ 13 := by
  have hi := q.centerRow_lt h.nonempty
  have ht := q.center_mem_cell a n
  have hm := profileCell_subset hi ht
  have hoff : q.center a n - profileTime a (q.centerRow n) ∈ Δ := by
    rwa [ProfileQuery.center, add_sub_cancel_left]
  obtain ⟨hv, hd⟩ := (h.row _ hi).polynomial _ ht Δ hoff
  dsimp only
  rw [((h.regular _ profileRef_mem).2 _ hm).2.derivWithin (h.uniqueDiff _ hm)]
  exact ⟨horner_subset (fun _ _ => Subset.rfl) Subset.rfl hv,
    slope_subset (fun _ _ => Subset.rfl) Subset.rfl hd⟩

theorem center_ranges (hh : IsProfileQueryHull n R q H) (hδ : q.offset n ∈ Δ)
    (hc : c ∈ boxI) (hC : c ∈ C) :
    let row := R (q.centerRow n)
    let t := q.center a n
    let J := Icc (r0_of a) (profileTime a n)
    V c t ∈ row.centerState H C Δ ∧
      derivWithin (V c) J t ∈ row.centerSlope H C Δ := by
  have ht := q.center_mem_span a n
  have hm := q.span_subset h.nonempty ht
  have hz (d : ℝ) (hd : d ∈ boxI) := h.level_ranges hh hd ht
  obtain ⟨hv, hd⟩ := h.center_reference hδ
  exact ⟨profile_query_level_correction (f := fun d => V d (q.center a n))
      (fun _ hc' => (h.level hc' hm).differentiableWithinAt) (fun d hc' => (hz d hc').1) hv hc hC,
    profile_query_level_correction
      (f := fun d => derivWithin (V d) (Icc (r0_of a) (profileTime a n)) (q.center a n))
      (fun _ hc' => (h.variations hc' hm).2.2.differentiableWithinAt)
      (fun d hc' => (hz d hc').2) hd hc hC⟩

theorem eval (hy : q.Covers a) (hh : IsProfileQueryHull n R q H)
    (ha : r0_of a ∈ R₀) (hδ : q.offset n ∈ Δ) (hc : c ∈ boxI) (hC : c ∈ C)
    (hr : r ∈ q.smoothPart a n) :
    (q.eval n R H C R₀ Δ).Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r := by
  obtain ⟨hx, hd⟩ := h.center_ranges hh hδ hc hC
  have hs := (ProfileQuery.segment_subset hy h.nonempty hr).trans (q.span_subset h.nonempty)
  obtain ⟨hv, hp⟩ := profile_query_taylor_mem h.uniqueDiff (h.smooth hc).1 hs hx hd
    (ProfileQuery.mem_off ha hδ hr.1) (fun _ hu => (h.segment_ranges hy hh hc hr hu).1)
  obtain ⟨hb, hz, hz', _⟩ := h.query_ranges hy hh hc hr
  exact ⟨hv, hp, hb, hz, hz'⟩

theorem eval_exact (hy : q.Covers a) (hc : c ∈ boxI) (hC : c ∈ C)
    (hr : r ∈ q.smoothPart a n) :
    (q.eval n R (q.hulls n R) C (NonemptyInterval.pure (r0_of a))
      (NonemptyInterval.pure (q.offset n))).Contains
        (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r :=
  h.eval hy (q.isHull n R) (NonemptyInterval.mem_pure_self _)
    (NonemptyInterval.mem_pure_self _) hc hC hr

end IsProfileTable
end DelaunayDirect.EndRegions
