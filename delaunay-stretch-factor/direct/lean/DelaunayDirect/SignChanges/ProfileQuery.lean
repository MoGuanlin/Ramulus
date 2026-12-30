import DelaunayDirect.SignChanges.ProfileBlocks
import DelaunayDirect.SignChanges.ProfileIndices
import DelaunayDirect.SignChanges.ProfilePropagation

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval ProfileRanges ProfileRoot

noncomputable section

variable {a x : ℝ} {X : ExitInterval}

def queryBlocks (X : ExitInterval) := blockRange (firstIndex X) (lastIndex X)

def endpoint (x : ℝ) : Prof :=
  let eval := fun i => ev i (knotValue i) (point x)
  (eval (firstIndex (point x))).combine (eval (lastIndex (point x)))

theorem endpoint_eq_initial (ha : IsCosineRoot a) (hx : x ≤ r0_of a) :
    endpoint x = ev 0 initialValue (point x) := by
  obtain ⟨hl, hu⟩ := endpoint_below ha hx
  simp only [endpoint, hl, hu, Prof.combine_self, knotValue]

theorem queryBlocks_rBox : queryBlocks rBox = cellAt 8538 := by
  have hi : (firstIndex rBox : ℤ) = 8538 ∧ (lastIndex rBox : ℤ) = 8538 := by
    rw [rBox_raw]
    exact indices_raw _ _
  have h : firstIndex rBox = 8538 ∧ lastIndex rBox = 8538 := by exact_mod_cast hi
  rw [queryBlocks, h.1, h.2, blockRange_singleton]

variable {M : MatchingRootBounds} (P : ProfileBounds M)

local notation "T" => r0_of M.a0

theorem mem_queryBlocks (hs : Steps) (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) :
    (queryBlocks X).Contains P (max T x) (max T x ≤ 106 / 100) := by
  have hj := (query_indices (hx.1.trans hx.2) hr).2
  have hk := Ico_subset_Icc_self (index_step M.a0 x)
  exact (mem_blockRange P hs hj (index_mem M.ha0_root hx) hk).of_imp
    (angleOn_of_step M.ha0_root hk)

theorem mem_endpoint (hs : Steps) (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) :
    (endpoint x).Contains P (max T x) (max T x ≤ 106 / 100) := by
  have hj := (query_indices (hx.1.trans hx.2) hr).2
  obtain ⟨hl, hu⟩ := endpoint_indices hx
  have eval {i : ℕ} (hi : i ∈ Icc (firstIndex X) (lastIndex X))
      (hk : max T x ∈ Ico (knot M.a0 i) (knot M.a0 (i + 1))) :
      (ev i (knotValue i) (point x)).Contains P (max T x) (max T x ≤ 106 / 100) := by
    have hv := hi.2.trans_lt hj
    have h := Ico_subset_Icc_self hk
    exact (mem_ev_endpoint P hv (mem_knotValue P hs hv.le) (hs i hv) h).of_imp
      (angleOn_of_step M.ha0_root h)
  have hk := index_step M.a0 x
  rcases endpoint_choice M.ha0_root x with he | he
  · rw [he] at hk
    exact (eval hl hk).combine_left _
  · rw [he] at hk
    exact (eval hu hk).combine_right _

theorem mem_queryEndpoints (hs : Steps) (ho : X.lo ≤ X.hi) (hr : X.hi ≤ rBox.hi) :
    (endpoint X.lo).Contains P (max T X.lo) (max T X.lo ≤ 106 / 100) ∧
    (endpoint X.hi).Contains P (max T X.hi) (max T X.hi ≤ 106 / 100) :=
  ⟨mem_endpoint P hs hr (left_mem_Icc.mpr ho), mem_endpoint P hs hr (right_mem_Icc.mpr ho)⟩

def query (X : ExitInterval) : Prof :=
  let z := queryBlocks X
  let a := endpoint X.lo
  let c := endpoint X.hi
  let p := a.p.hull c.p
  { z with
    p := p
    v := z.v.inter (meanValueBox a.v (raw 0 X.widthUnits) p)
    b := if X.hi < (rat 105 100).lo then a.b.hull c.b else z.b }

theorem query_guard_raw (l h : ℤ) :
    (raw l h).hi < (rat 105 100).lo ↔ h < 18471795346636 := by
  rw [rat_raw _ (by decide)]
  exact ProfileSearch.grid_strictMono.lt_iff_lt

def queryDomain (a : ℝ) (X : ExitInterval) :=
  Icc (max (r0_of a) X.lo) (max (r0_of a) X.hi)

theorem mem_queryDomain (a : ℝ) (hx : x ∈ X.carrier) :
    max (r0_of a) x ∈ queryDomain a X :=
  ⟨max_le_max le_rfl hx.1, max_le_max le_rfl hx.2⟩

theorem queryDomain_subset {u : ℝ} (ht : r0_of a ≤ u) (hu : X.hi ≤ u) :
    queryDomain a X ⊆ Icc (r0_of a) u :=
  Icc_subset_Icc (le_max_left _ _) (max_le ht hu)

theorem queryDomain_grid (ha : IsCosineRoot a) (hr : X.hi ≤ rBox.hi) :
    queryDomain a X ⊆ Icc (r0_of a) (knot a cells) := by
  have ht := (knot_zero a).symm.le.trans ((knot_strictMono a).monotone (Nat.zero_le cells))
  exact queryDomain_subset ht
    ((hr.trans checks.2.2.2.1.le).trans (mem_coord ha cells).1)

theorem mem_queryWidth (hg : X.OnGrid) (ho : X.lo ≤ X.hi) (hx : x ∈ queryDomain a X) :
    x - max (r0_of a) X.lo ∈ (raw 0 X.widthUnits).carrier := by
  refine ⟨(show grid 0 = 0 by simp [grid]).le.trans (sub_nonneg.mpr hx.1), ?_⟩
  change x - max (r0_of a) X.lo ≤ grid X.widthUnits
  rw [hg.width_eq]
  exact (sub_le_sub_right hx.2 (max (r0_of a) X.lo)).trans
    ((max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self]; exact sub_nonneg.mpr ho) le_rfl))

local notation "S" => domExt M.a0

theorem mem_querySlope (hs : Steps) (hq : CurvatureChecks) (ho : X.lo ≤ X.hi)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ queryDomain M.a0 X) :
    derivWithin P.V_ext S x ∈ (query X).p.carrier := by
  obtain ⟨hl, hu⟩ := mem_queryEndpoints P hs ho hr
  have hm := (slope_strictMonoOn P hs hq).monotoneOn.mono (queryDomain_grid M.ha0_root hr)
  exact hull_covers hl.slope hu.slope (Icc_subset_uIcc (hm.mapsTo_Icc hx))

theorem mem_queryValue (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) :
    P.V_ext (max T x) ∈ (query X).v.carrier := by
  have ho := hx.1.trans hx.2
  have hm := mem_queryDomain M.a0 hx
  have h : Icc (max T X.lo) (max T x) ⊆ queryDomain M.a0 X := Icc_subset_Icc le_rfl hm.2
  have sub : queryDomain M.a0 X ⊆ S := (queryDomain_grid M.ha0_root hr).trans
    (Icc_subset_Icc le_rfl (last_lt M.ha0_root).le)
  have hl := (mem_queryEndpoints P hs ho hr).1.value
  exact mem_inter (mem_queryBlocks P hs hr hx).value
    (mem_meanValueBox (diffValue P) hm.1 (h.trans sub) hl (mem_queryWidth hg ho hm)
      (fun _ ht => mem_querySlope P hs hq ho hr (h ht)))

local notation "K" => knot M.a0 1788
local notation "H" => ExitInterval.lo (rat 105 100)

private theorem start_le_clock (a : ℝ) : r0_of a ≤ knot a 1788 :=
  (knot_zero a).symm.le.trans ((knot_strictMono a).monotone (Nat.zero_le 1788))

theorem query_cutoff_le : H ≤ 105 / 100 := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using (mem_rat 105 100).1

private theorem angleRate_neg {A B w p f : ℝ} (hA : 1 ≤ A) (hB : 1 < B) (hw : 0 < w)
    (hp : p ∈ Ioo 0 1) (hf : f < 0) : angleRate A B w p f < 0 := by
  have ha := sub_nonneg.mpr hA
  have hz := z_pos hp
  have hp₀ := hp.1
  have h : fixedRate A B p f < 0 := by
    unfold fixedRate
    refine add_neg_of_neg_of_nonpos ?_
      (div_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hz hf).le (by positivity))
    exact (sub_le_self _ (by positivity)).trans_lt
      (div_neg_of_neg_of_pos (neg_neg_of_pos (zero_lt_one.trans hB)) two_pos)
  exact div_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos h) (Np_pos hB hw hp)) (by positivity)

theorem betaRate_neg_tail (hs : Steps) (hq : CurvatureChecks) (hx : x ∈ Icc K H) :
    derivWithin P.beta_ext S x < 0 := by
  have ht := start_le_clock M.a0
  have hxR : x < P.R_zero :=
    (hx.2.trans query_cutoff_le).trans_lt (lt_trans (by norm_num) P.hR_bounds.1)
  have hR : P.R_zero ∈ Icc T (knot M.a0 cells) :=
    ⟨(ht.trans hx.1).trans hxR.le, (root_bounds P).2.le⟩
  have hg : x ∈ Icc T (knot M.a0 cells) := ⟨ht.trans hx.1, hxR.le.trans hR.2⟩
  have sub : Icc T (knot M.a0 cells) ⊆ S := Icc_subset_Icc le_rfl (last_lt M.ha0_root).le
  have hf := slope_strictMonoOn P hs hq hg hR hxR
  rw [slope_eq_deriv P (sub hR), P.hR_deriv] at hf
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc
    ⟨by linarith only [pi_gt_three, M.hr0_bounds.1, hg.1],
      by linarith only [pi_gt_three, hx.2, query_cutoff_le]⟩
  have hC : 0 < M.C_circ := lt_trans (by norm_num [C_lo15]) M.hC_lo
  have h := sub hg
  rw [derivWithin_beta P h]
  exact angleRate_neg (le_add_of_nonneg_right (mul_nonneg hC.le hc)) (coeffB_gt_one h)
    (lt_trans (by norm_num) (P.hV_ext_pos x h)) (profile_root P h).mem hf

theorem query_strictAntiOn (hs : Steps) (hq : CurvatureChecks) (hc : ClockChecks) :
    StrictAntiOn P.beta_ext (Icc T H) := by
  have sub : Icc T H ⊆ S := Icc_subset_Icc le_rfl (query_cutoff_le.trans (by norm_num))
  intro u hu v hv huv
  have h := uIcc_subset_Icc hu hv
  obtain ⟨z, hz, he⟩ := interval_increment (d := derivWithin P.beta_ext S)
    (fun t ht => (diffBeta P t ht).hasDerivWithinAt) (h.trans sub)
  have hn : derivWithin P.beta_ext S z < 0 := by
    rcases le_total z K with hl | hr
    · exact (clock_on_prefix P hs hc ⟨(h hz).1, hl⟩).1
    · exact betaRate_neg_tail P hs hq ⟨hr, (h hz).2⟩
  exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos hn (sub_pos.mpr huv))

theorem mem_queryBeta_of_anti (hs : Steps) (ho : X.lo ≤ X.hi) (hu : X.hi < H)
    (hm : AntitoneOn P.beta_ext (queryDomain M.a0 X)) (hx : x ∈ queryDomain M.a0 X) :
    P.beta_ext x ∈ (query X).b.carrier := by
  have hr := (hu.le.trans query_cutoff_le).trans
    (show (105 : ℝ) / 100 ≤ rBox.hi by rw [rBox_raw]; norm_num [raw, grid])
  have hb : max T X.hi ≤ 106 / 100 := max_le
    (M.hr0_bounds.2.le.trans (by norm_num)) ((hu.le.trans query_cutoff_le).trans (by norm_num))
  obtain ⟨hl, hh⟩ := mem_queryEndpoints P hs ho hr
  simp only [query, hu, ↓reduceIte]
  exact hull_covers (hl.beta ((max_le_max le_rfl ho).trans hb)) (hh.beta hb)
    (Icc_subset_uIcc' (hm.mapsTo_Icc hx))

theorem mem_queryBeta_clock (hs : Steps) (hc : ClockChecks) (hu : X.hi ≤ K)
    (hx : x ∈ X.carrier) : P.beta_ext (max T x) ∈ (query X).b.carrier := by
  have hm := (clock_monotonicity P hs hc).1.antitoneOn
  exact mem_queryBeta_of_anti P hs (hx.1.trans hx.2) (hu.trans_lt (clock_end M.ha0_root).2.1)
    (hm.mono (queryDomain_subset (start_le_clock M.a0) hu)) (mem_queryDomain M.a0 hx)

theorem mem_queryBeta_initial (hs : Steps) (hc : ClockChecks) (hu : X.hi ≤ (rat 104 100).hi)
    (hx : x ∈ X.carrier) : P.beta_ext (max T x) ∈ (query X).b.carrier :=
  mem_queryBeta_clock P hs hc (hu.trans (clock_end M.ha0_root).1.le) hx

theorem mem_queryBeta (hs : Steps) (hq : CurvatureChecks) (hc : ClockChecks)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) (ha : max T x ≤ 106 / 100) :
    P.beta_ext (max T x) ∈ (query X).b.carrier := by
  by_cases hu : X.hi < H
  · have ht := (start_le_clock M.a0).trans (clock_end M.ha0_root).2.1.le
    have hm := (query_strictAntiOn P hs hq hc).antitoneOn
    exact mem_queryBeta_of_anti P hs (hx.1.trans hx.2) hu
      (hm.mono (queryDomain_subset ht hu.le)) (mem_queryDomain M.a0 hx)
  · simp only [query, hu, ↓reduceIte]
    exact (mem_queryBlocks P hs hr hx).beta ha

theorem mem_query (hs : Steps) (hq : CurvatureChecks) (hc : ClockChecks) (hg : X.OnGrid)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) :
    (query X).Contains P (max T x) (max T x ≤ 106 / 100) := by
  have hz := mem_queryBlocks P hs hr hx
  exact ⟨mem_queryValue P hs hq hg hr hx,
    mem_querySlope P hs hq (hx.1.trans hx.2) hr (mem_queryDomain M.a0 hx), hz.curvature,
    mem_queryBeta P hs hq hc hr hx, hz.betaRate⟩

theorem mem_queryProfile (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) (ht : T ≤ x) :
    P.V_ext x ∈ (query X).v.carrier ∧ deriv P.V_ext x ∈ (query X).p.carrier ∧
      deriv (deriv P.V_ext) x ∈ (query X).q.carrier := by
  have hm := mem_queryDomain M.a0 hx
  have hp := mem_querySlope P hs hq (hx.1.trans hx.2) hr hm
  have hv := mem_queryValue P hs hq hg hr hx
  have hq' := (mem_queryBlocks P hs hr hx).curvature
  have he := queryDomain_grid M.ha0_root hr hm
  rw [max_eq_right ht] at he hp hv hq'
  have hd : x ∈ S := ⟨ht, he.2.trans (last_lt M.ha0_root).le⟩
  rw [← slope_eq_deriv P hd, ← curvature_eq_deriv P hd]
  exact ⟨hv, hp, hq'⟩

def vr := (query rBox).v

theorem mem_vr (hs : Steps) (hq : CurvatureChecks) : P.V_ext P.R_zero ∈ vr.carrier := by
  have hg : rBox.OnGrid := ⟨_, _, rBox_raw⟩
  have ht : T ≤ P.R_zero := by linarith only [M.hr0_bounds.2, P.hR_bounds.1]
  exact (mem_queryProfile P hs hq hg le_rfl (mem_rBox P) ht).1

end

end DelaunayDirect.SignChanges.ProfileGrid
