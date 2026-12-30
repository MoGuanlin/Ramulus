import DelaunayDirect.SignChanges.ProfileCrossing
import DelaunayDirect.SignChanges.ProfileModes

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

local notation "C" => M.C_circ
local notation "T" => r0_of M.a0
local notation "R" => P.R_zero
local notation "F" => (π - T)
local notation "V" => P.V_ext

theorem profileG_zero (hx : x ≤ T) : profileG P x = 0 := by
  rcases hx.eq_or_lt with rfl | h
  · exact profileG_T P
  rw [profileG, G_of, profileB, ite_eq_left h]
  ring

theorem quadratic_slope_bounds (hx : x ∈ Icc R F) :
    -(13 / 1000) < middleSlope P x ∧ middleSlope P x ≤ 0 := by
  have hd : 41 / 100 < F - R := by
    linarith only [pi_gt_d2, M.hr0_bounds.2, P.hR_bounds.2]
  have hd₀ := sub_pos.mpr (root_bounds P).1
  have hv : 0 < V R := lt_trans (by norm_num) P.hVR_bounds.1
  have hk : 0 < 2 * quadScale P := mul_pos (by norm_num) (div_pos hv (pow_pos hd₀ 2))
  have hu : 2 * quadScale P * (F - R) < 13 / 1000 := by
    calc
      _ = 2 * V R / (F - R) := by unfold quadScale; field_simp
      _ < _ := (div_lt_iff₀ hd₀).mpr (by linarith only [hd, P.hVR_bounds.2])
  simp only [middleSlope_quadratic P hx, neg_mul]
  exact ⟨neg_lt_neg ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 R) hk.le).trans_lt hu),
    neg_nonpos.mpr (mul_nonneg hk.le (sub_nonneg.mpr hx.1))⟩

theorem middleGSlope_bounds (hx : x ∈ Icc T F) :
    95 / 100 < middleGSlope P x ∧ middleGSlope P x < 16 / 10 := by
  unfold middleGSlope
  rcases le_total x R with h | h
  · rw [middleSlope, ite_eq_left h]
    exact P.hG_deriv_bounds x ⟨hx.1, h.trans ((root_bounds P).2.trans (last_lt M.ha0_root)).le⟩
  obtain ⟨hl, hu⟩ := quadratic_slope_bounds P ⟨h, hx.2⟩
  have hc : 3 / 2 < C := lt_trans (by norm_num [C_lo15]) M.hC_lo
  have hc₀ : 0 ≤ C := le_trans (by norm_num) hc.le
  have hs := physical_sine hx
  have hlo := mul_le_mul hc.le (M.ha0_root.1.le.trans hs.1) (by norm_num) hc₀
  have hhi := (mul_le_of_le_one_right hc₀ hs.2).trans_lt M.hC_hi
  exact ⟨by linarith only [hlo, hl], (add_le_of_nonpos_right hu).trans_lt
    (hhi.trans (by norm_num [C_hi15]))⟩

theorem profileG_strictMono_middle : StrictMonoOn (profileG P) (Icc T F) := by
  intro a ha b hb hab
  have sub := uIcc_subset_Icc ha hb
  obtain ⟨z, hz, he⟩ := interval_increment (d := middleGSlope P) (fun _ => dProfileG P) sub
  have hp : 0 < middleGSlope P z := lt_trans (by norm_num) (middleGSlope_bounds P (sub hz)).1
  exact sub_pos.mp (he.symm ▸ mul_pos hp (sub_pos.mpr hab))

theorem profileG_monotone_upper : MonotoneOn (profileG P) (Icc F π) := by
  intro a ha b hb hab
  have sub := uIcc_subset_Icc ha hb
  obtain ⟨z, hz, he⟩ := interval_increment (d := fun t => C * sin t)
    (fun _ => dProfileG_upper P) sub
  have hc : 0 ≤ C := le_trans (by norm_num [C_lo15]) M.hC_lo.le
  have hF : 0 ≤ F := by linarith only [M.hr0_bounds.2, pi_gt_three]
  have hs := sin_nonneg_of_nonneg_of_le_pi (hF.trans (sub hz).1) (sub hz).2
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hab))

theorem profileG_pos (hx : x ∈ Ioc T π) : 0 < profileG P x := by
  have ht := (start_lt_root P).trans (root_bounds P).1
  have pos {y : ℝ} (hy : T < y) (hf : y ≤ F) : 0 < profileG P y := by
    rw [← profileG_T P]
    exact profileG_strictMono_middle P (left_mem_Icc.mpr ht.le) ⟨hy.le, hf⟩ hy
  rcases le_total x F with h | h
  · exact pos hx.1 h
  exact (pos ht le_rfl).trans_le (profileG_monotone_upper P
    (left_mem_Icc.mpr (F_lt_pi M).le) ⟨h, hx.2⟩ h)

theorem profileG_nonneg (hx : x ≤ π) : 0 ≤ profileG P x := by
  rcases le_or_gt x T with h | h
  · exact (profileG_zero P h).ge
  · exact (profileG_pos P ⟨h, hx⟩).le

def clipUpper (X : ExitInterval) := X.inter (fBox.hull piBox)

def Gpieces (X V₀ U : ExitInterval) :=
  let v := if tBox.hi < X.lo then V₀ else (point 0).hull V₀
  if X.hi < fBox.lo then v else v.hull U

def Gvalue (X : ExitInterval) :=
  if X.hi ≤ tBox.lo then point 0
  else
    let v := if fBox.hi ≤ X.lo then (upperJet X).v
      else Gpieces X (Gmid (clipMiddle X)).v (upperJet (clipUpper X)).v
    (point 0).maxI v

variable {X : ExitInterval}

theorem clipUpper_onGrid (hg : X.OnGrid) : (clipUpper X).OnGrid :=
  hg.inter (modeBox_onGrid .upper)

theorem mem_clipUpper (hx : x ∈ X.carrier) (hd : x ∈ Icc F π) :
    x ∈ (clipUpper X).carrier :=
  mem_inter hx (modeBox_covers M .upper hd)

theorem clipMiddle_covered (X : ExitInterval) : (tBox.hull fBox).Covers (clipMiddle X) :=
  ⟨le_max_right _ _, min_le_right _ _⟩

theorem clipUpper_covered (X : ExitInterval) : (fBox.hull piBox).Covers (clipUpper X) :=
  ⟨le_max_right _ _, min_le_right _ _⟩

theorem Gvalue_upper_mid (ho : X.lo ≤ X.hi) (hf : fBox.hi ≤ X.lo) (hu : X.hi ≤ 8) :
    |X.mid| ≤ 8 := by
  have hm := (mid_spec ho).1
  have hl : -8 ≤ fBox.hi := by rw [fBox_raw]; norm_num [raw, grid]
  exact abs_le.mpr ⟨hl.trans (hf.trans hm.1), hm.2.trans hu⟩

theorem Gvalue_overlap (ho : X.lo ≤ X.hi) (ht : tBox.lo < X.hi) (hf : X.lo < fBox.hi) :
    let Y := clipMiddle X
    let U := clipUpper X
    (Y.lo ≤ Y.hi ∧ |(gInput Y).mid| ≤ 8) ∧
      (fBox.lo ≤ X.hi → U.lo ≤ U.hi ∧ |U.mid| ≤ 8) := by
  have htf : tBox.lo ≤ fBox.hi ∧ fBox.lo ≤ fBox.hi := by
    rw [tBox_raw, fBox_raw]
    norm_num [raw, grid]
  let y := min X.hi fBox.hi
  have hy : y ∈ X.carrier := ⟨le_min ho hf.le, min_le_left _ _⟩
  have hm : y ∈ (clipMiddle X).carrier := mem_inter hy
    ⟨(min_le_left _ _).trans (le_min ht.le htf.1), (min_le_right _ _).trans (le_max_right _ _)⟩
  have hmo := hm.1.trans hm.2
  refine ⟨⟨hmo, gInput_mid_bound (clipMiddle_covered X) hmo⟩, fun h => ?_⟩
  have hu : y ∈ (clipUpper X).carrier := mem_inter hy
    ⟨(min_le_left _ _).trans (le_min h htf.2), (min_le_right _ _).trans (le_max_left _ _)⟩
  exact ⟨hu.1.trans hu.2, upper_mid_bound (clipUpper_covered X) (hu.1.trans hu.2)⟩

include P in
theorem Gmid_zero_of_overlap (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (ho : X.lo ≤ X.hi) (ht : tBox.lo < X.hi) (hf : X.lo < fBox.hi)
    (hn : ¬tBox.hi < (gInput (clipMiddle X)).lo) :
    0 ∈ (Gmid (clipMiddle X)).v.carrier := by
  have hy := gInput_start (M := M) hn
  have hgrid := gInput_onGrid (clipMiddle_onGrid hg)
  have hm := (Gvalue_overlap ho ht hf).1.2
  have hd := left_mem_Icc.mpr ((start_lt_root P).trans (root_bounds P).1).le
  obtain ⟨q, hq'⟩ := exists_middle_curvature P hd
  have hv := (mem_gJet P hs hq hgrid hm hy hq').value
  have hi := mem_gIncrement P hs hq hgrid hm hy hy hd
  rw [profileG_T] at hv hi
  simpa only [Gmid, ite_eq_right hn] using ExitInterval.mem_inter hv hi

theorem mem_Gpieces {V₀ U : ExitInterval} {v : ℝ}
    (h : (X.lo ≤ tBox.hi ∧ v = 0) ∨ v ∈ V₀.carrier ∨ (fBox.lo ≤ X.hi ∧ v ∈ U.carrier)) :
    v ∈ (Gpieces X V₀ U).carrier := by
  let W := if tBox.hi < X.lo then V₀ else (point 0).hull V₀
  have hw : W.carrier ⊆ (Gpieces X V₀ U).carrier := by
    change W.carrier ⊆ (if X.hi < fBox.lo then W else W.hull U).carrier
    split
    · exact Subset.rfl
    · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  rcases h with ⟨hl, rfl⟩ | hm | ⟨hu, hv⟩
  · apply hw
    rw [show W = (point 0).hull V₀ from ite_eq_right hl.not_gt]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · apply hw
    unfold W
    split
    · exact hm
    · exact ⟨(min_le_right _ _).trans hm.1, hm.2.trans (le_max_right _ _)⟩
  · rw [Gpieces, ite_eq_right hu.not_gt]
    exact ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩

theorem mem_Gvalue_overlap (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (ht : tBox.lo < X.hi) (hf : X.lo < fBox.hi) (hx : x ∈ X.carrier) (hπ : x ≤ π) :
    profileG P x ∈ (Gpieces X (Gmid (clipMiddle X)).v (upperJet (clipUpper X)).v).carrier := by
  apply mem_Gpieces
  rcases le_or_gt x T with hl | hl
  · exact Or.inl ⟨hx.1.trans (hl.trans (mem_tBox M.ha0_root).2), profileG_zero P hl⟩
  right
  rcases le_or_gt x F with hu | hu
  · have hd : x ∈ Icc T F := ⟨hl.le, hu⟩
    exact Or.inl (mem_Gmid P hs hq (clipMiddle_onGrid hg) (clipMiddle_covered X)
      (mem_clipMiddle hx hd) hd).1
  · have hd : x ∈ Icc F π := ⟨hu.le, hπ⟩
    have he := (mem_fBox M.ha0_root).1.trans (hu.le.trans hx.2)
    have hm := ((Gvalue_overlap (hx.1.trans hx.2) ht hf).2 he).2
    rw [profileG_upper P hd]
    exact Or.inr ⟨he, (mem_upperJet M (clipUpper_onGrid hg) hm (mem_clipUpper hx hd)).value⟩

theorem mem_Gvalue (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid) (hu : X.hi ≤ 8)
    (hx : x ∈ X.carrier) (hπ : x ≤ π) : profileG P x ∈ (Gvalue X).carrier := by
  unfold Gvalue
  split
  next ht =>
    rw [profileG_zero P (hx.2.trans (ht.trans (mem_tBox M.ha0_root).1))]
    exact mem_point 0
  next ht =>
    rw [← max_eq_right (profileG_nonneg P hπ)]
    apply mem_maxI (mem_point 0)
    split
    next hf =>
      have hd : x ∈ Icc F π := ⟨(mem_fBox M.ha0_root).2.trans (hf.trans hx.1), hπ⟩
      rw [profileG_upper P hd]
      exact (mem_upperJet M hg (Gvalue_upper_mid (hx.1.trans hx.2) hf hu) hx).value
    next hf => exact mem_Gvalue_overlap P hs hq hg (not_le.mp ht) (not_le.mp hf) hx hπ

variable {U J J₀ Q : ExitInterval} {A r : ℝ} {f : ℝ → ℝ}

def offsetBox (U J J₀ : ExitInterval) :=
  (U.sub J).inter ((tBox.sub J₀).hull aBox.twice)

theorem offsetBox_onGrid (hu : U.OnGrid) (hj : J.OnGrid) (h₀ : J₀.OnGrid) :
    (offsetBox U J J₀).OnGrid := by
  have ha : aBox.OnGrid := ⟨_, _, aBox_raw⟩
  have ht : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  exact (hu.sub hj).inter ((ht.sub h₀).hull (ha.add ha))

theorem mem_offsetBox (hf : IsExitInverse T f) (ha : A ∈ Icc T F) (hu : A ∈ U.carrier)
    (run : FFor tBox fBox U J) (atCut : FFor tBox fBox tBox J₀) :
    A - f A ∈ (offsetBox U J J₀).carrier := by
  have ht := mem_tBox M.ha0_root
  have hF := mem_fBox M.ha0_root
  have h₀ := atCut.mem hf ht hF (left_mem_Icc.mpr (ha.1.trans ha.2)) ht
  exact mem_inter (mem_sub hu (run.mem hf ht hF ha hu))
    (hull_covers (mem_sub ht h₀) (mem_twice (mem_aBox M.ha0_root))
      (Icc_subset_uIcc (hf.offset_mem ha)))

theorem offsetBox_lo (U J : ExitInterval) (atCut : FFor tBox fBox tBox J₀) :
    tBox.lo - tBox.hi ≤ (offsetBox U J J₀).lo := by
  have h₀ : J₀.hi ≤ tBox.hi := atCut.clipped.2.trans
    (max_le (by rw [tBox_raw]; norm_num [point, raw, grid]) le_rfl)
  have ha : tBox.lo - tBox.hi ≤ aBox.twice.lo := by
    rw [tBox_raw, aBox_raw]
    norm_num [twice, ExitInterval.add, raw, grid]
  exact (le_min (sub_le_sub_left h₀ _) ha).trans (le_max_right _ _)

theorem Gvalue_exit_hi (U J : ExitInterval) (atCut : FFor tBox fBox tBox J₀) (hl : 0 ≤ Q.lo) :
    ((piBox.sub Q).sub (offsetBox U J J₀)).hi ≤ 8 := by
  have h : piBox.hi - (tBox.lo - tBox.hi) ≤ 8 := by
    rw [piBox_raw, tBox_raw]
    norm_num [raw, grid]
  exact (sub_le_sub (sub_le_self _ hl) (offsetBox_lo U J atCut)).trans h

theorem mem_Gvalue_exit (hs : Steps) (hq : CurvatureChecks) (hf : IsExitInverse T f)
    (ha : A ∈ Icc T F) (hu : A ∈ U.carrier) (hr : r ∈ Q.carrier) (hl : 0 ≤ Q.lo)
    (run : FFor tBox fBox U J) (atCut : FFor tBox fBox tBox J₀)
    (hg : Q.OnGrid) (hd : (offsetBox U J J₀).OnGrid) :
    let D := offsetBox U J J₀
    let v := profileG P (exitR A (f A) r)
    v ∈ (Gvalue ((piBox.sub Q).sub D)).carrier ∧
      v ∈ (Gvalue ((piBox.sub D).sub Q)).carrier := by
  have hp : piBox.OnGrid := ⟨_, _, piBox_raw⟩
  have hπ := (sub_le_self (π - r) (sub_nonneg.mpr ((hf.value A ha).2.trans ha.1))).trans
    (sub_le_self _ (hl.trans hr.1))
  have hv := mem_Gvalue P hs hq ((hp.sub hg).sub hd) (Gvalue_exit_hi U J atCut hl)
    (mem_sub (mem_sub mem_piBox hr) (mem_offsetBox hf ha hu run atCut)) hπ
  refine ⟨hv, ?_⟩
  have he (D : ExitInterval) : (piBox.sub D).sub Q = (piBox.sub Q).sub D := by
    simp only [ExitInterval.sub, sub_right_comm]
  rwa [he]

end

end DelaunayDirect.SignChanges.ProfileGrid
