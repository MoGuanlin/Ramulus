import DelaunayDirect.SignChanges.ProfileQuery

namespace DelaunayDirect.SignChanges

open DirectModel Real Set Filter ExitInterval
open scoped Topology

noncomputable section

namespace ExitInterval

variable {I J : ExitInterval}

theorem OnGrid.hull (h : I.OnGrid) (k : J.OnGrid) : (I.hull J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  refine ⟨min l a, max u b, ?_⟩
  simp only [ExitInterval.hull, raw, ProfileSearch.grid_strictMono.monotone.map_min,
    ProfileSearch.grid_strictMono.monotone.map_max]

theorem OnGrid.inter (h : I.OnGrid) (k : J.OnGrid) : (I.inter J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  refine ⟨max l a, min u b, ?_⟩
  simp only [ExitInterval.inter, raw, ProfileSearch.grid_strictMono.monotone.map_min,
    ProfileSearch.grid_strictMono.monotone.map_max]

end ExitInterval

namespace ProfileGrid

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

local notation "T" => r0_of M.a0
local notation "R" => P.R_zero
local notation "F" => (π - T)
local notation "V" => P.V_ext

def profileB (x : ℝ) :=
  if x < T then M.C_circ * cos x - 1
  else if x ≤ R then V x
  else if x < F then V R * (1 - (x - R) ^ 2 / (F - R) ^ 2)
  else 0

def quadScale := V R / (F - R) ^ 2

def middleSlope (x : ℝ) :=
  if x ≤ R then deriv V x else -2 * quadScale P * (x - R)

theorem start_lt_root : T < R := by linarith only [M.hr0_bounds.2, P.hR_bounds.1]

theorem profileB_profile : EqOn (profileB P) V (Icc T R) := by
  intro x hx
  rw [profileB, ite_eq_right hx.1.not_gt, ite_eq_left hx.2]

theorem profileB_F : profileB P F = 0 := by
  have hf := (root_bounds P).1
  simp [profileB, ((start_lt_root P).trans hf).not_gt, hf.not_ge]

theorem profileB_quadratic :
    EqOn (profileB P) (fun y => V R - quadScale P * (y - R) ^ 2) (Icc R F) := by
  intro x hx
  change profileB P x = V R - quadScale P * (x - R) ^ 2
  rcases hx.1.eq_or_lt with he | hl
  · subst x
    rw [profileB_profile P (right_mem_Icc.mpr (start_lt_root P).le)]
    simp
  rcases hx.2.eq_or_lt with he | hu
  · subst x
    rw [profileB_F, quadScale, div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr hl).ne'), sub_self]
  rw [profileB, ite_eq_right ((start_lt_root P).trans hl).not_gt, ite_eq_right hl.not_ge,
    ite_eq_left hu, quadScale, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem middleSlope_quadratic :
    EqOn (middleSlope P) (fun y => -2 * quadScale P * (y - R)) (Icc R F) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hl
  · subst x
    simp [middleSlope, P.hR_deriv]
  · rw [middleSlope, ite_eq_right hl.not_ge]

private theorem profile_subset : Icc T R ⊆ domExt M.a0 :=
  Icc_subset_Icc le_rfl ((root_bounds P).2.trans (last_lt M.ha0_root)).le

theorem dProfileB_profile (hx : x ∈ Icc T R) :
    HasDerivWithinAt (profileB P) (middleSlope P x) (Icc T R) x := by
  have h := profile_subset P hx
  rw [middleSlope, ite_eq_left hx.2, ← ProfileRoot.slope_eq_deriv P h]
  exact ((diffValue P x h).hasDerivWithinAt.mono (profile_subset P)).congr_of_mem
    (profileB_profile P) hx

theorem dProfileB_quadratic (hx : x ∈ Icc R F) :
    HasDerivWithinAt (profileB P) (middleSlope P x) (Icc R F) x := by
  rw [middleSlope_quadratic P hx]
  have hd := ((((hasDerivAt_id' x).sub_const R).pow 2).const_mul (quadScale P)).const_sub (V R)
  exact (hd.hasDerivWithinAt.congr_of_mem (profileB_quadratic P) hx).congr_deriv (by norm_num; ring)

theorem dProfileB (hx : x ∈ Icc T F) :
    HasDerivWithinAt (profileB P) (middleSlope P x) (Icc T F) x := by
  rcases lt_trichotomy x R with hl | he | hu
  · apply (dProfileB_profile P ⟨hx.1, hl.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hl)]
      with y hy h using ⟨hy.1, h⟩
  · subst x
    rw [← Icc_union_Icc_eq_Icc hx.1 hx.2]
    exact (dProfileB_profile P ⟨hx.1, le_rfl⟩).union (dProfileB_quadratic P ⟨le_rfl, hx.2⟩)
  · apply (dProfileB_quadratic P ⟨hu.le, hx.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hu)]
      with y hy h using ⟨h, hy.2⟩

theorem dMiddleSlope_profile (hx : x ∈ Icc T R) :
    HasDerivWithinAt (middleSlope P) (deriv (deriv V) x) (Icc T R) x := by
  have hd := differentiableAt_of_deriv_ne_zero (P.hV_ext_convex x (profile_subset P hx)).ne'
  exact hd.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun _ hy => ite_eq_left hy.2) hx

theorem dMiddleSlope_quadratic (hx : x ∈ Icc R F) :
    HasDerivWithinAt (middleSlope P) (-2 * quadScale P) (Icc R F) x := by
  have hd := ((hasDerivAt_id' x).sub_const R).const_mul (-2 * quadScale P)
  exact (hd.hasDerivWithinAt.congr_of_mem (middleSlope_quadratic P) hx).congr_deriv (mul_one _)

theorem left_limits_F :
    Tendsto (profileB P) (𝓝[<] F) (𝓝 0) ∧
    Tendsto (deriv (profileB P)) (𝓝[<] F) (𝓝 (-2 * quadScale P * (F - R))) ∧
    Tendsto (deriv (deriv (profileB P))) (𝓝[<] F) (𝓝 (-2 * quadScale P)) := by
  have hf := (root_bounds P).1
  have he := right_mem_Icc.mpr hf.le
  have hp : EqOn (deriv (profileB P)) (middleSlope P) (Ioo R F) := fun y hy =>
    ((dProfileB_quadratic P (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
  have hq : EqOn (deriv (deriv (profileB P))) (fun _ => -2 * quadScale P) (Ioo R F) := by
    intro y hy
    have h := (dMiddleSlope_quadratic P (Ioo_subset_Icc_self hy)).mono Ioo_subset_Icc_self
    exact ((h.congr_of_mem hp hy).hasDerivAt (isOpen_Ioo.mem_nhds hy)).deriv
  have hn : Icc R F ∈ 𝓝[<] F := mem_of_superset (Ioo_mem_nhdsLT hf) Ioo_subset_Icc_self
  have hv := (dProfileB_quadratic P he).continuousWithinAt.mono_of_mem_nhdsWithin hn
  have hd := (dMiddleSlope_quadratic P he).continuousWithinAt.mono_of_mem_nhdsWithin hn
  unfold ContinuousWithinAt at hv hd
  rw [profileB_F] at hv
  rw [middleSlope_quadratic P he] at hd
  exact ⟨hv, hd.congr' (hp.symm.eventuallyEq_of_mem (Ioo_mem_nhdsLT hf)),
    tendsto_const_nhds.congr' (hq.symm.eventuallyEq_of_mem (Ioo_mem_nhdsLT hf))⟩

structure Jet where
  v : ExitInterval
  p : ExitInterval
  q : ExitInterval

def Jet.hull (a b : Jet) : Jet := ⟨a.v.hull b.v, a.p.hull b.p, a.q.hull b.q⟩

structure Jet.Contains (j : Jet) (v p q : ℝ) : Prop where
  value : v ∈ j.v.carrier
  slope : p ∈ j.p.carrier
  curvature : q ∈ j.q.carrier

variable {a b : Jet} {v p q : ℝ} {X : ExitInterval}

theorem Jet.Contains.hull_left (h : a.Contains v p q) (b : Jet) :
    (a.hull b).Contains v p q := by
  have left {I J : ExitInterval} {y : ℝ} (hy : y ∈ I.carrier) : y ∈ (I.hull J).carrier :=
    ⟨(min_le_left _ _).trans hy.1, hy.2.trans (le_max_left _ _)⟩
  exact ⟨left h.value, left h.slope, left h.curvature⟩

theorem Jet.Contains.hull_right (h : b.Contains v p q) (a : Jet) :
    (a.hull b).Contains v p q := by
  have he : a.hull b = b.hull a := by simp only [Jet.hull, ExitInterval.hull, min_comm, max_comm]
  rw [he]
  exact h.hull_left a

def queryJet (X : ExitInterval) : Jet :=
  let z := query X
  ⟨z.v, z.p, z.q⟩

def clipMiddle (X : ExitInterval) := X.inter (tBox.hull fBox)
def profileCut (Y : ExitInterval) := Y.inter (tBox.hull rBox)
def quadCut (Y : ExitInterval) := Y.inter (rBox.hull fBox)

def scaleBox := vr.roundedDivPos (fBox.sub rBox).square

def quadraticJet (Y : ExitInterval) : Jet :=
  let d := (quadCut Y).sub rBox
  let q := scaleBox.twice.neg
  ⟨vr.sub (scaleBox.roundedMul d.square), q.roundedMul d, q⟩

def Bmid (X : ExitInterval) : Jet :=
  let Y := clipMiddle X
  if Y.hi ≤ rBox.lo then queryJet Y
  else
    let m := quadraticJet Y
    if rBox.hi < Y.lo then m else m.hull (queryJet (profileCut Y))

theorem clipMiddle_onGrid (hg : X.OnGrid) : (clipMiddle X).OnGrid :=
  hg.inter ((show tBox.OnGrid from ⟨_, _, tBox_raw⟩).hull ⟨_, _, fBox_raw⟩)

theorem profileCut_onGrid (hg : X.OnGrid) : (profileCut X).OnGrid :=
  hg.inter ((show tBox.OnGrid from ⟨_, _, tBox_raw⟩).hull ⟨_, _, rBox_raw⟩)

theorem profileCut_hi (X : ExitInterval) : (profileCut X).hi ≤ rBox.hi := by
  have ht : tBox.hi ≤ rBox.hi := by rw [tBox_raw, rBox_raw]; norm_num [raw, grid]
  exact (min_le_right _ _).trans (max_le ht le_rfl)

theorem mem_clipMiddle (hx : x ∈ X.carrier) (hd : x ∈ Icc T F) :
    x ∈ (clipMiddle X).carrier :=
  mem_inter hx (hull_covers (mem_tBox M.ha0_root) (mem_fBox M.ha0_root) (Icc_subset_uIcc hd))

theorem middle_cuts (ho : (clipMiddle X).lo ≤ (clipMiddle X).hi) :
    let Y := clipMiddle X
    (rBox.lo < Y.hi → Y.hi ∈ (quadCut Y).carrier) ∧
    (Y.lo ≤ rBox.hi → Y.lo ∈ (profileCut Y).carrier) := by
  have ht : tBox.lo ≤ fBox.lo ∧ tBox.hi ≤ fBox.hi := by
    rw [tBox_raw, fBox_raw]
    norm_num [raw, grid]
  have hl : tBox.lo ≤ (clipMiddle X).lo :=
    (min_eq_left ht.1).ge.trans (le_max_right _ _)
  have hu : (clipMiddle X).hi ≤ fBox.hi :=
    (min_le_right _ _).trans (max_eq_right ht.2).le
  exact ⟨fun h => mem_inter (right_mem_Icc.mpr ho)
      ⟨(min_le_left _ _).trans h.le, hu.trans (le_max_right _ _)⟩,
    fun h => mem_inter (left_mem_Icc.mpr ho)
      ⟨(min_le_left _ _).trans hl, h.trans (le_max_right _ _)⟩⟩

theorem Bmid_guards (ho : (clipMiddle X).lo ≤ (clipMiddle X).hi) :
    let Y := clipMiddle X
    (Y.hi ≤ rBox.lo → firstIndex Y ≤ lastIndex Y ∧ lastIndex Y < cells) ∧
    (rBox.lo < Y.hi → (quadCut Y).lo ≤ (quadCut Y).hi ∧
      (Y.lo ≤ rBox.hi → firstIndex (profileCut Y) ≤ lastIndex (profileCut Y) ∧
        lastIndex (profileCut Y) < cells)) := by
  have hr : rBox.lo ≤ rBox.hi := by rw [rBox_raw]; norm_num [raw, grid]
  obtain ⟨hu, hl⟩ := middle_cuts ho
  refine ⟨fun h => query_indices ho (h.trans hr), fun h => ⟨(hu h).1.trans (hu h).2, ?_⟩⟩
  intro h'
  exact query_indices ((hl h').1.trans (hl h').2) (profileCut_hi _)

theorem scale_denominator_raw :
    (fBox.sub rBox).square = raw 3342197210122 3342197363486 := by
  rw [fBox_raw, rBox_raw, sub_raw]
  norm_num [square, absI, mag, outward, down, raw, grid]

theorem scale_denominator_pos : 0 < (fBox.sub rBox).square.lo := by
  rw [scale_denominator_raw]
  norm_num [raw, grid]

theorem mem_scaleBox (hs : Steps) (hq : CurvatureChecks) : quadScale P ∈ scaleBox.carrier :=
  mem_roundedDivPos (mem_vr P hs hq) (mem_square (mem_sub (mem_fBox M.ha0_root) (mem_rBox P)))
    scale_denominator_pos

theorem mem_quadraticJet (hs : Steps) (hq : CurvatureChecks) (hx : x ∈ X.carrier)
    (hd : x ∈ Icc R F) :
    (quadraticJet X).Contains (V R - quadScale P * (x - R) ^ 2)
      (-2 * quadScale P * (x - R)) (-2 * quadScale P) := by
  have hc : x ∈ (quadCut X).carrier :=
    mem_inter hx (hull_covers (mem_rBox P) (mem_fBox M.ha0_root) (Icc_subset_uIcc hd))
  have hd' := mem_sub hc (mem_rBox P)
  have hs' := mem_scaleBox P hs hq
  have hq' := mem_neg (mem_twice hs')
  rw [← neg_mul] at hq'
  exact ⟨mem_sub (mem_vr P hs hq) (mem_roundedMul hs' (mem_square hd')),
    mem_roundedMul hq' hd', hq'⟩

theorem mem_queryJet (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hr : X.hi ≤ rBox.hi) (hx : x ∈ X.carrier) (ht : T ≤ x) :
    (queryJet X).Contains (V x) (deriv V x) (deriv (deriv V) x) := by
  obtain ⟨hv, hp, hc⟩ := mem_queryProfile P hs hq hg hr hx ht
  exact ⟨hv, hp, hc⟩

theorem rBox_strict : R ∈ Ioo rBox.lo rBox.hi := by
  rw [rBox_raw]
  exact ⟨lt_trans (by norm_num [raw, grid]) P.hR_bounds.1,
    P.hR_bounds.2.trans (by norm_num [raw, grid])⟩

theorem mem_Bmid_profile (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hx : x ∈ X.carrier) (hd : x ∈ Icc T R) :
    (Bmid X).Contains (V x) (deriv V x) (deriv (deriv V) x) := by
  have hy := mem_clipMiddle hx ⟨hd.1, hd.2.trans (root_bounds P).1.le⟩
  have hyG := clipMiddle_onGrid hg
  have hr := rBox_strict P
  unfold Bmid
  dsimp only
  split
  next h => exact mem_queryJet P hs hq hyG (h.trans (hr.1.trans hr.2).le) hy hd.1
  next =>
    rw [ite_eq_right ((hy.1.trans hd.2).trans_lt hr.2).not_gt]
    have hc : x ∈ (profileCut (clipMiddle X)).carrier :=
      mem_inter hy (hull_covers (mem_tBox M.ha0_root) (mem_rBox P) (Icc_subset_uIcc hd))
    exact (mem_queryJet P hs hq (profileCut_onGrid hyG) (profileCut_hi _) hc hd.1).hull_right _

theorem mem_Bmid_quadratic (hs : Steps) (hq : CurvatureChecks) (hx : x ∈ X.carrier)
    (hd : x ∈ Icc R F) :
    (Bmid X).Contains (V R - quadScale P * (x - R) ^ 2)
      (-2 * quadScale P * (x - R)) (-2 * quadScale P) := by
  have hy := mem_clipMiddle hx ⟨(start_lt_root P).le.trans hd.1, hd.2⟩
  have hm := mem_quadraticJet P hs hq hy hd
  have h := (rBox_strict P).1.trans_le (hd.1.trans hy.2)
  rw [Bmid, ite_eq_right h.not_ge]
  split
  · exact hm
  · exact hm.hull_left _

theorem mem_Bmid (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hx : x ∈ X.carrier) (hd : x ∈ Icc T F) :
    let d := derivWithin (profileB P) (Icc T F)
    profileB P x ∈ (Bmid X).v.carrier ∧ d x ∈ (Bmid X).p.carrier ∧
    (x ≤ R → derivWithin d (Icc T R) x ∈ (Bmid X).q.carrier) ∧
    (R ≤ x → derivWithin d (Icc R F) x ∈ (Bmid X).q.carrier) := by
  have ht := start_lt_root P
  have hf := (root_bounds P).1
  have he : EqOn (derivWithin (profileB P) (Icc T F)) (middleSlope P) (Icc T F) :=
    fun y hy => (dProfileB P hy).derivWithin (uniqueDiffOn_Icc (ht.trans hf) y hy)
  have hv : profileB P x ∈ (Bmid X).v.carrier ∧ middleSlope P x ∈ (Bmid X).p.carrier := by
    rcases le_total x R with hl | hu
    · have h := mem_Bmid_profile P hs hq hg hx ⟨hd.1, hl⟩
      rw [profileB_profile P ⟨hd.1, hl⟩, middleSlope, ite_eq_left hl]
      exact ⟨h.value, h.slope⟩
    · have h := mem_Bmid_quadratic P hs hq hx ⟨hu, hd.2⟩
      rw [profileB_quadratic P ⟨hu, hd.2⟩, middleSlope_quadratic P ⟨hu, hd.2⟩]
      exact ⟨h.value, h.slope⟩
  dsimp only
  rw [he hd]
  refine ⟨hv.1, hv.2, fun hl => ?_, fun hu => ?_⟩
  · have h : x ∈ Icc T R := ⟨hd.1, hl⟩
    rw [derivWithin_congr (he.mono (Icc_subset_Icc le_rfl hf.le)) (he hd),
      (dMiddleSlope_profile P h).derivWithin (uniqueDiffOn_Icc ht x h)]
    exact (mem_Bmid_profile P hs hq hg hx h).curvature
  · have h : x ∈ Icc R F := ⟨hu, hd.2⟩
    rw [derivWithin_congr (he.mono (Icc_subset_Icc ht.le le_rfl)) (he hd),
      (dMiddleSlope_quadratic P h).derivWithin (uniqueDiffOn_Icc hf x h)]
    exact (mem_Bmid_quadratic P hs hq hx h).curvature

theorem mem_Bmid_R (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid) (hx : R ∈ X.carrier) :
    (Bmid X).Contains (V R) 0 (deriv (deriv V) R) ∧
    (Bmid X).Contains (V R) 0 (-2 * quadScale P) := by
  have hl := mem_Bmid_profile P hs hq hg hx (right_mem_Icc.mpr (start_lt_root P).le)
  have hu := mem_Bmid_quadratic P hs hq hx (left_mem_Icc.mpr (root_bounds P).1.le)
  rw [P.hR_deriv] at hl
  exact ⟨hl, hl.value, hl.slope, hu.curvature⟩

theorem mem_Bmid_F (hs : Steps) (hq : CurvatureChecks) (hx : F ∈ X.carrier) :
    (Bmid X).Contains 0 (-2 * quadScale P * (F - R)) (-2 * quadScale P) := by
  have hf := right_mem_Icc.mpr (root_bounds P).1.le
  rw [← profileB_F P, profileB_quadratic P hf]
  exact mem_Bmid_quadratic P hs hq hx hf

end ProfileGrid

end

end DelaunayDirect.SignChanges
