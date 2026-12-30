import DelaunayDirect.SignChanges.CandidateRange
import DelaunayDirect.SignChanges.ProfilePropagation

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval ProfileRanges ProfileRoot

noncomputable section

def rawKBox (D S : ExitInterval) (sc : SinCos) (W : ExitInterval) :=
  (((pBox.sub D).add S).sub (cBox.roundedMul sc.s)).add (S.twice.roundedMul W)

def rawPartialBox (S : ExitInterval) (sc : SinCos) (L : ExitInterval) :=
  (cBox.neg.roundedMul sc.c).add (S.twice.roundedMul L)

variable {M : MatchingRootBounds} {D S W L : ExitInterval} {sc : SinCos} {r d p : ℝ}

theorem mem_rawKBox (M : MatchingRootBounds) {B : ℝ → ℝ} (hd : d ∈ D.carrier)
    (hs : sin d ∈ S.carrier) (ht : sc.Contains (r + d)) (hw : B r ∈ W.carrier) :
    rawK M.C_circ B d r ∈ (rawKBox D S sc W).carrier :=
  mem_add (mem_sub (mem_add (mem_sub mem_pBox hd) hs) (mem_roundedMul (mem_cBox M) ht.1))
    (mem_roundedMul (mem_twice hs) hw)

theorem mem_rawPartialBox (M : MatchingRootBounds) (hs : sin d ∈ S.carrier)
    (ht : sc.Contains (r + d)) (hp : p ∈ L.carrier) :
    -M.C_circ * cos (r + d) + 2 * sin d * p ∈ (rawPartialBox S sc L).carrier :=
  mem_add (mem_roundedMul (mem_neg (mem_cBox M)) ht.2) (mem_roundedMul (mem_twice hs) hp)

def bBox := (anchorAt 0).b
def x0Box := tBox.add bBox.sn
def xUBox := fBox.add aBox
def k0Box := rawKBox bBox bBox.sn (tBox.add bBox).trig (anchorAt 0).v
def k0pBox := rawPartialBox bBox.sn (tBox.add bBox).trig (anchorAt 0).p

def StartAngleChecks : Prop := StartAngleTest bBox.lo bBox.hi
def StartChecks : Prop := StartAngleChecks ∧ StartSignTest k0Box.hi k0pBox.lo

theorem startAngleTest_iff (l u : ℝ) :
    StartAngleTest l u ↔ (rat 10692 10000).hi < l ∧ u < (rat 10693 10000).lo := by
  rw [StartAngleTest, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [raw, grid]

theorem StartAngleChecks.subset (h : StartAngleChecks) :
    bBox.carrier ⊆ Ioo (10692 / 10000) (10693 / 10000) := by
  intro b hb
  obtain ⟨hl, hu⟩ := (startAngleTest_iff _ _).mp h
  simpa only [mem_Ioo, Int.cast_ofNat, Nat.cast_ofNat] using And.intro
    ((mem_rat 10692 10000).2.trans_lt (hl.trans_le hb.1))
    (hb.2.trans_lt (hu.trans_le (mem_rat 10693 10000).1))

theorem bBox_onGrid : bBox.OnGrid := by
  have hon := (angleOn_coord_iff 0).mpr (by decide)
  simp only [bBox, anchorAt, anchor, profile, hon, ↓reduceIte]
  exact OnGrid.angle _

theorem StartAngleChecks.mid_bounds (h : StartAngleChecks) (ho : bBox.lo ≤ bBox.hi) :
    |bBox.mid| ≤ 8 ∧ |(tBox.add bBox).mid| ≤ 8 := by
  have hb : 1 ≤ bBox.lo ∧ bBox.hi ≤ 2 :=
    ⟨le_trans (by norm_num) (h.subset (left_mem_Icc.mpr ho)).1.le,
      (h.subset (right_mem_Icc.mpr ho)).2.le.trans (by norm_num)⟩
  have ht : 0 ≤ tBox.lo ∧ tBox.lo ≤ tBox.hi ∧ tBox.hi ≤ 1 := by
    rw [tBox_raw]
    norm_num [raw, grid]
  have hm := (mid_spec ho).1
  have hn := (mid_spec (I := tBox.add bBox) (add_le_add ht.2.1 ho)).1
  exact ⟨abs_le.mpr ⟨le_trans (by norm_num) (hb.1.trans hm.1),
      hm.2.trans (hb.2.trans (by norm_num))⟩,
    abs_le.mpr ⟨le_trans (by norm_num) ((add_le_add ht.1 hb.1).trans hn.1),
      hn.2.trans ((add_le_add ht.2.2 hb.2).trans (by norm_num))⟩⟩

variable (P : ProfileBounds M)

local notation "T" => r0_of M.a0
local notation "b" => P.beta_ext T

theorem startAnchor (hs : Steps) : (anchorAt 0).Contains P T (AngleOn (coord 0)) := by
  simpa only [knot_zero] using mem_anchorAt P hs (by decide : 0 < cells)

theorem mem_bBox (hs : Steps) : b ∈ bBox.carrier :=
  (startAnchor P hs).beta ((angleOn_coord_iff 0).mpr (by decide))

theorem mem_startSlope (hs : Steps) :
    derivWithin P.V_ext (Ici T) T ∈ (anchorAt 0).p.carrier := by
  have ht : T ∈ domExt M.a0 := ⟨le_rfl, (start_lt_end M).le⟩
  rw [derivWithin_of_mem_nhdsWithin (Icc_mem_nhdsGE (start_lt_end M))
    (uniqueDiffWithinAt_Ici T) (diffValue P T ht)]
  exact (startAnchor P hs).slope

theorem start_trig (hs : Steps) (h : StartAngleChecks) :
    sin b ∈ bBox.sn.carrier ∧ (tBox.add bBox).trig.Contains (T + b) := by
  have hb := mem_bBox P hs
  obtain ⟨hm, hn⟩ := h.mid_bounds (hb.1.trans hb.2)
  have hg : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  exact ⟨bBox_onGrid.mem_sn hm hb,
    (hg.add bBox_onGrid).trig_contains hn (mem_add (mem_tBox M.ha0_root) hb)⟩

theorem mem_x0Box (hs : Steps) (h : StartAngleChecks) : T + sin b ∈ x0Box.carrier :=
  mem_add (mem_tBox M.ha0_root) (start_trig P hs h).1

theorem mem_xUBox (M : MatchingRootBounds) :
    π - r0_of M.a0 + sin (r0_of M.a0) ∈ xUBox.carrier := by
  rw [sin_cut M]
  exact mem_add (mem_fBox M.ha0_root) (mem_aBox M.ha0_root)

theorem mem_k0Box (hs : Steps) (h : StartAngleChecks) :
    rawK M.C_circ P.V_ext b T ∈ k0Box.carrier := by
  obtain ⟨hsin, ht⟩ := start_trig P hs h
  exact mem_rawKBox M (mem_bBox P hs) hsin ht (startAnchor P hs).value

theorem start_partial :
    derivWithin (rawK M.C_circ P.V_ext b) (Ici T) T =
      -M.C_circ * cos (T + b) + 2 * sin b * derivWithin P.V_ext (Ici T) T := by
  have ht : T ∈ domExt M.a0 := ⟨le_rfl, (start_lt_end M).le⟩
  have hv := (diffValue P T ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (start_lt_end M))
  exact (rawK_partial _ _ hv.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici T)

theorem mem_k0pBox (hs : Steps) (h : StartAngleChecks) :
    derivWithin (rawK M.C_circ P.V_ext b) (Ici T) T ∈ k0pBox.carrier := by
  obtain ⟨hsin, ht⟩ := start_trig P hs h
  rw [start_partial]
  exact mem_rawPartialBox M hsin ht (mem_startSlope P hs)

theorem start_signs (hs : Steps) (h : StartChecks) :
    b ∈ Ioo (10692 / 10000) (10693 / 10000) ∧ rawK M.C_circ P.V_ext b T < 0 ∧
      0 < derivWithin (rawK M.C_circ P.V_ext b) (Ici T) T :=
  ⟨h.1.subset (mem_bBox P hs), (mem_k0Box P hs h.1).2.trans_lt h.2.1,
    h.2.2.trans_le (mem_k0pBox P hs h.1).1⟩

open Filter
open scoped Topology

local notation "J₀" => domExt M.a0

theorem right_deriv_of_param {x k : ℝ → ℝ} {a u v p : ℝ} (hu : a < u)
    (hc : ContinuousOn x (Icc a u)) (hm : StrictMonoOn x (Icc a u))
    (hx : HasDerivWithinAt x v (Ici a) a) (hv : 0 < v)
    (hk : HasDerivWithinAt (fun r => k (x r)) (p * v) (Ici a) a) :
    HasDerivWithinAt k p (Ici (x a)) (x a) := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hx hk ⊢
  have ht := hk.div hx hv.ne'
  rw [mul_div_cancel_right₀ _ hv.ne'] at ht
  intro U hU
  obtain ⟨z, hz, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hu).mp
    (mem_map.mp (ht hU))
  refine mem_map.mpr ((nhdsGT_basis _).mem_iff.mpr
    ⟨x z, hm (left_mem_Icc.mpr hu.le) (Ioc_subset_Icc_self hz) hz.1, ?_⟩)
  intro y hy
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo hz.1.le
    (hc.mono (Icc_subset_Icc le_rfl hz.2)) hy
  simpa only [mem_preimage, Pi.div_apply, slope_def_field,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hr.1.ne')] using hsub hr

theorem rawK_along {C r p q : ℝ} {B d : ℝ → ℝ} {J : Set ℝ}
    (hp : HasDerivWithinAt B p J r) (hq : HasDerivWithinAt d q J r)
    (hz : rawDerivative C r (d r) (B r) p = 0) :
    HasDerivWithinAt (fun t => rawK C B (d t) t)
      ((-C * cos (r + d r) + 2 * sin (d r) * p) * (1 + cos (d r) * q)) J r := by
  have h₁ := (hq.const_sub P_pi2).add hq.sin
  have h₂ := ((hasDerivAt_id' r).hasDerivWithinAt.add hq).sin.const_mul C
  refine ((h₁.sub h₂).add ((hq.sin.const_mul 2).mul hp)).congr_deriv ?_
  rw [← sub_eq_zero, ← mul_zero q, ← hz]
  simp only [Pi.add_apply, rawDerivative]
  ring

theorem rawDerivative_beta (P : ProfileBounds M) (hr : r ∈ J₀) :
    rawDerivative M.C_circ r (P.beta_ext r) (P.V_ext r) (derivWithin P.V_ext J₀ r) = 0 := by
  have hb := P.hbeta_ext_mem r hr
  have hs : 0 < sin (P.beta_ext r) :=
    sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans (by unfold P_pi2; linarith [pi_pos]))
  have hc : 0 < cos (P.beta_ext r) := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], hb.2⟩
  rw [slope_eqOn P hr]
  dsimp only [halfParam]
  rw [← odeObj_eq _ _ _ (profile_root P hr).mem, (half_spec hb).2,
    rawDerivative, odeObj, ← sin_mul_tan_half hb]
  field_simp
  ring

def FreePiece (P : ProfileBounds M) (r₁ : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc T r₁, k (r + sin (P.beta_ext r)) = rawK M.C_circ P.V_ext (P.beta_ext r) r

end

end DelaunayDirect.SignChanges.ProfileGrid
