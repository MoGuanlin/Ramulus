import DelaunayDirect.SignChanges.ProfileRoot
import DelaunayDirect.SignChanges.ExitInverse

namespace DelaunayDirect.SignChanges.ProfileRoot

open DirectModel Real Set Filter
open scoped Topology

noncomputable section

section Limits

variable {ι : Type*} {L : Filter ι} {A B w p : ι → ℝ} {a b v t : ℝ}

theorem tendsto_Fp (ha : Tendsto A L (𝓝 a)) (hb : Tendsto B L (𝓝 b))
    (hv : Tendsto w L (𝓝 v)) (q : ℝ) :
    Tendsto (fun i => Fp (A i) (B i) (w i) q) L (𝓝 (Fp a b v q)) := by
  have hm := (((hb.const_mul 2).const_sub (3 * q)).sub_const (q ^ 3)).const_mul q
  exact ((ha.div_const 2).add (hm.div_const ((1 - q ^ 2) ^ 2))).add
    ((hv.mul_const (1 - q ^ 2)).div_const (2 * q ^ 2))

theorem IsRoot.tendsto (ht : IsRoot a b v t) (hb : 1 < b) (hv : 0 < v)
    (ha' : Tendsto A L (𝓝 a)) (hb' : Tendsto B L (𝓝 b)) (hv' : Tendsto w L (𝓝 v))
    (hp : ∀ᶠ i in L, IsRoot (A i) (B i) (w i) (p i)) : Tendsto p L (𝓝 t) := by
  have anti := Fp_strictAntiOn a hb hv
  have hanti : ∀ᶠ i in L, StrictAntiOn (Fp (A i) (B i) (w i)) (Ioo 0 1) := by
    filter_upwards [hb'.eventually_const_lt hb, hv'.eventually_const_lt hv] with i hi hj
    exact Fp_strictAntiOn _ hi hj
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨q, hlq, hqt⟩ := exists_between (max_lt hl ht.mem.1)
    have hq : q ∈ Ioo 0 1 := ⟨(le_max_right _ _).trans_lt hlq, hqt.trans ht.mem.2⟩
    have hpos := ht.eq_zero.symm.trans_lt (anti hq ht.mem hqt)
    filter_upwards [hp, hanti, (tendsto_Fp ha' hb' hv' q).eventually_const_lt hpos]
      with i hi hdec hs
    exact ((le_max_left _ _).trans_lt hlq).trans
      ((hdec.lt_iff_gt hi.mem hq).mp (hi.eq_zero.trans_lt hs))
  · intro u hu
    obtain ⟨q, htq, hqu⟩ := exists_between (lt_min hu ht.mem.2)
    have hq : q ∈ Ioo 0 1 := ⟨ht.mem.1.trans htq, hqu.trans_le (min_le_right _ _)⟩
    have hneg := (anti ht.mem hq htq).trans_eq ht.eq_zero
    filter_upwards [hp, hanti, (tendsto_Fp ha' hb' hv' q).eventually_lt_const hneg]
      with i hi hdec hs
    exact ((hdec.lt_iff_gt hq hi.mem).mp (hs.trans_eq hi.eq_zero.symm)).trans
      (hqu.trans_le (min_le_left _ _))

theorem tendsto_Np (hb : Tendsto B L (𝓝 b)) (hv : Tendsto w L (𝓝 v))
    (hp : Tendsto p L (𝓝 t)) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun i => Np (B i) (w i) (p i)) L (𝓝 (Np b v t)) := by
  have h₁ := (hb.sub_const 1).mul (((hp.pow 2).const_mul 3).const_add 1)
  have h₂ := (hp.const_sub 1).pow 3
  have hz := ((hp.pow 2).const_sub 1).pow 3
  exact (((h₁.add h₂).const_mul 2).div hz (pow_ne_zero _ (z_pos ht).ne')).add
    (hv.div (hp.pow 3) (pow_ne_zero _ ht.1.ne'))

end Limits

theorem IsRoot.increment {a b v p t : ℝ} (hp : IsRoot a b v p) (ht : t ∈ Ioo 0 1) :
    ∃ q ∈ uIcc t p, Fp a b v t = Np b v q * (p - t) := by
  have hs := ordConnected_Ioo.uIcc_subset ht hp.mem
  obtain ⟨q, hq, he⟩ := interval_increment (g := Fp a b v) (d := fun x => -Np b v x)
    (fun x hx => (dFp a b v hx).hasDerivWithinAt) hs
  rw [hp.eq_zero, zero_sub, neg_mul, neg_inj] at he
  exact ⟨q, hq, he⟩

variable {S : Set ℝ} {r f : ℝ}

theorem implicit_deriv {A B w p : ℝ → ℝ} {d : ℝ}
    (hr : r ∈ S) (h : ∀ x ∈ S, IsRoot (A x) (B x) (w x) (p x))
    (hb : 1 < B r) (hw : 0 < w r) (cb : ContinuousWithinAt B S r)
    (cw : ContinuousWithinAt w S r) (cp : ContinuousWithinAt p S r)
    (hd : HasDerivWithinAt (fun x => Fp (A x) (B x) (w x) (p r)) d S r) :
    HasDerivWithinAt p (d / Np (B r) (w r) (p r)) S r := by
  have ht := h r hr
  choose! q hq he using fun x hx => (h x hx).increment ht.mem
  have hlim : Tendsto q (𝓝[S] r) (𝓝 (p r)) :=
    (tendsto_const_nhds.uIcc cp.tendsto).of_smallSets (eventually_mem_nhdsWithin.mono hq)
  have hn := (tendsto_Np cb.tendsto cw.tendsto hlim ht.mem).mono_left
    (nhdsWithin_mono r (sdiff_subset (s := S) (t := {r})))
  have hn₀ := (Np_pos hb hw ht.mem).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  refine (hd.div hn hn₀).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hn.eventually_ne hn₀] with x hx hxN
  simp only [Pi.div_apply, slope_def_field, ht.eq_zero, sub_zero, he x hx.1]
  rw [div_right_comm, mul_div_cancel_left₀ _ hxN]

def fixedRate (A B p f : ℝ) :=
  -B / 2 - 2 * (A - 1) * p / (1 - p ^ 2) ^ 2 + (1 - p ^ 2) * f / (2 * p ^ 2)

theorem dFp_fixed {V : ℝ → ℝ} (C p : ℝ) (hV : HasDerivWithinAt V f S r) :
    HasDerivWithinAt (fun x => Fp (1 + C * cos x) (C * sin x) (V x) p)
      (fixedRate (1 + C * cos r) (C * sin r) p f) S r := by
  have hA := ((Real.hasDerivAt_cos r).const_mul C).const_add 1
  have hB := (Real.hasDerivAt_sin r).const_mul C
  have hm := (((hB.const_mul 2).const_sub (3 * p)).sub_const (p ^ 3)).const_mul p
  have h₁ := (hA.div_const 2).add (hm.div_const ((1 - p ^ 2) ^ 2))
  have h₂ := (hV.mul_const (1 - p ^ 2)).div_const (2 * p ^ 2)
  refine (h₁.hasDerivWithinAt.add h₂).congr_deriv ?_
  unfold fixedRate
  ring

variable {M : MatchingRootBounds} (P : ProfileBounds M)

def halfParam (r : ℝ) := tan (P.beta_ext r / 2)

theorem continuousWithinAt_halfParam (hr : r ∈ domExt M.a0) (hb : 1 < M.C_circ * sin r) :
    ContinuousWithinAt (halfParam P) (domExt M.a0) r := by
  have ha : Continuous (fun x => 1 + M.C_circ * cos x) := by fun_prop
  have hB : Continuous (fun x => M.C_circ * sin x) := by fun_prop
  exact (profile_root P hr).tendsto hb (P.hV_ext_reg.2 r hr).1
    ha.continuousWithinAt.tendsto hB.continuousWithinAt.tendsto
    (profile_slope P hr).continuousWithinAt.tendsto
    (eventually_mem_nhdsWithin.mono fun _ hx => profile_root P hx)

theorem dHalfParam (hr : r ∈ domExt M.a0) (hb : 1 < M.C_circ * sin r) :
    HasDerivWithinAt (halfParam P)
      (fixedRate (1 + M.C_circ * cos r) (M.C_circ * sin r) (halfParam P r)
        (derivWithin P.V_ext (domExt M.a0) r) /
        Np (M.C_circ * sin r) (P.V_ext r) (halfParam P r)) (domExt M.a0) r := by
  have hV := (profile_slope P hr).differentiableWithinAt.hasDerivWithinAt
  exact implicit_deriv (A := fun x => 1 + M.C_circ * cos x) (B := fun x => M.C_circ * sin x)
    hr (fun _ hx => profile_root P hx) hb (P.hV_ext_reg.2 r hr).1
    (continuous_const.mul continuous_sin).continuousWithinAt hV.continuousWithinAt
    (continuousWithinAt_halfParam P hr hb) (dFp_fixed M.C_circ _ hV)

local notation "T" => r0_of M.a0

theorem dHalfParam_right :
    HasDerivWithinAt (halfParam P)
      (fixedRate (1 + M.C_circ * cos T) (M.C_circ * M.a0) (halfParam P T)
        (derivWithin P.V_ext (Ici T) T) /
        Np (M.C_circ * M.a0) (P.V_ext T) (halfParam P T)) (Ici T) T := by
  have hT : T < 204 / 100 := by linarith [M.hr0_bounds.2]
  have ht : T ∈ domExt M.a0 := ⟨le_rfl, hT.le⟩
  have hc : 3 / 2 < M.C_circ := lt_trans (by norm_num [C_lo15]) M.hC_lo
  have hb : 1 < M.C_circ * sin T := by
    rw [sin_cut M]
    have hc₀ : 0 < M.C_circ := lt_trans (by norm_num) hc
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul hc.le M.ha0_root.1.le (by norm_num) hc₀.le)
  have hn : domExt M.a0 ∈ 𝓝[≥] T := Icc_mem_nhdsGE hT
  have hv := (profile_slope P ht).differentiableWithinAt.hasDerivWithinAt
  have hd := (dHalfParam P ht hb).mono_of_mem_nhdsWithin hn
  rw [sin_cut M, ← (hv.mono_of_mem_nhdsWithin hn).derivWithin (uniqueDiffWithinAt_Ici T)] at hd
  exact hd

end

end DelaunayDirect.SignChanges.ProfileRoot
