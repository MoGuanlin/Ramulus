import DelaunayDirect.SignChanges.ProfileEquation
import DelaunayDirect.SignChanges.Constants

namespace DelaunayDirect.SignChanges.ProfileRoot

open DirectModel Real Set ExitInterval

noncomputable section

variable {C r β w p : ℝ}

theorem odeObj_eq (C r w : ℝ) (hp : p ∈ Ioo 0 1) :
    odeObj C r w (2 * arctan p) = -F (1 + C * cos r) (C * sin r) w p := by
  have ht := angle_mem hp
  have hc : 0 < cos (2 * arctan p) :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hp₀ := hp.1
  have hz := z_pos hp
  rw [odeObj, cos_add, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (2 * arctan p),
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ (by linarith : cos (2 * arctan p) ≠ -1),
    mul_div_cancel_left₀ _ two_ne_zero, tan_arctan, F]
  field_simp
  ring

theorem IsRoot.of_min (hβ : β ∈ Ioo 0 P_pi2)
    (hmin : ∀ j ∈ Ioo 0 P_pi2, odeObj C r w β ≤ odeObj C r w j) :
    IsRoot (1 + C * cos r) (C * sin r) w (tan (β / 2)) := by
  obtain ⟨hp, he⟩ := half_spec hβ
  have hm : IsMaxOn (F (1 + C * cos r) (C * sin r) w) (Ioo 0 1) (tan (β / 2)) := by
    refine isMaxOn_iff.mpr fun q hq => ?_
    have h := hmin _ (angle_mem hq)
    rwa [← he, odeObj_eq _ _ _ hp, odeObj_eq _ _ _ hq, neg_le_neg_iff] at h
  exact ⟨hp, (hm.isLocalMax (isOpen_Ioo.mem_nhds hp)).hasDerivAt_eq_zero (dF _ _ _ hp)⟩

theorem odeRHS_eq (hβ : β ∈ Ioo 0 P_pi2)
    (hmin : ∀ j ∈ Ioo 0 P_pi2, odeObj C r w β ≤ odeObj C r w j) :
    odeRHS C r w = -F (1 + C * cos r) (C * sin r) w (tan (β / 2)) := by
  obtain ⟨hp, he⟩ := half_spec hβ
  rw [← odeObj_eq C r w hp, he]
  refine IsLeast.csInf_eq ⟨⟨β, hβ, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact hmin j hj

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem profile_root (hr : r ∈ domExt M.a0) :
    IsRoot (1 + M.C_circ * cos r) (M.C_circ * sin r) (P.V_ext r) (tan (P.beta_ext r / 2)) :=
  IsRoot.of_min (P.hbeta_ext_mem r hr) (P.hbeta_ext_min r hr)

theorem profile_root_iff (hr : r ∈ domExt M.a0) (hB : 1 < M.C_circ * sin r) :
    IsRoot (1 + M.C_circ * cos r) (M.C_circ * sin r) (P.V_ext r) p ↔
      p = tan (P.beta_ext r / 2) := by
  have h := profile_root P hr
  exact ⟨fun hp => hp.unique h hB (P.hV_ext_reg.2 r hr).1, fun he => he.symm ▸ h⟩

theorem profile_slope (hr : r ∈ domExt M.a0) :
    HasDerivWithinAt P.V_ext
      (-F (1 + M.C_circ * cos r) (M.C_circ * sin r) (P.V_ext r) (tan (P.beta_ext r / 2)))
      (domExt M.a0) r := by
  rw [← odeRHS_eq (P.hbeta_ext_mem r hr) (P.hbeta_ext_min r hr)]
  exact (P.hV_ext_reg.2 r hr).2

def fpNumBox (A B W X : ExitInterval) :=
  let s := X.square
  let z := (point 1).sub s
  let first := ((A.roundedMul s).add (W.roundedMul z)).roundedMul z.square
  let last := (((X.add X).add X).sub (B.add B)).sub (s.roundedMul X)
  first.add (((s.add s).roundedMul X).roundedMul last)

variable {a b : ℝ} {A B W X : ExitInterval}

theorem mem_fpNumBox (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (hw : w ∈ W.carrier) (hp : p ∈ X.carrier) :
    fp_num a b w p ∈ (fpNumBox A B W X).carrier := by
  have hs := mem_square hp
  have hz := mem_sub (mem_point 1) hs
  rw [fp_num]
  dsimp only
  rw [two_mul (p ^ 2), show 3 * p = p + p + p by ring, two_mul b]
  exact mem_add
    (mem_roundedMul (mem_add (mem_roundedMul ha hs) (mem_roundedMul hw hz)) (mem_square hz))
    (mem_roundedMul (mem_roundedMul (mem_add hs hs) hp)
      (mem_sub (mem_sub (mem_add (mem_add hp hp) hp) (mem_add hb hb)) (mem_roundedMul hs hp)))

def fpTest (a b w p : ℝ) := fpNumBox (point a) (point b) (point w) (point p)

theorem mem_fpTest (a b w p : ℝ) : fp_num a b w p ∈ (fpTest a b w p).carrier :=
  mem_fpNumBox (mem_point a) (mem_point b) (mem_point w) (mem_point p)

theorem IsRoot.extremes (hp : IsRoot a b w p)
    (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hB : 1 < B.lo) (hW : 0 < W.lo) :
    ∃ l u, IsRoot A.lo B.hi W.lo l ∧ IsRoot A.hi B.lo W.hi u ∧ p ∈ Icc l u := by
  have hb' := hB.trans_le hb.1
  have hw' := hW.trans_le hw.1
  obtain ⟨l, hl, _⟩ := existsUnique_root A.lo (hb'.trans_le hb.2) hW
  obtain ⟨u, hu, _⟩ := existsUnique_root A.hi hB (hw'.trans_le hw.2)
  exact ⟨l, u, hl, hu, hl.le_of_params hp hb' hW ha.1 hb.2 hw.1,
    hp.le_of_params hu hB hw' ha.2 hb.1 hw.2⟩

structure ExtremeSigns (A B W X : ExitInterval) : Prop where
  lo_mem : X.lo ∈ Ioo 0 1
  hi_mem : X.hi ∈ Ioo 0 1
  pos : 0 < (fpTest A.lo B.hi W.lo X.lo).lo
  neg : (fpTest A.hi B.lo W.hi X.hi).hi < 0

theorem ExtremeSigns.subset (hs : ExtremeSigns A B W X) : X.carrier ⊆ Ioo 0 1 :=
  fun _ hx => ⟨hs.lo_mem.1.trans_le hx.1, hx.2.trans_lt hs.hi_mem.2⟩

theorem ExtremeSigns.bracket (hs : ExtremeSigns A B W X) (hp : IsRoot a b w p)
    (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hB : 1 < B.lo) (hW : 0 < W.lo) : p ∈ Ioo X.lo X.hi := by
  obtain ⟨l, u, hl, hu, h⟩ := hp.extremes ha hb hw hB hW
  have hpos := hs.pos.trans_le (mem_fpTest _ _ _ _).1
  have hneg := (mem_fpTest _ _ _ _).2.trans_lt hs.neg
  have h₁ := hl.fp_num_pos_iff (hB.trans_le (hb.1.trans hb.2)) hW hs.lo_mem
  have h₂ := hu.fp_num_neg_iff hB (hW.trans_le (hw.1.trans hw.2)) hs.hi_mem
  exact ⟨(h₁.mp hpos).trans_le h.1, h.2.trans_lt (h₂.mp hneg)⟩

def coeffA (sc : SinCos) := (point 1).add (cBox.roundedMul sc.c)
def coeffB (sc : SinCos) := cBox.roundedMul sc.s

variable {sc : SinCos}

theorem mem_coeffA (M : MatchingRootBounds) (hsc : sc.Contains r) :
    1 + M.C_circ * cos r ∈ (coeffA sc).carrier :=
  mem_add (mem_point 1) (mem_roundedMul (mem_cBox M) hsc.2)

theorem mem_coeffB (M : MatchingRootBounds) (hsc : sc.Contains r) :
    M.C_circ * sin r ∈ (coeffB sc).carrier :=
  mem_roundedMul (mem_cBox M) hsc.1

theorem profile_bracket (hr : r ∈ domExt M.a0) (hsc : sc.Contains r)
    (hw : P.V_ext r ∈ W.carrier) (hB : 1 < (coeffB sc).lo) (hW : 0 < W.lo)
    (hs : ExtremeSigns (coeffA sc) (coeffB sc) W X) :
    tan (P.beta_ext r / 2) ∈ X.carrier :=
  Ioo_subset_Icc_self (hs.bracket (profile_root P hr) (mem_coeffA M hsc) (mem_coeffB M hsc)
    hw hB hW)

end

end DelaunayDirect.SignChanges.ProfileRoot
