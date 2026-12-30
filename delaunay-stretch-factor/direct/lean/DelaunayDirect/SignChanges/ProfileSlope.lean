import DelaunayDirect.SignChanges.ProfileSearch
import DelaunayDirect.SignChanges.ExitInverse

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

namespace ExitInterval

def twice (I : ExitInterval) := I.add I
def roundedDivPos (I J : ExitInterval) := (I.divPos J).outward

variable {I J : ExitInterval} {x y : ℝ}

theorem mem_twice (hx : x ∈ I.carrier) : 2 * x ∈ I.twice.carrier := by
  rw [two_mul]
  exact mem_add hx hx

theorem mem_roundedDivPos (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) (hp : 0 < J.lo) :
    x / y ∈ (I.roundedDivPos J).carrier :=
  (outward_covers _).subset (mem_divPos hx hy hp)

theorem down_mono : Monotone down := by
  intro x y h
  exact ProfileSearch.grid_strictMono.monotone
    (Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity)))

theorem square_lo (hx : 0 ≤ x) (hl : x ≤ I.lo) : down (x ^ 2) ≤ I.square.lo :=
  down_mono (pow_le_pow_left₀ hx (hl.trans ((le_max_right _ _).trans (le_max_left _ _))) _)

theorem roundedMul_lo (hi : I.lo ≤ I.hi) (hj : J.lo ≤ J.hi)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x ≤ I.lo) (hk : y ≤ J.lo) :
    down (x * y) ≤ (I.roundedMul J).lo := by
  have prod {a b : ℝ} (ha : x ≤ a) (hb : y ≤ b) := mul_le_mul ha hb hy (hx.trans ha)
  exact down_mono (le_min (le_min (prod hl hk) (prod hl (hk.trans hj)))
    (le_min (prod (hl.trans hi) hk) (prod (hl.trans hi) (hk.trans hj))))

end ExitInterval

namespace ProfileSlope

open ExitInterval ProfileRoot ProfileSearch

def zBox (X : ExitInterval) := (point 1).sub X.square

def denominator (X : ExitInterval) := (X.roundedMul (zBox X)).square.twice

variable {A B W X : ExitInterval} {a b w m p q : ℝ}

theorem mem_zBox (hp : p ∈ X.carrier) : 1 - p ^ 2 ∈ (zBox X).carrier :=
  mem_sub (mem_point 1) (mem_square hp)

theorem mem_denominator (hp : p ∈ X.carrier) :
    2 * (p * (1 - p ^ 2)) ^ 2 ∈ (denominator X).carrier :=
  mem_twice (mem_square (mem_roundedMul hp (mem_zBox hp)))

theorem zBox_lo (hl : 0 ≤ X.lo) (ho : X.lo ≤ X.hi) (hu : X.hi ≤ 3 / 4) :
    7 / 16 ≤ (zBox X).lo := by
  have hh := hl.trans ho
  have habs : X.absI.hi = X.hi := max_eq_right ((neg_nonpos.mpr hl).trans hh)
  have hs : X.square.hi ≤ 9 / 16 := by
    change -down (-(X.absI.hi ^ 2)) ≤ _
    rw [habs]
    exact (neg_le_neg (down_mono (neg_le_neg (pow_le_pow_left₀ hh hu 2)))).trans
      (by norm_num [down, grid])
  change (7 : ℝ) / 16 ≤ 1 - X.square.hi
  linarith

theorem denominator_lo (hl : 1 / 32 ≤ X.lo) (ho : X.lo ≤ X.hi) (hu : X.hi ≤ 3 / 4) :
    49 / 131072 ≤ (denominator X).lo := by
  have hz := zBox_lo ((by norm_num : (0 : ℝ) ≤ 1 / 32).trans hl) ho hu
  have hz' := mem_zBox (X := X) (left_mem_Icc.mpr ho)
  have hm : 7 / 512 ≤ (X.roundedMul (zBox X)).lo := by
    refine le_trans ?_ (roundedMul_lo ho (hz'.1.trans hz'.2) (by norm_num) (by norm_num) hl hz)
    norm_num [down, grid]
  have hs := square_lo (by norm_num) hm
  exact le_trans (by norm_num [down, grid]) (add_le_add hs hs)

def midpointValue (A B W : ExitInterval) (m : ℝ) :=
  let M := point m
  let first := (((point 1).add M.square).roundedMul W).roundedDivPos M.twice
  let last := (M.square.roundedMul (B.sub M)).roundedDivPos (zBox M)
  (first.sub (A.roundedMul M).half).add last

def correction (A B W X : ExitInterval) (m : ℝ) :=
  ((X.sub (point m)).roundedMul (fpNumBox A B W X)).roundedDivPos (denominator X)

def centered (A B W X : ExitInterval) :=
  (midpointValue A B W X.mid).sub (correction A B W X X.mid)

theorem mem_midpointValue (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hm : 0 < m) (hu : m ≤ 3 / 4) : -F a b w m ∈ (midpointValue A B W m).carrier := by
  have hz : 0 < (zBox (point m)).lo :=
    lt_of_lt_of_le (by norm_num) (zBox_lo hm.le le_rfl hu)
  have h := mem_point m
  have hs := mem_square h
  rw [show -F a b w m =
    (1 + m ^ 2) * w / (2 * m) - a * m / 2 + m ^ 2 * (b - m) / (1 - m ^ 2) by
      unfold F
      ring]
  exact mem_add (mem_sub
    (mem_roundedDivPos (mem_roundedMul (mem_add (mem_point 1) hs) hw) (mem_twice h)
      (add_pos hm hm))
    (mem_half (mem_roundedMul ha h)))
    (mem_roundedDivPos (mem_roundedMul hs (mem_sub hb h)) (mem_zBox h) hz)

theorem correction_eq (a b w p m : ℝ) (hq : q ∈ Ioo 0 1) :
    (p - m) * fp_num a b w q / (2 * (q * (1 - q ^ 2)) ^ 2) =
      Fp a b w q * (p - m) := by
  rw [fp_num_eq _ _ _ hq, mul_pow, ← mul_assoc (2 : ℝ), div_eq_iff (factor_pos hq).ne']
  ring

theorem mem_correction (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hp : p ∈ X.carrier) (hq : q ∈ X.carrier) (hq' : q ∈ Ioo 0 1)
    (hd : 0 < (denominator X).lo) (m : ℝ) :
    Fp a b w q * (p - m) ∈ (correction A B W X m).carrier := by
  rw [← correction_eq _ _ _ _ _ hq']
  exact mem_roundedDivPos
    (mem_roundedMul (mem_sub hp (mem_point m)) (mem_fpNumBox ha hb hw hq))
    (mem_denominator hq) hd

theorem mem_centered (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hp : p ∈ X.carrier) (hs : X.carrier ⊆ Ioo 0 1)
    (hl : 1 / 32 ≤ X.lo) (hu : X.hi ≤ 3 / 4) :
    -F a b w p ∈ (centered A B W X).carrier := by
  have ho := hp.1.trans hp.2
  have hm := (mid_spec ho).1
  have segment : uIcc X.mid p ⊆ X.carrier := uIcc_subset_Icc hm hp
  obtain ⟨q, hq, he⟩ := interval_increment (g := F a b w) (d := Fp a b w)
    (fun t ht => (dF a b w (hs ht)).hasDerivWithinAt) segment
  have hd : 0 < (denominator X).lo := lt_of_lt_of_le (by norm_num) (denominator_lo hl ho hu)
  have h₀ := mem_midpointValue ha hb hw (hs hm).1 (hm.2.trans hu)
  have h₁ := mem_correction ha hb hw hp (segment hq) (hs (segment hq)) hd X.mid
  rw [← he] at h₁
  simpa only [centered, sub_sub_eq_add_sub, neg_add_cancel, zero_sub] using mem_sub h₀ h₁

def eval (sc : SinCos) (W : ExitInterval) :=
  let A := coeffA sc
  let B := coeffB sc
  centered A B W (opt A B W)

structure Guards (sc : SinCos) (W : ExitInterval) : Prop where
  coeff : 1 < (coeffB sc).lo
  value : 0 < W.lo
  signs : Checks (coeffA sc) (coeffB sc) W

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r : ℝ} {sc : SinCos}

theorem mem_derivWithin (hr : r ∈ domExt M.a0) (hsc : sc.Contains r)
    (hw : P.V_ext r ∈ W.carrier) (h : Guards sc W) :
    derivWithin P.V_ext (domExt M.a0) r ∈ (eval sc W).carrier := by
  have hT : r0_of M.a0 < 204 / 100 := by linarith [M.hr0_bounds.2]
  rw [(profile_slope P hr).derivWithin (uniqueDiffOn_Icc hT r hr)]
  have hp := mem_opt P hr hsc hw h.coeff h.value h.signs
  exact mem_centered (mem_coeffA M hsc) (mem_coeffB M hsc) hw hp
    h.signs.extremeSigns.subset h.signs.bounds.1 h.signs.bounds.2

end ProfileSlope

end

end DelaunayDirect.SignChanges
