import DelaunayDirect.SignChanges.ProfileDerivatives
import DelaunayDirect.SignChanges.ProfileStepSlope

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

namespace ExitInterval

def cube (I : ExitInterval) := I.square.roundedMul I

variable {I J : ExitInterval} {x : ℝ}

theorem mem_cube (hx : x ∈ I.carrier) : x ^ 3 ∈ I.cube.carrier := by
  rw [pow_succ]
  exact mem_roundedMul (mem_square hx) hx

theorem cube_hi (hl : 0 ≤ I.lo) (ho : I.lo ≤ I.hi) (hu : I.hi ≤ 1) :
    I.cube.hi ≤ 1 := by
  have hh := hl.trans ho
  have hs := mem_square (I := I) (left_mem_Icc.mpr ho)
  have hs₁ : I.square.hi ≤ 1 := by
    have ha : I.absI.hi = I.hi := max_eq_right ((neg_nonpos.mpr hl).trans hh)
    change -down (-(I.absI.hi ^ 2)) ≤ 1
    rw [ha]
    exact (neg_le_neg (down_mono (neg_le_neg (pow_le_pow_left₀ hh hu 2)))).trans
      (by norm_num [down, grid])
  have hs₀ := (hs.1.trans hs.2).trans hs₁
  have row {a : ℝ} (ha : a ≤ 1) : max (a * I.lo) (a * I.hi) ≤ 1 :=
    max_le ((mul_le_of_le_one_left hl ha).trans (ho.trans hu))
      ((mul_le_of_le_one_left hh ha).trans hu)
  have h : (I.square.mul I).hi ≤ 1 := max_le (row hs₀) (row hs₁)
  exact (neg_le_neg (down_mono (neg_le_neg h))).trans (by norm_num [down, grid])

theorem roundedDivPos_lo (hl : 0 ≤ I.lo) :
    (I.roundedDivPos J).lo = down (I.lo / J.hi) := by
  simp [roundedDivPos, outward, divPos, hl]

end ExitInterval

namespace ProfileRanges

open ExitInterval ProfileSlope ProfileRoot

variable {A B W X D : ExitInterval} {a b w p f : ℝ}

private theorem sq_lower (hl : 1 / 32 ≤ X.lo) : 1 / 1024 ≤ X.square.lo :=
  le_trans (by norm_num [down, grid]) (square_lo (by norm_num) hl)

private theorem cube_lower (hl : 1 / 32 ≤ X.lo) (ho : X.lo ≤ X.hi) :
    1 / 32768 ≤ X.cube.lo := by
  have hs := mem_square (I := X) (left_mem_Icc.mpr ho)
  refine le_trans ?_ (roundedMul_lo (hs.1.trans hs.2) ho (by norm_num) (by norm_num)
    (sq_lower hl) hl)
  norm_num [down, grid]

structure Bounds (X : ExitInterval) : Prop where
  lower : 1 / 32 ≤ X.lo
  ordered : X.lo ≤ X.hi
  upper : X.hi ≤ 3 / 4

theorem Bounds.pos (h : Bounds X) : 0 < X.lo := lt_of_lt_of_le (by norm_num) h.lower

theorem Bounds.zLower (h : Bounds X) : 1 / 32 ≤ (zBox X).lo :=
  le_trans (by norm_num) (zBox_lo h.pos.le h.ordered h.upper)

theorem Bounds.zOrdered (h : Bounds X) : (zBox X).lo ≤ (zBox X).hi := by
  have hz := mem_zBox (X := X) (left_mem_Icc.mpr h.ordered)
  exact hz.1.trans hz.2

def vBox (X : ExitInterval) := ((point 1).add X.square).roundedDivPos X.twice

def curvatureBox (A B X D : ExitInterval) :=
  let first := ((vBox X).roundedMul D).add (B.roundedMul X).half
  first.add (((A.sub (point 1)).roundedMul X.square).roundedDivPos (zBox X))

theorem mem_vBox (hp : p ∈ X.carrier) (h : Bounds X) :
    (1 + p ^ 2) / (2 * p) ∈ (vBox X).carrier :=
  mem_roundedDivPos (mem_add (mem_point 1) (mem_square hp)) (mem_twice hp) (add_pos h.pos h.pos)

theorem mem_curvatureBox (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (hp : p ∈ X.carrier) (hf : f ∈ D.carrier) (h : Bounds X) :
    curvature a b p f ∈ (curvatureBox A B X D).carrier :=
  mem_add (mem_add (mem_roundedMul (mem_vBox hp h) hf) (mem_half (mem_roundedMul hb hp)))
    (mem_roundedDivPos (mem_roundedMul (mem_sub ha (mem_point 1)) (mem_square hp))
      (mem_zBox hp) (lt_of_lt_of_le (by norm_num) h.zLower))

def npNumerator (B X : ExitInterval) :=
  let t := (point 1).add (X.square.twice.add X.square)
  (((B.sub (point 1)).roundedMul t).add ((point 1).sub X).cube).twice

def npBox (B W X : ExitInterval) :=
  ((npNumerator B X).roundedDivPos (zBox X).cube).add (W.roundedDivPos X.cube)

theorem mem_npNumerator (hb : b ∈ B.carrier) (hp : p ∈ X.carrier) :
    2 * ((b - 1) * (1 + 3 * p ^ 2) + (1 - p) ^ 3) ∈ (npNumerator B X).carrier := by
  have hs := mem_square hp
  rw [show 3 * p ^ 2 = 2 * p ^ 2 + p ^ 2 by ring]
  exact mem_twice (mem_add (mem_roundedMul (mem_sub hb (mem_point 1))
    (mem_add (mem_point 1) (mem_add (mem_twice hs) hs))) (mem_cube (mem_sub (mem_point 1) hp)))

theorem mem_npBox (hb : b ∈ B.carrier) (hw : w ∈ W.carrier) (hp : p ∈ X.carrier)
    (h : Bounds X) : Np b w p ∈ (npBox B W X).carrier :=
  mem_add (mem_roundedDivPos (mem_npNumerator hb hp) (mem_cube (mem_zBox hp))
    (lt_of_lt_of_le (by norm_num) (cube_lower h.zLower h.zOrdered)))
    (mem_roundedDivPos hw (mem_cube hp)
      (lt_of_lt_of_le (by norm_num) (cube_lower h.lower h.ordered)))

theorem npNumerator_lo (hb : B.lo ≤ B.hi) (hB : 1 < B.lo) (h : Bounds X) :
    1 / 16384 ≤ (npNumerator B X).lo := by
  let Y := (point 1).add (X.square.twice.add X.square)
  have hs := mem_square (I := X) (left_mem_Icc.mpr h.ordered)
  have hy := mem_add (mem_point 1) (mem_add (mem_twice hs) hs)
  have hs₀ := square_lo_nonneg X
  have hy₀ : 0 ≤ Y.lo :=
    add_nonneg zero_le_one (add_nonneg (add_nonneg hs₀ hs₀) hs₀)
  have ht : 0 ≤ ((B.sub (point 1)).roundedMul Y).lo := by
    refine le_trans ?_ (roundedMul_lo (I := B.sub (point 1)) (sub_le_sub_right hb 1)
      (hy.1.trans hy.2) le_rfl le_rfl (sub_nonneg.mpr hB.le) hy₀)
    norm_num [down, grid]
  have hc : 1 / 32768 ≤ ((point 1).sub X).cube.lo := by
    apply cube_lower
    · change 1 / 32 ≤ 1 - X.hi
      linarith [h.upper]
    · exact sub_le_sub_left h.ordered 1
  have hl := add_le_add ht hc
  exact le_trans (by norm_num) (add_le_add hl hl)

theorem npBox_lo (hb : B.lo ≤ B.hi) (hB : 1 < B.lo) (hW : 0 < W.lo) (h : Bounds X) :
    1 / 16384 ≤ (npBox B W X).lo := by
  have hn := npNumerator_lo hb hB h
  have hn₀ := (by norm_num : (0 : ℝ) ≤ 1 / 16384).trans hn
  have hz₀ := (by norm_num : (0 : ℝ) ≤ 1 / 32).trans h.zLower
  have hz₁ : (zBox X).cube.hi ≤ 1 :=
    cube_hi hz₀ h.zOrdered (sub_le_self _ (square_lo_nonneg X))
  have hi {I : ExitInterval} (hl : 1 / 32 ≤ I.lo) (ho : I.lo ≤ I.hi) : 0 < I.cube.hi := by
    have hc := mem_cube (I := I) (left_mem_Icc.mpr ho)
    exact (pow_pos (lt_of_lt_of_le (by norm_num) hl) 3).trans_le hc.2
  change 1 / 16384 ≤ ((npNumerator B X).roundedDivPos (zBox X).cube).lo +
    (W.roundedDivPos X.cube).lo
  rw [roundedDivPos_lo hn₀, roundedDivPos_lo hW.le]
  refine le_add_of_le_of_nonneg ?_ (down_nonneg (div_nonneg hW.le (hi h.lower h.ordered).le))
  exact le_trans (by norm_num [down, grid]) (down_mono
    (hn.trans (le_div_self hn₀ (hi h.zLower h.zOrdered) hz₁)))

def fixedRateBox (A B X D : ExitInterval) :=
  let Z := zBox X
  let middle := ((A.sub (point 1)).twice.roundedMul X).roundedDivPos Z.square
  (B.neg.half.sub middle).add ((Z.roundedMul D).roundedDivPos X.square.twice)

def angleRateBox (A B W X D : ExitInterval) :=
  let first := (fixedRateBox A B X D).twice.roundedDivPos (npBox B W X)
  first.roundedDivPos ((point 1).add X.square)

theorem mem_fixedRateBox (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (hp : p ∈ X.carrier) (hf : f ∈ D.carrier) (h : Bounds X) :
    fixedRate a b p f ∈ (fixedRateBox A B X D).carrier := by
  have hs : 0 < X.square.lo := lt_of_lt_of_le (by norm_num) (sq_lower h.lower)
  have hz : 0 < (zBox X).square.lo := lt_of_lt_of_le (by norm_num) (sq_lower h.zLower)
  exact mem_add (mem_sub (mem_half (mem_neg hb))
    (mem_roundedDivPos (mem_roundedMul (mem_twice (mem_sub ha (mem_point 1))) hp)
      (mem_square (mem_zBox hp)) hz))
    (mem_roundedDivPos (mem_roundedMul (mem_zBox hp) hf) (mem_twice (mem_square hp))
      (add_pos hs hs))

theorem mem_angleRateBox (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hw : w ∈ W.carrier)
    (hp : p ∈ X.carrier) (hf : f ∈ D.carrier) (hB : 1 < B.lo) (hW : 0 < W.lo) (h : Bounds X) :
    angleRate a b w p f ∈ (angleRateBox A B W X D).carrier :=
  mem_roundedDivPos (mem_roundedDivPos (mem_twice (mem_fixedRateBox ha hb hp hf h))
    (mem_npBox hb hw hp h) (lt_of_lt_of_le (by norm_num) (npBox_lo (hb.1.trans hb.2) hB hW h)))
    (mem_add (mem_point 1) (mem_square hp)) (add_pos_of_pos_of_nonneg one_pos (square_lo_nonneg X))

structure Prof where
  v : ExitInterval
  p : ExitInterval
  q : ExitInterval
  b : ExitInterval
  bp : ExitInterval

def AngleOn (R : ExitInterval) : Prop := R.lo ≤ (rat 106 100).hi

theorem AngleOn.of_mem {R : ExitInterval} {r : ℝ} (hr : r ∈ R.carrier) (hu : r ≤ 106 / 100) :
    AngleOn R := by
  have h := (mem_rat 106 100).2
  simp only [Int.cast_ofNat, Nat.cast_ofNat] at h
  exact hr.1.trans (hu.trans h)

def paramBox (sc : SinCos) (W : ExitInterval) := ProfileSearch.opt (coeffA sc) (coeffB sc) W

open scoped Classical in
def profile (R : ExitInterval) (sc : SinCos) (W : ExitInterval) : Prof :=
  let X := paramBox sc W
  let D := ProfileSlope.eval sc W
  let q := curvatureBox (coeffA sc) (coeffB sc) X D
  let β := if AngleOn R then ProfileAngle.eval X else point 0
  let db := if AngleOn R then angleRateBox (coeffA sc) (coeffB sc) W X D else point 0
  ⟨W, D, q, β, db⟩

structure Checks (R : ExitInterval) (sc : SinCos) (W : ExitInterval) : Prop
    extends ProfileSlope.Guards sc W where
  residual : AngleOn R → (ProfileAngle.residual (paramBox sc W)).mag ≤ 1 / 5

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r : ℝ} {sc : SinCos} {R : ExitInterval}

structure Prof.Contains (g : Prof) (P : ProfileBounds M) (r : ℝ) (angles : Prop) : Prop where
  value : P.V_ext r ∈ g.v.carrier
  slope : derivWithin P.V_ext (domExt M.a0) r ∈ g.p.carrier
  curvature : derivWithin (derivWithin P.V_ext (domExt M.a0)) (domExt M.a0) r ∈ g.q.carrier
  beta : angles → P.beta_ext r ∈ g.b.carrier
  betaRate : angles → derivWithin P.beta_ext (domExt M.a0) r ∈ g.bp.carrier

theorem mem_profile (hr : r ∈ domExt M.a0) (hsc : sc.Contains r)
    (hw : P.V_ext r ∈ W.carrier) (h : Checks R sc W) :
    (profile R sc W).Contains P r (AngleOn R) := by
  have ha := mem_coeffA M hsc
  have hb := mem_coeffB M hsc
  have hp : halfParam P r ∈ (paramBox sc W).carrier :=
    ProfileSearch.mem_opt P hr hsc hw h.coeff h.value h.signs
  have hx : Bounds (paramBox sc W) := ⟨h.signs.bounds.1, hp.1.trans hp.2, h.signs.bounds.2⟩
  have hf := ProfileSlope.mem_derivWithin P hr hsc hw h.toGuards
  refine ⟨hw, hf, ?_, ?_, ?_⟩
  · rw [derivWithin_slope P hr]
    exact mem_curvatureBox ha hb hp hf hx
  · intro hon
    simp only [profile, hon, ↓reduceIte]
    exact ProfileAngle.mem_beta (P.hbeta_ext_mem r hr) hp (add_pos two_pos hx.pos) (h.residual hon)
  · intro hon
    rw [derivWithin_beta P hr]
    simp only [profile, hon, ↓reduceIte]
    exact mem_angleRateBox ha hb hw hp hf h.coeff h.value hx

end ProfileRanges

namespace ProfileGrid

open ExitInterval ProfileRanges

def segment (i : ℕ) := (coord i).hull (coord (i + 1))
def anchor (i : ℕ) (W : ExitInterval) := profile (coord i) (trigOn i i) W
def wholeStep (i : ℕ) (W : ExitInterval) := profile (segment i) (trigOn i (i + 1)) (stepValue W)

theorem angleOn_coord_iff (i : ℕ) : AngleOn (coord i) ↔ i ≤ 1870 := by
  rw [AngleOn, coord_raw, rat_raw _ (by decide)]
  dsimp only [raw]
  rw [ProfileSearch.grid_strictMono.le_iff_le, ← le_sub_iff_add_le', mul_comm step,
    ← Int.le_ediv_iff_mul_le (show 0 < step by decide)]
  exact Int.ofNat_le

theorem angleOn_segment (i : ℕ) : AngleOn (segment i) ↔ AngleOn (coord i) := by
  unfold AngleOn segment
  rw [hull_raw (Nat.le_succ i), coord_raw]
  dsimp only [raw]
  exact Iff.rfl

variable {M : MatchingRootBounds} (P : ProfileBounds M) {W : ExitInterval} {i : ℕ} {r : ℝ}

theorem angleOn_of_step {a : ℝ} (ha : IsCosineRoot a)
    (hr : r ∈ Icc (knot a i) (knot a (i + 1))) (hu : r ≤ 106 / 100) : AngleOn (coord i) :=
  (angleOn_segment i).mp (AngleOn.of_mem (mem_segment ha hr) hu)

theorem angleOn_of_clock {a : ℝ} (ha : IsCosineRoot a)
    (hc : (segment i).hi < (rat 105 100).lo) : AngleOn (coord i) := by
  have hu : (coord i).hi ≤ (segment i).hi := le_max_left _ _
  have ht := (mem_rat 105 100).1
  apply AngleOn.of_mem (mem_coord ha i)
  exact ((mem_coord ha i).2.trans hu).trans ((hc.le.trans ht).trans (by norm_num))

theorem mem_anchor (hi : i < cells) (hw : P.V_ext (knot M.a0 i) ∈ W.carrier)
    (h : Checks (coord i) (trigOn i i) W) :
    (anchor i W).Contains P (knot M.a0 i) (AngleOn (coord i)) := by
  have hr := step_subset M.ha0_root hi (left_mem_Icc.mpr
    ((knot_strictMono M.a0).monotone (Nat.le_succ i)))
  exact mem_profile P hr (trigOn_contains M.ha0_root le_rfl hi.le ⟨le_rfl, le_rfl⟩) hw h

theorem mem_wholeStep (hi : i < cells) (hr : r ∈ Icc (knot M.a0 i) (knot M.a0 (i + 1)))
    (hw : P.V_ext (knot M.a0 i) ∈ W.carrier)
    (h : Checks (segment i) (trigOn i (i + 1)) (stepValue W)) :
    (wholeStep i W).Contains P r (AngleOn (coord i)) := by
  rw [← angleOn_segment]
  exact mem_profile P (step_subset M.ha0_root hi hr)
    (trigOn_contains M.ha0_root (Nat.le_succ i) hi hr) (mem_stepValue P hi hr hw) h

end ProfileGrid

end

end DelaunayDirect.SignChanges
