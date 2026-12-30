import DelaunayDirect.MediumAngles.ProfileJet

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {r d : ℝ}

private theorem linear_increment {f : ℝ → ℝ} (hd : 0 ≤ d)
    (hf : ∀ x ∈ Icc r (r + d), DifferentiableAt ℝ f x) :
    ∃ y ∈ Icc r (r + d), f (r + d) = f r + d * deriv f y := by
  have h := le_add_of_nonneg_right (a := r) hd
  obtain ⟨y, hy, he⟩ := domain_mvt
    (fun x hx => (hf x hx).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    (convex_Icc ..) (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  change f (r + d) - f r = (r + d - r) * deriv f y at he
  rw [add_sub_cancel_left] at he
  exact ⟨y, segment_subset_Icc h hy, sub_eq_iff_eq_add'.mp he⟩

private theorem quadratic_increment {f : ℝ → ℝ} (hd : 0 ≤ d)
    (hf : ∀ x ∈ Icc r (r + d), DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc r (r + d), DifferentiableAt ℝ (deriv f) x) :
    ∃ y ∈ Icc r (r + d),
      f (r + d) = f r + d * (deriv f r + d * deriv (deriv f) y / 2) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    exact ⟨r, by simp, by simp⟩
  let L := fun x => f x + (r + d - x) * deriv f x
  let G := fun x => -((r + d - x) ^ 2 / 2)
  have hl (x) (hx : x ∈ Icc r (r + d)) :
      HasDerivAt L ((r + d - x) * deriv (deriv f) x) x := by
    refine ((hf x hx).hasDerivAt.fun_add
      (((hasDerivAt_id' x).const_sub (r + d)).fun_mul (hg x hx).hasDerivAt)).congr_deriv ?_
    ring
  have hG (x) : HasDerivAt G (r + d - x) x := by
    refine ((((hasDerivAt_id' x).const_sub (r + d)).fun_pow 2).div_const 2).fun_neg.congr_deriv ?_
    norm_num
    ring
  obtain ⟨y, hy, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope L
    (fun x => (r + d - x) * deriv (deriv f) x) (lt_add_of_pos_right r h)
    (fun x hx => (hl x hx).continuousAt.continuousWithinAt)
    (fun x hx => hl x (Ioo_subset_Icc_self hx)) G (fun x => r + d - x)
    (fun x _ => (hG x).continuousAt.continuousWithinAt) (fun x _ => hG x)
  refine ⟨y, Ioo_subset_Icc_self hy, mul_right_cancel₀ (sub_pos.mpr hy.2).ne' ?_⟩
  dsimp only [L, G] at he
  linarith only [he]

def profileStepSize : ℝ := 1 / 8192

def profileStepRadius : ℝ := profileStepSize * (22 / 100)

theorem profileStepSize_pos : 0 < profileStepSize := by norm_num [profileStepSize]

def profileStepOffset (r x : ℝ) : ℝ := max 0 (min profileStepSize (x - r))

theorem profileStepOffset_mem (r x : ℝ) : profileStepOffset r x ∈ Icc 0 profileStepSize :=
  ⟨le_max_left .., max_le profileStepSize_pos.le (min_le_left ..)⟩

theorem profileStepOffset_bounds {x rl ru xl xu : ℝ} (hr : r ∈ Icc rl ru) (hx : x ∈ Icc xl xu) :
    profileStepOffset r x ∈ Icc (profileStepOffset ru xl) (profileStepOffset rl xu) :=
  ⟨max_le_max_left _ (min_le_min_left _ (sub_le_sub hx.1 hr.2)),
    max_le_max_left _ (min_le_min_left _ (sub_le_sub hx.2 hr.1))⟩

theorem add_profileStepOffset (r x : ℝ) :
    r + profileStepOffset r x = max r (min (r + profileStepSize) x) := by
  rw [profileStepOffset, add_max, add_min, add_zero, add_sub_cancel]

theorem add_profileStepOffset_of_mem {x : ℝ} (hx : x ∈ Icc r (r + profileStepSize)) :
    r + profileStepOffset r x = x := by
  rw [add_profileStepOffset, min_eq_right hx.2, max_eq_right hx.1]

def profileLinearRange (a : ℝ) (S : Set ℝ) : Set ℝ :=
  {b | ∃ t ∈ Icc 0 profileStepSize, ∃ p ∈ S, b = a + t * p}

private theorem mapsTo_profileLinearRange {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x ∈ Icc r (r + profileStepSize), DifferentiableAt ℝ f x)
    (hs : MapsTo (deriv f) (Icc r (r + profileStepSize)) S) :
    MapsTo f (Icc r (r + profileStepSize)) (profileLinearRange (f r) S) := by
  intro x hx
  have hd : x - r ∈ Icc 0 profileStepSize :=
    ⟨sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩
  have hi : Icc r (r + (x - r)) ⊆ Icc r (r + profileStepSize) :=
    Icc_subset_Icc_right (add_le_add_right hd.2 r)
  obtain ⟨y, hy, he⟩ := linear_increment (f := f) hd.1 (fun _ hz => hf _ (hi hz))
  rw [add_sub_cancel] at he
  exact ⟨_, hd, _, hs (hi hy), he⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M) {wl wu : ℝ}

local notation "V" => M.V_fam M.C_circ

include P in
theorem initialProfile_value_enclosure
    (hr : Icc r (r + profileStepSize) ⊆ Icc (T M) 1.05)
    (hw : V r ∈ Icc wl wu) :
    MapsTo V (Icc r (r + profileStepSize))
      (Icc (wl - profileStepRadius) (wu + profileStepRadius)) := by
  have hs : MapsTo (deriv V) (Icc r (r + profileStepSize)) {p | |p| < 22 / 100} :=
    fun _ hx => initialProfile_deriv_bound P (hr hx)
  intro x hx
  obtain ⟨t, hd, p, hp, he⟩ := mapsTo_profileLinearRange
    (fun _ hz => (initialProfile_jet M (hr hz)).2.1.differentiableAt) hs hx
  have hb : |t * p| ≤ profileStepRadius := by
    rw [abs_mul, abs_of_nonneg hd.1]
    exact mul_le_mul hd.2 (le_of_lt hp) (abs_nonneg _) profileStepSize_pos.le
  rw [he, mem_Icc, sub_eq_add_neg]
  exact ⟨add_le_add hw.1 (abs_le.mp hb).1, add_le_add hw.2 (abs_le.mp hb).2⟩

def ProfileStepBounds (M : MatchingRootBounds) (r wl wu : ℝ) (S Q D : Set ℝ) : Prop :=
  ∀ x ∈ Icc r (r + profileStepSize),
    ∀ w ∈ Icc (wl - profileStepRadius) (wu + profileStepRadius),
      let A := Q₁ M x
      let B := M.C_circ * sin x
      ∀ p, IsProfileRoot A B w p →
        let f := -profileF A B w p
        f ∈ S ∧ profileCurvature A B p f ∈ Q ∧ profileBetaSlope A B w p f ∈ D

theorem initialProfile_increments (hd : 0 ≤ d) (hr : Icc r (r + d) ⊆ Icc (T M) 1.05) :
    (∃ x ∈ Icc r (r + d), V (r + d) = V r + d * (deriv V r + d * deriv (deriv V) x / 2)) ∧
    (∃ x ∈ Icc r (r + d), deriv V (r + d) = deriv V r + d * deriv (deriv V) x) ∧
    (∃ x ∈ Icc r (r + d), beta M (r + d) = beta M r + d * deriv (beta M) x) := by
  have hf (x) (hx : x ∈ Icc r (r + d)) := (initialProfile_jet M (hr hx)).2.1.differentiableAt
  have hg (x) (hx : x ∈ Icc r (r + d)) := (initialProfile_jet M (hr hx)).2.2.1.differentiableAt
  have hb (x) (hx : x ∈ Icc r (r + d)) := (initialProfile_jet M (hr hx)).2.2.2.differentiableAt
  exact ⟨quadratic_increment hd hf hg, linear_increment hd hg, linear_increment hd hb⟩

private theorem add_mul_mem {a b al au bl bu : ℝ} (hd : 0 ≤ d)
    (ha : a ∈ Icc al au) (hb : b ∈ Icc bl bu) :
    a + d * b ∈ Icc (al + d * bl) (au + d * bu) :=
  ⟨add_le_add ha.1 (mul_le_mul_of_nonneg_left hb.1 hd),
    add_le_add ha.2 (mul_le_mul_of_nonneg_left hb.2 hd)⟩

namespace ProfileStepBounds

variable {S Q D : Set ℝ}
  (hr : Icc r (r + profileStepSize) ⊆ Icc (T M) 1.05)
  (hw : M.V_fam M.C_circ r ∈ Icc wl wu)

include P hr hw

theorem rates (H : ProfileStepBounds M r wl wu S Q D) {x : ℝ}
    (hx : x ∈ Icc r (r + profileStepSize)) :
    deriv V x ∈ S ∧ deriv (deriv V) x ∈ Q ∧ deriv (beta M) x ∈ D := by
  obtain ⟨hp, hf, hq, hb⟩ := initialProfile_jet M (hr hx)
  rw [hf.deriv, hq.deriv, hb.deriv]
  exact H x hx _ (initialProfile_value_enclosure P hr hw hx) _ hp

theorem cell (H : ProfileStepBounds M r wl wu S Q D) :
    let step := Icc r (r + profileStepSize)
    let slopes := S ∩ profileLinearRange (deriv V r) Q
    MapsTo (deriv V) step slopes ∧
      MapsTo V step (Icc (wl - profileStepRadius) (wu + profileStepRadius) ∩
        profileLinearRange (V r) slopes) := by
  have hs : MapsTo (deriv V) (Icc r (r + profileStepSize)) S :=
    fun _ hx => (H.rates P hr hw hx).1
  have hq : MapsTo (deriv (deriv V)) (Icc r (r + profileStepSize)) Q :=
    fun _ hx => (H.rates P hr hw hx).2.1
  have hi := hs.inter (mapsTo_profileLinearRange
    (fun _ hx => (initialProfile_jet M (hr hx)).2.2.1.differentiableAt) hq)
  exact ⟨hi, (initialProfile_value_enclosure P hr hw).inter (mapsTo_profileLinearRange
    (fun _ hx => (initialProfile_jet M (hr hx)).2.1.differentiableAt) hi)⟩

theorem increments (H : ProfileStepBounds M r wl wu S Q D) (hd : d ∈ Icc 0 profileStepSize) :
    (∃ q ∈ Q, V (r + d) = V r + d * (deriv V r + d * q / 2)) ∧
    (∃ q ∈ Q, deriv V (r + d) = deriv V r + d * q) ∧
    (∃ z ∈ D, beta M (r + d) = beta M r + d * z) := by
  have hi : Icc r (r + d) ⊆ Icc r (r + profileStepSize) :=
    Icc_subset_Icc_right (add_le_add_right hd.2 r)
  obtain ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩, z, hz, hg⟩ :=
    initialProfile_increments hd.1 (hi.trans hr)
  exact ⟨⟨_, (H.rates P hr hw (hi hx)).2.1, he⟩,
    ⟨_, (H.rates P hr hw (hi hy)).2.1, hf⟩, _, (H.rates P hr hw (hi hz)).2.2, hg⟩

variable {fl fu ql qu bl bu zl zu : ℝ}

theorem value_mem (H : ProfileStepBounds M r wl wu S (Icc ql qu) D)
    (hf : deriv V r ∈ Icc fl fu) (hd : d ∈ Icc 0 profileStepSize) :
    V (r + d) ∈ Icc (wl + d * (fl + d * ql / 2)) (wu + d * (fu + d * qu / 2)) := by
  obtain ⟨q, hq, he⟩ := (H.increments P hr hw hd).1
  rw [he]
  refine add_mul_mem hd.1 hw ⟨add_le_add hf.1 ?_, add_le_add hf.2 ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.1 hd.1) zero_le_two
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hd.1) zero_le_two

theorem next_knot (H : ProfileStepBounds M r wl wu S (Icc ql qu) D)
    (hf : deriv V r ∈ Icc fl fu) :
    V (r + profileStepSize) ∈
      Icc (wl + profileStepSize * (fl + profileStepSize * ql / 2))
        (wu + profileStepSize * (fu + profileStepSize * qu / 2)) :=
  H.value_mem P hr hw hf (right_mem_Icc.mpr profileStepSize_pos.le)

theorem eval (H : ProfileStepBounds M r wl wu S (Icc ql qu) (Icc zl zu))
    (hf : deriv V r ∈ Icc fl fu) (hb : beta M r ∈ Icc bl bu) (hd : d ∈ Icc 0 profileStepSize) :
    V (r + d) ∈ Icc (wl + d * (fl + d * ql / 2)) (wu + d * (fu + d * qu / 2)) ∧
    deriv V (r + d) ∈ Icc (fl + d * ql) (fu + d * qu) ∧
    beta M (r + d) ∈ Icc (bl + d * zl) (bu + d * zu) := by
  obtain ⟨⟨q, hq, he⟩, z, hz, he'⟩ := (H.increments P hr hw hd).2
  rw [he, he']
  exact ⟨H.value_mem P hr hw hf hd, add_mul_mem hd.1 hf hq, add_mul_mem hd.1 hb hz⟩

theorem eval_clipped (H : ProfileStepBounds M r wl wu S (Icc ql qu) (Icc zl zu))
    (hf : deriv V r ∈ Icc fl fu) (hb : beta M r ∈ Icc bl bu) (x : ℝ) :
    let t := profileStepOffset r x
    let y := max r (min (r + profileStepSize) x)
    V y ∈ Icc (wl + t * (fl + t * ql / 2)) (wu + t * (fu + t * qu / 2)) ∧
    deriv V y ∈ Icc (fl + t * ql) (fu + t * qu) ∧
    beta M y ∈ Icc (bl + t * zl) (bu + t * zu) := by
  dsimp only
  rw [← add_profileStepOffset]
  exact H.eval P hr hw hf hb (profileStepOffset_mem r x)

end ProfileStepBounds

end

end DelaunayDirect.MediumAngles
