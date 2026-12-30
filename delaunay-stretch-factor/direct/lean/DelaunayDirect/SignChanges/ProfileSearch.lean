import DelaunayDirect.SignChanges.ProfileRoot

namespace DelaunayDirect.SignChanges.ProfileSearch

open DirectModel Real Set ExitInterval ProfileRoot

structure Bracket where
  lo : ℤ
  hi : ℤ
  deriving Repr

def initial : Bracket := ⟨2 ^ 44 / 32, 2 ^ 44 * 3 / 4⟩

namespace Bracket

def mid (J : Bracket) := (J.lo + J.hi) / 2

def clip (J : Bracket) (s : ℤ) : Bracket :=
  ⟨max J.lo (J.mid - s), min J.hi (J.mid + s)⟩

structure Refines (K J : Bracket) : Prop where
  left : J.lo ≤ K.lo
  ordered : K.lo < K.hi
  right : K.hi ≤ J.hi

variable {J K L : Bracket}

theorem Refines.trans (h : L.Refines K) (g : K.Refines J) : L.Refines J :=
  ⟨g.left.trans h.left, h.ordered, h.right.trans g.right⟩

theorem Refines.mid_eq_tdiv (h : J.Refines initial) :
    J.mid = (J.lo + J.hi).tdiv 2 := by
  have hl := (show 0 < initial.lo by decide).trans_le h.left
  exact (Int.tdiv_eq_ediv_of_nonneg (add_nonneg hl.le (hl.trans h.ordered).le)).symm

theorem mid_raw_eq (J : Bracket) : (raw J.lo J.hi).mid = grid J.mid := by
  rw [mid_raw, mid]
  congr 1
  omega

theorem mid_inside (hw : 1 < J.hi - J.lo) : J.lo < J.mid ∧ J.mid < J.hi := by
  unfold mid
  omega

theorem clip_refines (hw : 1 < J.hi - J.lo) {s : ℤ} (hs : 0 < s) :
    (J.clip s).Refines J := by
  obtain ⟨hl, hh⟩ := mid_inside hw
  refine ⟨le_max_left _ _, ?_, min_le_left _ _⟩
  exact lt_trans (max_lt hl (sub_lt_self _ hs)) (lt_min hh (lt_add_of_pos_right _ hs))

end Bracket

inductive Verdict
  | pos | neg | unclear
  deriving DecidableEq

abbrev Opposite (test : ℤ → Verdict) (J : Bracket) : Prop :=
  test J.lo = .pos ∧ test J.hi = .neg

def probe (test : ℤ → Verdict) (J : Bracket) (s : ℤ) (hs : 0 < s) : Bracket :=
  if h : s < J.hi - J.lo then
    if Opposite test (J.clip s) then J.clip s else probe test J (s * 2) (by omega)
  else J
termination_by (J.hi - J.lo - s).toNat
decreasing_by omega

theorem probe_result (test : ℤ → Verdict) (J : Bracket) (s : ℤ) (hs : 0 < s) :
    probe test J s hs = J ∨ ∃ k : ℕ, s * 2 ^ k < J.hi - J.lo ∧
      probe test J s hs = J.clip (s * 2 ^ k) ∧ Opposite test (J.clip (s * 2 ^ k)) := by
  rw [probe]
  split
  · rename_i hw
    split
    · rename_i hok
      exact .inr ⟨0, by simpa using hw, by simp, by simpa using hok⟩
    · rcases probe_result test J (s * 2) (by omega) with h | ⟨k, hk, he, ho⟩
      · exact .inl h
      · refine .inr ⟨k + 1, ?_⟩
        rw [pow_succ', ← mul_assoc]
        exact ⟨hk, he, ho⟩
  · exact .inl rfl
termination_by (J.hi - J.lo - s).toNat
decreasing_by omega

theorem probe_spec {test : ℤ → Verdict} {J : Bracket} (hw : 1 < J.hi - J.lo)
    (hf : Opposite test J) :
    (probe test J 2 (by decide)).Refines J ∧ Opposite test (probe test J 2 (by decide)) := by
  rcases probe_result test J 2 (by decide) with he | ⟨k, _, he, ho⟩
  · rw [he]
    exact ⟨⟨le_rfl, by omega, le_rfl⟩, hf⟩
  · rw [he]
    exact ⟨Bracket.clip_refines hw (by positivity), ho⟩

def bisect (test : ℤ → Verdict) (J : Bracket) : Bracket :=
  if hw : 1 < J.hi - J.lo then
    match test J.mid with
    | .pos => bisect test ⟨J.mid, J.hi⟩
    | .neg => bisect test ⟨J.lo, J.mid⟩
    | .unclear => probe test J 2 (by decide)
  else J
termination_by (J.hi - J.lo).toNat
decreasing_by all_goals simp only [Bracket.mid]; omega

theorem bisect_unit (test : ℤ → Verdict) {J : Bracket} (hw : J.hi - J.lo = 1) :
    bisect test J = J := by
  rw [bisect, dite_eq_right (by omega)]

theorem bisect_spec (test : ℤ → Verdict) (J : Bracket) (hlt : J.lo < J.hi)
    (hf : Opposite test J) : (bisect test J).Refines J ∧ Opposite test (bisect test J) := by
  by_cases hw : 1 < J.hi - J.lo
  · obtain ⟨hl, hh⟩ := Bracket.mid_inside hw
    rw [bisect, dite_eq_left hw]
    split
    · rename_i hp
      obtain ⟨hr, ho⟩ := bisect_spec test ⟨J.mid, J.hi⟩ hh ⟨hp, hf.2⟩
      exact ⟨hr.trans ⟨hl.le, hh, le_rfl⟩, ho⟩
    · rename_i hn
      obtain ⟨hr, ho⟩ := bisect_spec test ⟨J.lo, J.mid⟩ hl ⟨hf.1, hn⟩
      exact ⟨hr.trans ⟨le_rfl, hl, hh.le⟩, ho⟩
    · exact probe_spec hw hf
  · rw [bisect_unit test (by omega : J.hi - J.lo = 1)]
    exact ⟨⟨le_rfl, hlt, le_rfl⟩, hf⟩
termination_by (J.hi - J.lo).toNat
decreasing_by all_goals omega

noncomputable section

def test (a b w : ℝ) (i : ℤ) : Verdict :=
  let y := fpTest a b w (grid i)
  if 0 < y.lo then .pos else if y.hi < 0 then .neg else .unclear

variable {a b w : ℝ} {i : ℤ}

theorem test_pos_iff : test a b w i = .pos ↔ 0 < (fpTest a b w (grid i)).lo := by
  simp [test, ite_eq_iff]

theorem test_neg_iff : test a b w i = .neg ↔ (fpTest a b w (grid i)).hi < 0 := by
  have h := mem_fpTest a b w (grid i)
  by_cases hp : 0 < (fpTest a b w (grid i)).lo
  · have hn := (hp.trans_le (h.1.trans h.2)).not_gt
    simp [test, hp, hn]
  · simp [test, hp]

theorem test_unclear_iff : test a b w i = .unclear ↔ 0 ∈ (fpTest a b w (grid i)).carrier := by
  simp [test, ite_eq_iff, carrier]

theorem bisect_fallback {J : Bracket} (hm : 0 ∈ (fpTest a b w (grid J.mid)).carrier)
    (hfail : ∀ k : ℕ, 2 * 2 ^ k < J.hi - J.lo → J.clip (2 * 2 ^ k) ≠ J →
      ¬ Opposite (test a b w) (J.clip (2 * 2 ^ k))) :
    bisect (test a b w) J = J := by
  rw [bisect]
  split
  · rw [test_unclear_iff.mpr hm]
    rcases probe_result (test a b w) J 2 (by decide) with he | ⟨k, hk, he, ho⟩
    · exact he
    · exact he.trans (by_contra fun hn => hfail k hk hn ho)
  · rfl

def InitialSigns (a b w : ℝ) : Prop :=
  0 < (fpTest a b w (1 / 32)).lo ∧ (fpTest a b w (3 / 4)).hi < 0

theorem initial_lo : grid initial.lo = 1 / 32 := by norm_num [initial, grid]
theorem initial_hi : grid initial.hi = 3 / 4 := by norm_num [initial, grid]

theorem initial_iff : Opposite (test a b w) initial ↔ InitialSigns a b w := by
  rw [Opposite, test_pos_iff, test_neg_iff, initial_lo, initial_hi, InitialSigns]

def bound (a b w : ℝ) := bisect (test a b w) initial

theorem bound_spec (h : InitialSigns a b w) :
    (bound a b w).Refines initial ∧
      0 < (fpTest a b w (grid (bound a b w).lo)).lo ∧
      (fpTest a b w (grid (bound a b w).hi)).hi < 0 := by
  obtain ⟨hr, hp, hn⟩ := bisect_spec _ initial (by decide) (initial_iff.mpr h)
  exact ⟨hr, test_pos_iff.mp hp, test_neg_iff.mp hn⟩

theorem grid_strictMono : StrictMono grid := by
  intro l u h
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by positivity)

theorem Bracket.Refines.bounds {J : Bracket} (h : J.Refines initial) :
    1 / 32 ≤ grid J.lo ∧ grid J.lo < grid J.hi ∧ grid J.hi ≤ 3 / 4 := by
  rw [← initial_lo, ← initial_hi]
  exact ⟨grid_strictMono.monotone h.left, grid_strictMono h.ordered,
    grid_strictMono.monotone h.right⟩

def opt (A B W : ExitInterval) : ExitInterval :=
  raw (bound A.lo B.hi W.lo).lo (bound A.hi B.lo W.hi).hi

structure Checks (A B W : ExitInterval) : Prop where
  lower : InitialSigns A.lo B.hi W.lo
  upper : InitialSigns A.hi B.lo W.hi

variable {A B W : ExitInterval}

theorem Checks.bounds (h : Checks A B W) :
    1 / 32 ≤ (opt A B W).lo ∧ (opt A B W).hi ≤ 3 / 4 :=
  ⟨(bound_spec h.lower).1.bounds.1, (bound_spec h.upper).1.bounds.2.2⟩

theorem Checks.extremeSigns (h : Checks A B W) : ExtremeSigns A B W (opt A B W) := by
  obtain ⟨hl, hp, _⟩ := bound_spec h.lower
  obtain ⟨hu, _, hn⟩ := bound_spec h.upper
  have inside {J : Bracket} (hr : J.Refines initial) :
      grid J.lo ∈ Ioo 0 1 ∧ grid J.hi ∈ Ioo 0 1 := by
    obtain ⟨hl, hm, hh⟩ := hr.bounds
    have h₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hl
    have h₁ := lt_of_le_of_lt hh (by norm_num : (3 : ℝ) / 4 < 1)
    exact ⟨⟨h₀, hm.trans h₁⟩, ⟨h₀.trans hm, h₁⟩⟩
  exact ⟨(inside hl).1, (inside hu).2, hp, hn⟩

theorem Checks.ordered (h : Checks A B W) (ha : A.lo ≤ A.hi) (hb : B.lo ≤ B.hi)
    (hw : W.lo ≤ W.hi) (hB : 1 < B.lo) (hW : 0 < W.lo) :
    (opt A B W).lo < (opt A B W).hi := by
  obtain ⟨p, hp, _⟩ := existsUnique_root A.lo hB hW
  have hm := h.extremeSigns.bracket hp ⟨le_rfl, ha⟩ ⟨le_rfl, hb⟩ ⟨le_rfl, hw⟩ hB hW
  exact hm.1.trans hm.2

theorem Checks.raw_valid (h : Checks A B W) (ha : A.lo ≤ A.hi) (hb : B.lo ≤ B.hi)
    (hw : W.lo ≤ W.hi) (hB : 1 < B.lo) (hW : 0 < W.lo) :
    let l := (bound A.lo B.hi W.lo).lo
    let u := (bound A.hi B.lo W.hi).hi
    (-(2 ^ 62) : ℤ) < l ∧ l < u ∧ u < 2 ^ 62 :=
  ⟨lt_of_lt_of_le (by decide : -(2 ^ 62) < initial.lo) (bound_spec h.lower).1.left,
    grid_strictMono.lt_iff_lt.mp (h.ordered ha hb hw hB hW),
    lt_of_le_of_lt (bound_spec h.upper).1.right (by decide : initial.hi < 2 ^ 62)⟩

theorem mem_opt {M : MatchingRootBounds} (P : ProfileBounds M) {r : ℝ} {sc : SinCos}
    (hr : r ∈ domExt M.a0) (hsc : sc.Contains r) (hw : P.V_ext r ∈ W.carrier)
    (hB : 1 < (coeffB sc).lo) (hW : 0 < W.lo) (h : Checks (coeffA sc) (coeffB sc) W) :
    tan (P.beta_ext r / 2) ∈ (opt (coeffA sc) (coeffB sc) W).carrier :=
  profile_bracket P hr hsc hw hB hW h.extremeSigns

end

end DelaunayDirect.SignChanges.ProfileSearch
