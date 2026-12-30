import DelaunayDirect.SignChanges.ProfileQuery

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitInterval

def minI (X Y : ExitInterval) : ExitInterval := ⟨min X.lo Y.lo, min X.hi Y.hi⟩
def maxI (X Y : ExitInterval) : ExitInterval := ⟨max X.lo Y.lo, max X.hi Y.hi⟩

variable {X Y : ExitInterval} {x y : ℝ}

theorem mem_minI (hx : x ∈ X.carrier) (hy : y ∈ Y.carrier) :
    min x y ∈ (X.minI Y).carrier :=
  ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem mem_maxI (hx : x ∈ X.carrier) (hy : y ∈ Y.carrier) :
    max x y ∈ (X.maxI Y).carrier :=
  ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

end ExitInterval

def frozenD (β : ℝ → ℝ) (T r₁ r : ℝ) := if r ≤ r₁ then β r else T

namespace ProfileGrid

def crossingBox := (rat 10190417 (10 ^ 7)).hull (rat 10190424 (10 ^ 7))

theorem crossingBox_raw : crossingBox = raw 17927171173417 17927183487949 := by
  rw [crossingBox, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [hull, raw, grid]

theorem crossingBox_bounds :
    10190416 / 10 ^ 7 < crossingBox.lo ∧ crossingBox.lo < crossingBox.hi ∧
      crossingBox.hi < 10190425 / 10 ^ 7 := by
  rw [crossingBox_raw]
  norm_num [raw, grid]

theorem crossingBox_subset : crossingBox.carrier ⊆ Ioo (10190416 / 10 ^ 7) (10190425 / 10 ^ 7) :=
  fun _ hx => ⟨crossingBox_bounds.1.trans_le hx.1, hx.2.trans_lt crossingBox_bounds.2.2⟩

def CrossingChecks : Prop :=
  CrossingTest tBox.lo tBox.hi (query (rat 1 1)).b.lo (query (rat 104 100)).b.hi ∧
  CrossingTest tBox.lo tBox.hi (query (point crossingBox.lo)).b.lo
    (query (point crossingBox.hi)).b.hi

private theorem initial_hi : (104 : ℝ) / 100 ≤ (rat 104 100).hi := by
  simpa using (mem_rat 104 100).2

private theorem crossing_limits :
    tBox.hi < 1 ∧ 1 < crossingBox.lo ∧ crossingBox.hi < 104 / 100 := by
  rw [tBox_raw, crossingBox_raw]
  norm_num [raw, grid]

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r₁ r t : ℝ}

local notation "T" => r0_of M.a0
local notation "J" => Icc T (104 / 100)

private theorem initial_anti (hs : Steps) (hc : ClockChecks) :
    StrictAntiOn P.beta_ext J :=
  (initial_monotonicity P hs hc).1.mono (Icc_subset_Icc le_rfl initial_hi)

theorem crossing_signs (hs : Steps) (hc : ClockChecks) (hk : CrossingChecks) :
    (T < P.beta_ext 1 ∧ P.beta_ext (104 / 100) < T) ∧
    (T < P.beta_ext crossingBox.lo ∧ P.beta_ext crossingBox.hi < T) := by
  have ht := mem_tBox M.ha0_root
  obtain ⟨h₀, hl, hu⟩ := crossing_limits
  have mem {x : ℝ} {X : ExitInterval} (hx : x ∈ X.carrier) (hl : 1 ≤ x)
      (hu : X.hi ≤ (rat 104 100).hi) : P.beta_ext x ∈ (query X).b.carrier := by
    have h := mem_queryBeta_initial P hs hc hu hx
    rwa [max_eq_right ((ht.2.trans h₀.le).trans hl)] at h
  have h₁ := mem (x := 1) (X := rat 1 1) (by simpa using mem_rat 1 1) le_rfl
    (by rw [rat_raw _ (by decide), rat_raw _ (by decide)]; norm_num [raw, grid])
  have h₂ := mem (x := 104 / 100) (X := rat 104 100)
    (by simpa using mem_rat 104 100) (by norm_num) le_rfl
  have h₃ := mem (mem_point crossingBox.lo) hl.le
    (crossingBox_bounds.2.1.le.trans (hu.le.trans initial_hi))
  have h₄ := mem (mem_point crossingBox.hi) (hl.trans crossingBox_bounds.2.1).le
    (hu.le.trans initial_hi)
  exact ⟨⟨ht.2.trans_lt (hk.1.1.trans_le h₁.1), h₂.2.trans_lt (hk.1.2.trans_le ht.1)⟩,
    ⟨ht.2.trans_lt (hk.2.1.trans_le h₃.1), h₄.2.trans_lt (hk.2.2.trans_le ht.1)⟩⟩

structure IsCrossing (r₁ : ℝ) : Prop where
  inside : r₁ ∈ Ioo crossingBox.lo crossingBox.hi
  eq : P.beta_ext r₁ = T

theorem exists_crossing (hs : Steps) (hc : ClockChecks) (hk : CrossingChecks) :
    ∃ r₁, IsCrossing P r₁ := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := crossing_signs P hs hc hk
  obtain ⟨h₀, hl, hu⟩ := crossing_limits
  have ht := (mem_tBox M.ha0_root).2.trans h₀.le
  have sub : Icc 1 (104 / 100) ⊆ domExt M.a0 := Icc_subset_Icc ht (by norm_num)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 104 / 100)
    ((diffBeta P).continuousOn.mono sub) ⟨h₂, h₁⟩
  have hx' : x ∈ J := ⟨ht.trans hx.1.le, hx.2.le⟩
  have h := crossingBox_bounds.2.1.le
  have hleft : crossingBox.lo ∈ J := ⟨ht.trans hl.le, h.trans hu.le⟩
  have hright : crossingBox.hi ∈ J := ⟨hleft.1.trans h, hu.le⟩
  have ha := initial_anti P hs hc
  exact ⟨x, ⟨⟨(ha.lt_iff_gt hx' hleft).mp (he.trans_lt h₃),
    (ha.lt_iff_gt hright hx').mp (h₄.trans_eq he.symm)⟩, he⟩⟩

variable {P}

theorem IsCrossing.bracket (h : IsCrossing P r₁) :
    r₁ ∈ Ioo (10190416 / 10 ^ 7) (10190425 / 10 ^ 7) :=
  crossingBox_subset (Ioo_subset_Icc_self h.inside)

theorem IsCrossing.domain (h : IsCrossing P r₁) : r₁ ∈ J :=
  ⟨M.hr0_bounds.2.le.trans (le_trans (by norm_num) h.bracket.1.le),
    h.bracket.2.le.trans (by norm_num)⟩

theorem existsUnique_crossing (P : ProfileBounds M) (hs : Steps) (hc : ClockChecks)
    (hk : CrossingChecks) : ∃! r₁, r₁ ∈ J ∧ P.beta_ext r₁ = T := by
  obtain ⟨x, hx⟩ := exists_crossing P hs hc hk
  exact ⟨x, ⟨hx.domain, hx.eq⟩, fun _ hy =>
    (initial_anti P hs hc).injOn hy.1 hx.domain (hy.2.trans hx.eq.symm)⟩

theorem IsCrossing.existsUnique_level (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (ht : t ∈ Icc T (P.beta_ext T)) :
    ∃! r, r ∈ Icc T r₁ ∧ P.beta_ext r = t := by
  have sub : Icc T r₁ ⊆ J := Icc_subset_Icc le_rfl h.domain.2
  have hd : J ⊆ domExt M.a0 := Icc_subset_Icc le_rfl (by norm_num)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' h.domain.1
    ((diffBeta P).continuousOn.mono (sub.trans hd)) ⟨h.eq.le.trans ht.1, ht.2⟩
  exact ⟨x, ⟨hx, he⟩, fun _ hy =>
    (initial_anti P hs hc).injOn (sub hy.1) (sub hx) (hy.2.trans he.symm)⟩

variable {X Y : ExitInterval}

def angleQuery (X : ExitInterval) := X.inter (tBox.hull crossingBox)

def angleD (X : ExitInterval) :=
  if crossingBox.hi < X.lo then tBox else tBox.maxI (query (angleQuery X)).b

private theorem tBox_le_upper : tBox.hi ≤ crossingBox.hi :=
  (crossing_limits.1.trans (crossing_limits.2.1.trans crossingBox_bounds.2.1)).le

theorem angleQuery_hi (X : ExitInterval) : (angleQuery X).hi ≤ (rat 104 100).hi :=
  (min_le_right _ _).trans ((max_le tBox_le_upper le_rfl).trans
    (crossing_limits.2.2.le.trans initial_hi))

theorem mem_angleQuery (hx : r ∈ X.carrier) (ht : T ≤ r) (ho : X.lo ≤ crossingBox.hi) :
    min r crossingBox.hi ∈ (angleQuery X).carrier ∧ T ≤ min r crossingBox.hi := by
  have hT := mem_tBox M.ha0_root
  have hm := le_min ht (hT.2.trans tBox_le_upper)
  have hi := min_le_right r crossingBox.hi
  exact ⟨mem_inter ⟨le_min hx.1 ho, (min_le_left _ _).trans hx.2⟩
    ⟨(min_le_left _ _).trans (hT.1.trans hm), hi.trans (le_max_right _ _)⟩, hm⟩

theorem IsCrossing.frozenD_eq (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (ht : T ≤ r) :
    frozenD P.beta_ext T r₁ r = max T (P.beta_ext (min r crossingBox.hi)) := by
  have ha := initial_anti P hs hc
  rcases le_or_gt r r₁ with hl | hu
  · have hr : r ∈ J := ⟨ht, hl.trans h.domain.2⟩
    rw [frozenD, ite_eq_left hl, min_eq_left (hl.trans h.inside.2.le),
      max_eq_right (h.eq.ge.trans (ha.antitoneOn hr h.domain hl))]
  · have hm := lt_min hu h.inside.2
    have hr : min r crossingBox.hi ∈ J :=
      ⟨h.domain.1.trans hm.le, (min_le_right _ _).trans crossing_limits.2.2.le⟩
    rw [frozenD, ite_eq_right hu.not_ge, max_eq_left ((ha h.domain hr hm).trans_eq h.eq).le]

theorem IsCrossing.mem_angleD (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (ht : T ≤ r) (hx : r ∈ X.carrier) :
    frozenD P.beta_ext T r₁ r ∈ (angleD X).carrier := by
  unfold angleD
  split
  next hsep =>
    have hl := h.inside.2.trans (hsep.trans_le hx.1)
    rw [frozenD, ite_eq_right hl.not_ge]
    exact mem_tBox M.ha0_root
  next hover =>
    obtain ⟨hm, hl⟩ := mem_angleQuery hx ht (le_of_not_gt hover)
    have hb := mem_queryBeta_initial P hs hc (angleQuery_hi X) hm
    rw [max_eq_right hl] at hb
    rw [h.frozenD_eq hs hc ht]
    exact mem_maxI (mem_tBox M.ha0_root) hb

theorem IsCrossing.mem_dStar (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (hr : r ∈ Icc T (π - T)) (hx : r ∈ X.carrier) (ht : t ∈ Y.carrier) :
    min t (frozenD P.beta_ext T r₁ r) ∈ (Y.minI (angleD X)).carrier :=
  mem_minI ht (h.mem_angleD hs hc hr.1 hx)

end ProfileGrid

end

end DelaunayDirect.SignChanges
