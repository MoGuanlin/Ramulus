import DelaunayDirect.SignChanges.FaceDerivatives
import DelaunayDirect.SignChanges.StateCenter

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitInterval

open scoped Classical

variable {H Hm Eym : ExitInterval} {v : ℝ}

theorem separated_hundred_raw (l h : ℤ) :
    (raw l h).Separated 100 ↔ 175921860445 < l ∨ h < -175921860445 := by
  rw [Separated, rat_raw _ (by decide), rat_raw _ (by decide)]
  simp only [raw, ProfileSearch.grid_strictMono.lt_iff_lt]
  norm_num

def TimeDivisor (H Hm : ExitInterval) : Prop := H.Separated 100 → Hm.mid ≠ 0

theorem timeDivisor_raw (l h a b : ℤ) :
    (raw l h).TimeDivisor (raw a b) ↔
      (175921860445 < l ∨ h < -175921860445 → a + (b - a) / 2 ≠ 0) := by
  rw [TimeDivisor, separated_hundred_raw, mid_raw]
  rw [← show grid 0 = 0 by norm_num [grid], ProfileSearch.grid_strictMono.injective.ne_iff]

theorem OnGrid.timeDivisor_iff (h : H.OnGrid) (hm : Hm.OnGrid) :
    H.TimeDivisor Hm ↔
      (175921860445 < units H.lo ∨ units H.hi < -175921860445 → units Hm.mid ≠ 0) := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := hm
  rw [timeDivisor_raw, mid_raw]
  simp only [raw, units_grid]

def timeMultiplier (H Hm Eym : ExitInterval) :=
  if H.Separated 100 then Eym.roundedDiv (point Hm.mid) else point 0

theorem timeMultiplier_grid (H Hm Eym : ExitInterval) : (H.timeMultiplier Hm Eym).OnGrid := by
  unfold timeMultiplier
  split
  · exact roundedDiv_grid _ _
  · exact ⟨0, 0, by norm_num [point, raw, grid]⟩

theorem timeMultiplier_zero (h : ¬ H.Separated 100) (Hm Eym : ExitInterval) :
    H.TimeDivisor Hm ∧ H.timeMultiplier Hm Eym = point 0 := by
  simp only [TimeDivisor, timeMultiplier, h, false_implies, ↓reduceIte, and_self]

def pointQuotient (l h m : ℤ) :=
  raw (l * 2 ^ 44 / m) (-(-(h * 2 ^ 44) / m))

theorem roundedDivPos_point_raw (l h : ℤ) {m : ℤ} (hm : 0 < m) :
    (raw l h).roundedDivPos (point (grid m)) = pointQuotient l h m := by
  have hd (z : ℤ) : down (grid z / grid m) = grid (z * 2 ^ 44 / m) := by
    rw [← down_grid_div _ _ hm]
    have hn : (2 : ℝ) ^ 44 ≠ 0 := by positivity
    simp only [grid, div_div_div_cancel_right₀ hn, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, mul_div_cancel_right₀ _ hn]
  simp only [roundedDivPos, divPos, point, ite_self]
  dsimp only [raw, outward, pointQuotient]
  rw [hd, ← neg_div, ← grid_neg, hd, neg_mul, grid_neg]

theorem timeMultiplier_raw (l h a b x y : ℤ) (safe : (raw l h).TimeDivisor (raw a b)) :
    (raw l h).timeMultiplier (raw a b) (raw x y) =
      let m := a + (b - a) / 2
      if 175921860445 < l ∨ h < -175921860445 then
        if m < 0 then pointQuotient (-y) (-x) (-m) else pointQuotient x y m
      else raw 0 0 := by
  let m := a + (b - a) / 2
  have hn : (point (grid m)).hi < 0 ↔ m < 0 := by
    change grid m < 0 ↔ _
    rw [← show grid 0 = 0 by norm_num [grid], ProfileSearch.grid_strictMono.lt_iff_lt]
  dsimp only
  by_cases hg : (raw l h).Separated 100
  · have hguard := (separated_hundred_raw l h).mp hg
    have hm : m ≠ 0 := (timeDivisor_raw l h a b).mp safe hguard
    rw [timeMultiplier, ite_eq_left hg, ite_eq_left hguard, mid_raw, roundedDiv]
    by_cases hneg : m < 0
    · have hx : (raw x y).neg = raw (-y) (-x) := by simp only [raw, neg, grid_neg]
      have hd : (point (grid m)).neg = point (grid (-m)) := by simp only [point, neg, grid_neg]
      rw [ite_eq_left (hn.mpr hneg), ite_eq_left hneg, hx, hd,
        roundedDivPos_point_raw _ _ (neg_pos.mpr hneg)]
    · rw [ite_eq_right (mt hn.mp hneg), ite_eq_right hneg]
      exact roundedDivPos_point_raw _ _ (lt_of_le_of_ne (not_lt.mp hneg) hm.symm)
  · rw [(timeMultiplier_zero hg _ _).2, ite_eq_right (mt (separated_hundred_raw l h).mpr hg)]
    norm_num [point, raw, grid]

theorem mem_timeMultiplier (safe : H.TimeDivisor Hm) (hv : v ∈ Eym.carrier) :
    (if H.Separated 100 then v / Hm.mid else 0) ∈ (H.timeMultiplier Hm Eym).carrier := by
  unfold timeMultiplier
  split
  next h => exact mem_roundedDiv hv (mem_point _) (fun hz => safe h (le_antisymm hz.1 hz.2))
  next => exact mem_point _

theorem mid_mem_timeMultiplier (safe : H.TimeDivisor Hm) (hv : v ∈ Eym.carrier) :
    (H.timeMultiplier Hm Eym).mid ∈ (H.timeMultiplier Hm Eym).carrier := by
  have h := mem_timeMultiplier safe hv
  exact (mid_spec (h.1.trans h.2)).1

end ExitInterval

namespace ProfileGrid.Face

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul

variable (e ec : Face)

def hPartials := State.partials e.x e.y e.φ e.g

def multiplier := e.hPartials.Hy.timeMultiplier ec.hPartials.Hy ec.Ey

def centered :=
  let L := e.multiplier ec
  let z := e.hPartials
  ec.E -ᵢ L *ᵢ ec.state.H +ᵢ (e.EA -ᵢ L *ᵢ z.HA) *ᵢ e.x.A.deviation +ᵢ
    (e.Ey -ᵢ L *ᵢ z.Hy) *ᵢ e.y.deviation +ᵢ (e.Ep -ᵢ L *ᵢ z.Hp) *ᵢ e.φ.deviation +ᵢ
    e.Et *ᵢ e.time.deviation

theorem centered_grid : (e.centered ec).OnGrid :=
  ((((ec.E_grid.sub (OnGrid.outward _)).add (OnGrid.outward _)).add
    (OnGrid.outward _)).add (OnGrid.outward _)).add (OnGrid.outward _)

def CenterTest : Prop :=
  e.hPartials.Hy.TimeDivisor ec.hPartials.Hy ∧ 0 < (e.centered ec).lo

theorem centerTest_iff :
    e.CenterTest ec ↔
      ((175921860445 < units e.hPartials.Hy.lo ∨ units e.hPartials.Hy.hi < -175921860445 →
        units ec.hPartials.Hy.mid ≠ 0) ∧ 0 < units (e.centered ec).lo) := by
  have h : e.hPartials.Hy.OnGrid := State.hy_grid _ _ _ _
  have hm : ec.hPartials.Hy.OnGrid := State.hy_grid _ _ _ _
  rw [CenterTest, h.timeDivisor_iff hm, (e.centered_grid ec).pos_iff]

variable {e ec} {a b c φ₀ t₀ p d q L : ℝ} {S : ExitSegment a b}

theorem mem_centered
    (hm : ec.PartialBounds S c (SignChanges.coord t₀ d 0) (SignChanges.coord φ₀ p 0) 0)
    (h : e.PartialBounds S c (SignChanges.coord t₀ d q) (SignChanges.coord φ₀ p q) q)
    (hl : L ∈ (e.multiplier ec).carrier)
    (ha : a ∈ e.x.A.deviation.carrier) (hy : b ∈ e.y.deviation.carrier)
    (hp : p ∈ e.φ.deviation.carrier) (ht : d ∈ e.time.deviation.carrier) :
    S.timeForm c L φ₀ t₀ p d q ∈ (e.centered ec).carrier := by
  have h₀ := mem_sub hm.values.mem_E (mem_roundedMul hl hm.values.state.residual)
  have hA := mem_roundedMul (mem_sub h.angle (mem_roundedMul hl h.state.angle)) ha
  have hY := mem_roundedMul (mem_sub h.exit (mem_roundedMul hl h.state.exit)) hy
  have hφ := mem_roundedMul (mem_sub h.orientation (mem_roundedMul hl h.state.orientation)) hp
  exact mem_add (mem_add (mem_add (mem_add h₀ hA) hY) hφ) (mem_roundedMul h.time ht)

theorem CenterTest.positive (test : e.CenterTest ec)
    (hm : ec.PartialBounds S c (SignChanges.coord t₀ d 0) (SignChanges.coord φ₀ p 0) 0)
    (h : ∀ q ∈ Icc (0 : ℝ) 1,
      e.PartialBounds S c (SignChanges.coord t₀ d q) (SignChanges.coord φ₀ p q) q)
    (ha : a ∈ e.x.A.deviation.carrier) (hy : b ∈ e.y.deviation.carrier)
    (hp : p ∈ e.φ.deviation.carrier) (ht : d ∈ e.time.deviation.carrier) :
    ∀ q ∈ Icc (0 : ℝ) 1, 0 < S.timeForm c (e.multiplier ec).mid φ₀ t₀ p d q := by
  have hl := mid_mem_timeMultiplier test.1 hm.exit
  intro q hq
  exact test.2.trans_le (mem_centered hm (h q hq) hl ha hy hp ht).1

end ProfileGrid.Face

open ProfileGrid

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {D : Candidates} {m : ExitMode} {B : OuterBox} {w : FacePoint} {u t l r : ℝ}
  {J Jm J₀ I : ExitInterval} {W : Set ℝ}

local notation "T" => r0_of M.a0

def OuterBox.CenteredTime (B : OuterBox) (m : ExitMode) (J Jm J₀ I : ExitInterval) : Prop :=
  (B.face m J J₀ I).CenterTest (B.midFace m Jm J₀ I)

theorem TimeTest.centered_grid (hw : OuterData M P m w u) (hb : B.Contains w)
    (hf : IsExitInverse T f) (hg : B.Grid m) (mid : B.SmoothMidpoints m)
    (run : GridInverse B.angles J) (center : GridInverse (point B.angles.mid) Jm)
    (atCut : GridInverse tBox J₀) (hs : Steps) (hc : CurvatureChecks)
    (hi : MiddleGrid I) (ht : t ∈ I.carrier) (test : B.CenteredTime m J Jm J₀ I) :
    TimeTest M P D w t := by
  cases hw.center_segment hf mid with
  | @segment a b S p ha hy he hm hd =>
    let d := t - I.mid
    have heq : coord I.mid d 1 = t := by simp [coord, d]
    have ht₁ : coord I.mid d 1 ∈ I.carrier := heq.symm ▸ ht
    have hp₁ : coord B.orientations.mid p 1 ∈ B.orientations.carrier := hb.orientation
    obtain ⟨h₀, h⟩ := B.face_partials hf hg mid run center atCut hs hc hi ha hy hw.angle hb
      ht₁ he hm
    have hpos := Face.CenterTest.positive test h₀ h (mem_speed ha hb.angle)
      (mem_speed hy hb.exit) (mem_speed rfl hp₁) (mem_speed rfl ht₁)
    rw [← heq]
    exact .centered S _ B.orientations.mid I.mid p d hd
      (fun q hq => hpos q (Ioo_subset_Icc_self hq))

theorem TimeLeaf.centered_grid (hw : OuterData M P m w u) (hb : B.Contains w)
    (hf : IsExitInverse T f) (hg : B.Grid m) (mid : B.SmoothMidpoints m)
    (run : GridInverse B.angles J) (center : GridInverse (point B.angles.mid) Jm)
    (atCut : GridInverse tBox J₀) (hs : Steps) (hc : CurvatureChecks)
    (hi : MiddleGrid I) (hbox : Icc l r ⊆ I.carrier) (test : B.CenteredTime m J Jm J₀ I) :
    TimeLeaf M P D w u l r :=
  .sign fun _ ht _ =>
    .centered_grid hw hb hf hg mid run center atCut hs hc hi (hbox ht) test

theorem TimeCover.centered_grid (hf : IsExitInverse T f) (hg : B.Grid m)
    (mid : B.SmoothMidpoints m) (run : GridInverse B.angles J)
    (center : GridInverse (point B.angles.mid) Jm) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ho : I.lo ≤ I.hi)
    (hl : I.lo ≤ l) (hr : r ≤ I.hi)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → B.CenteredTime m J Jm J₀ Q) :
    TimeCover B.Ahi (fun i j => ∀ x u, OuterData M P m x u → B.Contains x →
      u ∈ W → TimeLeaf M P D x u i j) l r := by
  by_cases above : B.Ahi < I.lo
  · exact .above (above.trans_le hl)
  have htest := test ((trimTime_ordered ho).mpr above)
  exact .leaf fun _ _ hw hb _ => TimeLeaf.centered_grid hw hb hf hg mid run center atCut hs hc
    (hi.trimTime hg.angles.grid) (Icc_subset_Icc hl (min_le_min hr le_rfl)) htest

theorem OuterCover.centered_grid (hf : IsExitInverse T f) (hg : B.Grid m)
    (mid : B.SmoothMidpoints m) (run : GridInverse B.angles J)
    (center : GridInverse (point B.angles.mid) Jm) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (ho : B.Alo ≤ B.Ahi)
    (test : B.CenteredTime m J Jm J₀ (B.angles.initialTime.trimTime B.angles)) :
    OuterCover M P D m B W := by
  have ht : T ∈ B.angles.initialTime.carrier :=
    hull_covers (mem_tBox M.ha0_root) (mem_point B.Ahi) left_mem_uIcc
  exact .time (TimeCover.centered_grid hf hg mid run center atCut hs hc (hg.angles.initialTime ho)
    (ht.1.trans ht.2) ht.1 (le_max_right _ _) (fun _ => test))

end

end DelaunayDirect.SignChanges
