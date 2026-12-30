import DelaunayDirect.SignChanges.FaceDerivatives

namespace DelaunayDirect.SignChanges.Corner

open DirectModel Real Set ExitInterval ProfileGrid

noncomputable section

def eps := rat 1 10000
def cA := (fBox.sub eps).hull fBox
def cy := tBox.hull (tBox.add (scale 2 eps))
def cp := (tBox.sub (scale 10 eps)).hull (tBox.add (scale 10 eps))
def cornerTime := (rat 2066 1000).hull (rat 2079 1000)

def box : OuterBox := ⟨cA.lo, cA.hi, cy.lo, cy.hi, cp.lo, cp.hi⟩

theorem mem_eps : cornerEps ∈ eps.carrier := by
  simpa only [cornerEps, eps, Int.cast_one, Nat.cast_ofNat] using mem_rat 1 10000

theorem eps_raw : eps = raw 1759218604 1759218605 := by
  rw [eps, rat_raw _ (by decide)]
  rfl

theorem twice_eps_raw : scale 2 eps = raw 3518437208 3518437210 := by
  norm_num [scale, eps_raw, raw, grid]

theorem ten_eps_raw : scale 10 eps = raw 17592186040 17592186050 := by
  norm_num [scale, eps_raw, raw, grid]

theorem cA_raw : cA = raw 40634105166438 40635864385048 := by
  rw [cA, fBox_raw, eps_raw, sub_raw]
  norm_num [hull, raw, grid]

theorem cy_raw : cy = raw 14631618052676 14635136489889 := by
  rw [cy, tBox_raw, twice_eps_raw, add_raw]
  norm_num [hull, raw, grid]

theorem cp_raw : cp = raw 14614025866626 14649210238729 := by
  rw [cp, tBox_raw, ten_eps_raw, sub_raw, add_raw]
  norm_num [hull, raw, grid]

theorem cornerTime_raw : cornerTime = raw 36345456367763 36574154786341 := by
  rw [cornerTime, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [hull, raw, grid]

theorem cA_grid : MiddleGrid cA := by
  refine ⟨⟨_, _, cA_raw⟩, ?_⟩
  rw [cA_raw, tBox_raw, fBox_raw]
  norm_num [Covers, hull, raw, grid]

theorem cy_grid : MiddleGrid cy := by
  refine ⟨⟨_, _, cy_raw⟩, ?_⟩
  rw [cy_raw, tBox_raw, fBox_raw]
  norm_num [Covers, hull, raw, grid]

theorem cp_grid : AngleGrid cp := by
  refine ⟨⟨_, _, cp_raw⟩, ?_⟩
  rw [cp_raw, piBox_raw]
  norm_num [Covers, hull, point, raw, grid]

theorem cornerTime_grid : MiddleGrid cornerTime := by
  refine ⟨⟨_, _, cornerTime_raw⟩, ?_⟩
  rw [cornerTime_raw, tBox_raw, fBox_raw]
  norm_num [Covers, hull, raw, grid]

theorem box_grid : box.Grid .middle :=
  ⟨cA_grid, cy_grid.grid, cy_grid.bounds, cp_grid⟩

theorem separation : tBox.hi < cA.lo ∧ cy.hi < rBox.lo := by
  rw [tBox_raw, cA_raw, cy_raw, rBox_raw]
  norm_num [raw, grid]

def Guard (m : ExitMode) (A Y Φ I : ExitInterval) : Prop :=
  let Q := I.trimTime A
  m = .middle ∧ (fBox.sub eps).hi ≤ A.lo ∧
    (Φ.sub tBox).absI.hi ≤ (scale 10 eps).lo ∧ Y.hi ≤ (tBox.add (scale 2 eps)).lo ∧
    (rat 2066 1000).hi ≤ Q.lo ∧ Q.hi ≤ (rat 2079 1000).lo

theorem guard_raw (m : ExitMode) (al ah yl yh pl ph l h : ℤ) :
    Guard m (raw al ah) (raw yl yh) (raw pl ph) (raw l h) ↔
      m = .middle ∧ 40634105166444 ≤ al ∧
        max (14631618052679 - pl) (ph - 14631618052676) ≤ 17592186040 ∧
        yh ≤ 14635136489884 ∧ 36345456367764 ≤ l ∧ min h ah ≤ 36574154786340 := by
  rw [Guard, fBox_raw, tBox_raw, ten_eps_raw, twice_eps_raw, eps_raw,
    rat_raw _ (by decide), rat_raw _ (by decide), sub_raw, sub_raw, add_raw]
  simp only [absI, mag, trimTime, raw,
    ← grid_neg, neg_sub, ← ProfileSearch.grid_strictMono.monotone.map_max,
    ← ProfileSearch.grid_strictMono.monotone.map_min, ProfileSearch.grid_strictMono.le_iff_le]
  norm_num

variable {M : MatchingRootBounds} {P : ProfileBounds M} {B : OuterBox}
  {m : ExitMode} {I : ExitInterval} {w : FacePoint} {u A y φ t : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)

theorem guard_iff (hg : B.Grid m) (hi : MiddleGrid I) :
    Guard m B.angles B.exits B.orientations I ↔
      m = .middle ∧ 40634105166444 ≤ units B.angles.lo ∧
        max (14631618052679 - units B.orientations.lo)
          (units B.orientations.hi - 14631618052676) ≤ 17592186040 ∧
        units B.exits.hi ≤ 14635136489884 ∧ 36345456367764 ≤ units I.lo ∧
        min (units I.hi) (units B.angles.hi) ≤ 36574154786340 := by
  obtain ⟨al, ah, ha⟩ := hg.angles.grid
  obtain ⟨yl, yh, hy⟩ := hg.exits
  obtain ⟨pl, ph, hp⟩ := hg.orientations.grid
  obtain ⟨l, h, ht⟩ := hi.grid
  rw [ha, hy, hp, ht, guard_raw]
  simp only [raw, units_grid]

structure Region (M : MatchingRootBounds) (A y φ t : ℝ) : Prop where
  xi : π - r0_of M.a0 - A ∈ Icc 0 cornerEps
  eta : y - r0_of M.a0 ∈ Icc 0 (2 * cornerEps)
  orientation : |φ - r0_of M.a0| ≤ 10 * cornerEps
  time : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000)

theorem lower_time : (2066 / 1000 : ℝ) ∈ (rat 2066 1000).carrier := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using mem_rat 2066 1000

theorem upper_time : (2079 / 1000 : ℝ) ∈ (rat 2079 1000).carrier := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using mem_rat 2079 1000

theorem Guard.region (test : Guard m B.angles B.exits B.orientations I)
    (hw : OuterData M P m w u) (hb : B.Contains w) (ht : t ∈ (I.trimTime B.angles).carrier) :
    Region M w.A w.y w.φ t := by
  obtain ⟨rfl, ha, hp, hy, hl, hu⟩ := test
  have hT := mem_tBox M.ha0_root
  have hF := mem_fBox M.ha0_root
  have hY : w.y ∈ Icc T F := hw.slope.y_mem ⟨(start_lt_root P).le, (root_bounds P).1.le⟩
  have hA := (mem_sub hF mem_eps).2.trans (ha.trans hb.angle.1)
  have he := hb.exit.2.trans (hy.trans (mem_add hT (mem_scale 2 mem_eps)).1)
  have hφ : w.φ ∈ B.orientations.carrier := hb.orientation
  exact ⟨⟨sub_nonneg.mpr hw.angle.2, by linarith only [hA]⟩,
    ⟨sub_nonneg.mpr hY.1, by linarith only [he]⟩,
    (mem_absI (mem_sub hφ hT)).2.trans (hp.trans (mem_scale 10 mem_eps).1),
    lower_time.2.trans (hl.trans ht.1), ht.2.trans (hu.trans upper_time.1)⟩

theorem region_of_time (hw : OuterData M P m w u) (hb : B.Contains w)
    (ht : t ∈ I.carrier) (hle : t ≤ w.A)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → Guard m B.angles B.exits B.orientations I) :
    m = .middle ∧ Region M w.A w.y w.φ t := by
  have hq : t ∈ (I.trimTime B.angles).carrier :=
    mem_trimTime.mpr ⟨ht, hle.trans hb.angle.2⟩
  have h := test (hq.1.trans hq.2)
  exact ⟨h.1, h.region hw hb hq⟩

namespace Region

variable (h : Region M A y φ t)

include h

theorem angles : Icc A F ⊆ cA.carrier ∩ Icc T F := by
  have hf := mem_fBox M.ha0_root
  have hs := hull_covers (mem_sub hf mem_eps) hf
  intro a ha
  have hm : a ∈ cA.carrier :=
    hs (mem_uIcc_of_le (by linarith only [h.xi.2, ha.1]) ha.2)
  exact ⟨hm, (mem_tBox M.ha0_root).2.trans (separation.1.le.trans hm.1), ha.2⟩

theorem exits (P : ProfileBounds M) : Icc T y ⊆ cy.carrier ∩ Ico T P.R_zero := by
  have ht := mem_tBox M.ha0_root
  have hs := hull_covers ht (mem_add ht (mem_scale 2 mem_eps))
  intro z hz
  have hm : z ∈ cy.carrier :=
    hs (mem_uIcc_of_le hz.1 (by linarith only [h.eta.2, hz.2]))
  exact ⟨hm, hz.1, hm.2.trans_lt (separation.2.trans_le (mem_rBox P).1)⟩

theorem mem_cp : φ ∈ cp.carrier := by
  have ht := mem_tBox M.ha0_root
  have he := mem_scale 10 mem_eps
  obtain ⟨hl, hu⟩ := abs_le.mp h.orientation
  exact hull_covers (mem_sub ht he) (mem_add ht he)
    (mem_uIcc_of_le (by linarith only [hl]) (by linarith only [hu]))

theorem mem_time : t ∈ cornerTime.carrier :=
  hull_covers lower_time upper_time (Icc_subset_uIcc h.time)

theorem segment (P : ProfileBounds M) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    SignChanges.coord F (-(F - A)) q ∈ cA.carrier ∩ Icc T F ∧
    SignChanges.coord T (y - T) q ∈ cy.carrier ∩ Ico T P.R_zero ∧
    φ ∈ cp.carrier ∧ t ∈ cornerTime.carrier := by
  have ha := sub_nonneg.mp h.xi.1
  have hy := sub_nonneg.mp h.eta.1
  rw [neg_sub]
  exact ⟨h.angles (coord_mapsTo (convex_Icc _ _) (right_mem_Icc.mpr ha)
    (left_mem_Icc.mpr ha) hq), h.exits P (coord_mapsTo (convex_Icc _ _)
      (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hq), h.mem_cp, h.mem_time⟩

end Region

variable {f : ℝ → ℝ} {J J₀ : ExitInterval}

theorem Region.exit_bounds (h : Region M A y φ t) (hf : IsExitInverse T f)
    (run : GridInverse cA J) (atCut : GridInverse tBox J₀) :
    (exitRanges cA J J₀).Bounds M f :=
  ProfileGrid.exit_bounds hf cA_grid run atCut
    ⟨F, h.angles (right_mem_Icc.mpr (sub_nonneg.mp h.xi.1))⟩

theorem Region.mem_jp (h : Region M A y φ t) (hf : IsExitInverse T f)
    (run : GridInverse cA J) (atCut : GridInverse tBox J₀) {z : ℝ} (hz : z ∈ Icc A F) :
    exitJ' z (f z) (exitJ z (f z)) ∈ (State.jp (exitRanges cA J J₀)).carrier := by
  have hx := h.exit_bounds hf run atCut
  exact State.mem_jp (hx.fields z (h.angles hz)) hx.divisor

theorem Region.partials {a b : ℝ} {S : ExitSegment a b}
    (h : Region M (S.A 1) (S.y 1) φ t) (ha : S.A₀ = F) (hy : S.y₀ = T)
    (hf : IsExitInverse T f) (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ht : t ∈ I.carrier)
    (he : ∀ q ∈ Icc (0 : ℝ) 1, f (S.A q) = S.f q)
    (hm : ∀ q ∈ Icc (0 : ℝ) 1, ModeSlope M.C_circ T P.R_zero F P.V_ext
      .middle (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    ∀ q ∈ Icc (0 : ℝ) 1, (box.face .middle J J₀ I).PartialBounds S M.C_circ t φ q := by
  have hx := h.exit_bounds hf run atCut
  intro q hq
  obtain ⟨hA, hY, hp, _⟩ := h.segment P hq
  have ea : SignChanges.coord F (-(F - S.A 1)) q = S.A q := by
    simp [ExitSegment.A, SignChanges.coord, ha]
  have ey : SignChanges.coord T (S.y 1 - T) q = S.y q := by
    simp [ExitSegment.y, SignChanges.coord, hy]
  rw [ea] at hA
  rw [ey] at hY
  exact Face.mem_partials hx cA_grid hs hc cy_grid.grid cy_grid.bounds cp_grid hi
    hA (he q hq) hY.1 hp ht (hm q hq)

end

end DelaunayDirect.SignChanges.Corner
