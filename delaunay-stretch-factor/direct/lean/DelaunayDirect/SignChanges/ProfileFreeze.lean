import DelaunayDirect.SignChanges.ProfileInward
import DelaunayDirect.SignChanges.MinimizerCover

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitInterval

variable {I J : ExitInterval}

theorem OnGrid.minI (h : I.OnGrid) (k : J.OnGrid) : (I.minI J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  refine ⟨min l a, min u b, ?_⟩
  simp only [ExitInterval.minI, raw, ProfileSearch.grid_strictMono.monotone.map_min]

theorem OnGrid.maxI (h : I.OnGrid) (k : J.OnGrid) : (I.maxI J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  refine ⟨max l a, max u b, ?_⟩
  simp only [ExitInterval.maxI, raw, ProfileSearch.grid_strictMono.monotone.map_max]

theorem OnGrid.neg (h : I.OnGrid) : I.neg.OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  exact ⟨-u, -l, by simp only [ExitInterval.neg, raw, grid_neg]⟩

theorem OnGrid.hiPoint (h : I.OnGrid) : (point I.hi).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  exact ⟨u, u, rfl⟩

theorem OnGrid.midPoint (h : I.OnGrid) : (point I.mid).OnGrid :=
  ⟨units I.mid, units I.mid, by rw [raw, h.mid_eq]; rfl⟩

theorem sn_onGrid (I : ExitInterval) : I.sn.OnGrid := by
  have hp (m : ℤ) : (TrigPoint.scpt TrigPoint.smallsc m).s.OnGrid := by
    have hadd (p q : SinCos) : (p.add q).s.OnGrid :=
      (OnGrid.outward _).add (OnGrid.outward _)
    dsimp only [TrigPoint.scpt]
    split
    · exact (hadd _ _).neg
    · exact hadd _ _
  have hb : (sym 1).OnGrid := ⟨-(2 ^ 44), 2 ^ 44, by norm_num [sym, raw, grid]⟩
  simp only [sn, trig, sc]
  split
  · exact hp _
  · exact ((hp _).add (OnGrid.outward _)).inter hb

end ExitInterval

namespace ProfileGrid

open ProfileRanges

variable {Q V A Φ U : ExitInterval}

theorem endpoint_angle_onGrid (x : ℝ) : (endpoint x).b.OnGrid := by
  have h (i : ℕ) : (anchorAt i).b.OnGrid := by
    simp only [anchorAt, anchor, profile]
    split
    · exact OnGrid.angle _
    · exact ⟨0, 0, by simp [point, raw, grid]⟩
  have he (i : ℕ) : (ev i (knotValue i) (point x)).b.OnGrid :=
    (h i).add (OnGrid.outward _)
  exact (he _).hull (he _)

theorem angleD_onGrid (Q : ExitInterval) : (angleD Q).OnGrid := by
  have ht : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  have hu := (angleQuery_hi Q).trans_lt (show (rat 104 100).hi < (rat 105 100).lo by
    rw [rat_raw _ (by decide), rat_raw _ (by decide)]
    norm_num [raw, grid])
  unfold angleD
  split
  · exact ht
  · apply ht.maxI
    simp only [query, hu, ↓reduceIte]
    exact (endpoint_angle_onGrid _).hull (endpoint_angle_onGrid _)

def dStarBox (Q V : ExitInterval) := V.minI (angleD Q)

structure MiddleGrid (Q : ExitInterval) : Prop where
  grid : Q.OnGrid
  bounds : (tBox.hull fBox).Covers Q

theorem MiddleGrid.initial : MiddleGrid (tBox.hull fBox) :=
  ⟨OnGrid.hull ⟨_, _, tBox_raw⟩ ⟨_, _, fBox_raw⟩, le_rfl, le_rfl⟩

theorem MiddleGrid.halves (h : MiddleGrid Q) (ho : Q.lo ≤ Q.hi) :
    Q.mid ∈ Q.carrier ∧ MiddleGrid (point Q.mid) ∧
      MiddleGrid ⟨Q.lo, Q.mid⟩ ∧ MiddleGrid ⟨Q.mid, Q.hi⟩ := by
  have hm := (mid_spec ho).1
  have hc := h.bounds.subset hm
  refine ⟨hm, ⟨h.grid.midPoint, hc⟩, ⟨?_, h.bounds.1, hc.2⟩, ⟨?_, hc.1, h.bounds.2⟩⟩
  · obtain ⟨l, u, he⟩ := h.grid
    rw [he, mid_raw]
    exact ⟨l, _, rfl⟩
  · obtain ⟨l, u, he⟩ := h.grid
    rw [he, mid_raw]
    exact ⟨_, u, rfl⟩

theorem MiddleGrid.dStar (h : MiddleGrid V) (Q : ExitInterval) :
    MiddleGrid (dStarBox Q V) := by
  have ht : tBox.lo ≤ (angleD Q).lo := by
    unfold angleD
    split
    · exact le_rfl
    · exact le_max_left _ _
  exact ⟨h.grid.minI (angleD_onGrid Q), le_min h.bounds.1 ((min_le_left _ _).trans ht),
    (min_le_left _ _).trans h.bounds.2⟩

theorem MiddleGrid.trig (hq : MiddleGrid Q) (ha : MiddleGrid A) {r d : ℝ}
    (hr : r ∈ Q.carrier) (hd : d ∈ A.carrier) :
    sin d ∈ A.sn.carrier ∧ (Q.add A).trig.Contains (r + d) := by
  have hm := (mid_spec (hd.1.trans hd.2)).1
  have hs := mem_add hr hd
  have hn := (mid_spec (hs.1.trans hs.2)).1
  have hb : ((tBox.hull fBox).add (tBox.hull fBox)).Covers (Q.add A) :=
    ⟨add_le_add hq.bounds.1 ha.bounds.1, add_le_add hq.bounds.2 ha.bounds.2⟩
  refine ⟨ha.grid.mem_sn ((abs_le_mag (ha.bounds.subset hm)).trans ?_) hd,
    (hq.grid.add ha.grid).trig_contains ((abs_le_mag (hb.subset hn)).trans ?_) hs⟩ <;>
    rw [tBox_raw, fBox_raw] <;> norm_num [mag, add, hull, raw, ExitInterval.grid]

variable {M : MatchingRootBounds} {P : ProfileBounds M} {r d r₁ v : ℝ}

local notation "T" => r0_of M.a0
local notation "R" => P.R_zero
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "J" => Icc T F

def rawSecond (P : ProfileBounds M) (d : ℝ) (I : Set ℝ) :=
  derivWithin (derivWithin (rawK C (profileB P) d) J) I

theorem rawK_second {I : Set ℝ} {q : ℝ} (d : ℝ) (hi : I ⊆ J) (hr : r ∈ I)
    (hu : UniqueDiffWithinAt ℝ I r) (hp : HasDerivWithinAt (middleSlope P) q I r) :
    rawSecond P d I r = C * sin (r + d) +
      2 * sin d * derivWithin (derivWithin (profileB P) J) I r := by
  have hj := uniqueDiffOn_Icc ((start_lt_root P).trans (root_bounds P).1)
  have hb : EqOn (derivWithin (profileB P) J) (middleSlope P) I :=
    fun x hx => (dProfileB P (hi hx)).derivWithin (hj x (hi hx))
  have hk : EqOn (derivWithin (rawK C (profileB P) d) J)
      (fun x => -C * cos (x + d) + 2 * sin d * middleSlope P x) I :=
    fun x hx => (rawK_partial C d (dProfileB P (hi hx))).derivWithin (hj x (hi hx))
  rw [(hp.congr_of_mem hb hr).derivWithin hu]
  have hc := ((hasDerivWithinAt_id r I).add_const d).cos.const_mul (-C)
  exact (((hc.add (hp.const_mul (2 * sin d))).congr_of_mem hk hr).congr_deriv
    (by simp [neg_mul])).derivWithin hu

def rawSecondBox (S : ExitInterval) (sc : SinCos) (L : ExitInterval) :=
  (cBox.roundedMul sc.s).add (S.twice.roundedMul L)

theorem mem_rawSecondBox (M : MatchingRootBounds) {S L : ExitInterval} {sc : SinCos} {q : ℝ}
    (hs : sin d ∈ S.carrier) (ht : sc.Contains (r + d)) (hq : q ∈ L.carrier) :
    M.C_circ * sin (r + d) + 2 * sin d * q ∈ (rawSecondBox S sc L).carrier :=
  mem_add (mem_roundedMul (mem_cBox M) ht.1) (mem_roundedMul (mem_twice hs) hq)

structure Freeze where
  x : ExitInterval
  k : ExitInterval
  p : ExitInterval
  q : ExitInterval

def freeze (Q A : ExitInterval) : Freeze :=
  let z := Bmid Q
  let sc := (Q.add A).trig
  let s := A.sn
  ⟨Q.add s, rawKBox A s sc z.v, rawPartialBox s sc z.p, rawSecondBox s sc z.q⟩

structure Freeze.Contains (g : Freeze) (P : ProfileBounds M) (r d : ℝ) : Prop where
  coord : r + sin d ∈ g.x.carrier
  value : rawK C (profileB P) d r ∈ g.k.carrier
  slope : -C * cos (r + d) + 2 * sin d * derivWithin (profileB P) J r ∈ g.p.carrier
  left : r ≤ P.R_zero → rawSecond P d (Icc T P.R_zero) r ∈ g.q.carrier
  right : P.R_zero ≤ r → rawSecond P d (Icc P.R_zero F) r ∈ g.q.carrier

variable (P) in
theorem mem_freeze (hs : Steps) (hq : CurvatureChecks)
    (hg : MiddleGrid Q) (ha : MiddleGrid A) (hr : r ∈ Q.carrier) (hj : r ∈ J)
    (hd : d ∈ A.carrier) : (freeze Q A).Contains P r d := by
  obtain ⟨hsin, ht⟩ := hg.trig ha hr hd
  obtain ⟨hv, hp, hl, hu⟩ := mem_Bmid P hs hq hg.grid hr hj
  have h₁ := start_lt_root P
  have h₂ := (root_bounds P).1
  refine ⟨mem_add hr hsin, mem_rawKBox M hd hsin ht hv, mem_rawPartialBox M hsin ht hp,
    fun h => ?_, fun h => ?_⟩
  · have hm : r ∈ Icc T R := ⟨hj.1, h⟩
    rw [rawK_second d (Icc_subset_Icc le_rfl h₂.le) hm (uniqueDiffOn_Icc h₁ r hm)
      (dMiddleSlope_profile P hm)]
    exact mem_rawSecondBox M hsin ht (hl h)
  · have hm : r ∈ Icc R F := ⟨h, hj.2⟩
    rw [rawK_second d (Icc_subset_Icc h₁.le le_rfl) hm (uniqueDiffOn_Icc h₂ r hm)
      (dMiddleSlope_quadratic P hm)]
    exact mem_rawSecondBox M hsin ht (hu h)

def freezeAt (Q V : ExitInterval) := freeze Q (dStarBox Q V)

local notation "X" => frozenX P.beta_ext T r₁ v

theorem IsCrossing.mem_freezeAt (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (hg : MiddleGrid Q) (ha : MiddleGrid V) (hv : v ∈ V.carrier)
    (hr : r ∈ Q.carrier ∩ J) :
    (freezeAt Q V).Contains P r (min v (frozenD P.beta_ext T r₁ r)) :=
  mem_freeze P hs hq hg (ha.dStar Q) hr.1 hr.2 (h.mem_dStar hs hc hr.2 hr.1 hv)

variable {D : Candidates} {w : FacePoint} {φ u Y : ℝ}
local notation "k'" => derivWithin (D.k v) (D.X v)

def tauBox (W : ExitInterval) := tBox.maxI (point W.hi)
def sigmaBox (W : ExitInterval) := bBox.minI (tBox.maxI (piBox.sub (point W.hi)))

variable {W : ExitInterval}

theorem IsCrossing.tau_bounds (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (hb : D.b = P.beta_ext T) (hg : W.OnGrid) (ht : W.hi ≤ (piBox.sub bBox).lo) :
    W.hi ≤ π - D.b ∧ MiddleGrid (tauBox W) ∧ max T W.hi ∈ (tauBox W).carrier := by
  rw [hb]
  have hu := ht.trans (mem_sub mem_piBox (mem_bBox P hs)).1
  have hf := hu.trans ((sub_le_sub_left (h.cut_lt_start hs hc).le π).trans (mem_fBox M.ha0_root).2)
  have htG : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  exact ⟨hu, ⟨htG.maxI hg.hiPoint, (min_le_left _ _).trans (le_max_left _ _),
      max_le (le_max_left _ _) (hf.trans (le_max_right _ _))⟩,
    mem_maxI (mem_tBox M.ha0_root) (mem_point _)⟩

theorem sigma_bounds (hs : Steps) (ha : StartAngleChecks) (hb : D.b = P.beta_ext T)
    (hg : W.OnGrid) :
    MiddleGrid (sigmaBox W) ∧ D.σ T W.hi ∈ (sigmaBox W).carrier := by
  have hm := mem_bBox P hs
  have ho := hm.1.trans hm.2
  have hl := (ha.subset (left_mem_Icc.mpr ho)).1
  have hu := (ha.subset (right_mem_Icc.mpr ho)).2
  have ht : tBox.lo ≤ bBox.lo := le_trans (by rw [tBox_raw]; norm_num [raw, grid]) hl.le
  have hf : bBox.hi ≤ fBox.hi := hu.le.trans (by rw [fBox_raw]; norm_num [raw, grid])
  have htG : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  have hpG : piBox.OnGrid := ⟨_, _, piBox_raw⟩
  rw [Candidates.σ, hb]
  exact ⟨⟨bBox_onGrid.minI (htG.maxI (hpG.sub hg.hiPoint)),
    (min_le_left _ _).trans (le_min ht (le_max_left _ _)),
    (min_le_left _ _).trans (hf.trans (le_max_right _ _))⟩,
    mem_minI hm (mem_maxI (mem_tBox M.ha0_root) (mem_sub mem_piBox (mem_point _)))⟩

theorem FrozenPrice.mem_freezeAt (hk : FrozenPrice P r₁ v (D.k v))
    (hx : Parametrizes D T v X) (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (ht : T ≤ v) (hg : MiddleGrid Q) (ha : MiddleGrid V)
    (hv : v ∈ V.carrier) (hr : r ∈ Q.carrier ∩ J) :
    let g := freezeAt Q V
    X r ∈ g.x.carrier ∧ D.k v (X r) ∈ g.k.carrier ∧ k' (X r) ∈ g.p.carrier := by
  have hm := h.mem_freezeAt hs hq hc hg ha hv hr
  dsimp only
  rw [hk r hr.2, (hk.inward_slopes hx h hs hc ht).2 r hr.2]
  exact ⟨hm.coord, hm.value, hm.slope⟩

def heightBox (Φ U V : ExitInterval) :=
  (V.cs.roundedMul Φ.cs).add (V.sn.roundedMul U)

def phaseBox (Φ V Z : ExitInterval) := (Φ.add V.sn).sub Z

def tiltedSlopeBox (Φ U V : ExitInterval) (g : Freeze) :=
  g.p.add ((cBox.roundedMul (heightBox Φ U V)).roundedMul (phaseBox Φ V g.x).cs)

theorem mem_heightBox (hφ : Φ.trig.Contains φ) (hu : u ∈ U.carrier) (hv : V.trig.Contains v) :
    cos v * cos φ + sin v * u ∈ (heightBox Φ U V).carrier :=
  mem_add (mem_roundedMul hv.2 hφ.2) (mem_roundedMul hv.1 hu)

theorem phaseBox_onGrid {Z : ExitInterval} (hg : Φ.OnGrid) (hz : Z.OnGrid) (V : ExitInterval) :
    (phaseBox Φ V Z).OnGrid :=
  (hg.add (sn_onGrid V)).sub hz

theorem trigMidpointTest_iff {I : ExitInterval} (hg : I.OnGrid) :
    TrigMidpointTest (units I.mid) ↔ |I.mid| ≤ 8 := by
  have he (m : ℤ) : TrigMidpointTest m ↔ |grid m| ≤ 8 := by
    rw [TrigMidpointTest, ← abs_le, grid, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44), div_le_iff₀ (by positivity), ← Int.cast_abs]
    norm_cast
  rw [he, hg.mid_eq]

structure SlopeInputs (Q Φ V : ExitInterval) : Prop where
  param : MiddleGrid Q
  angle : MiddleGrid V
  orientation : Φ.OnGrid
  bounds : ((point 0).hull piBox).Covers Φ
  phase : TrigMidpointTest (units (phaseBox Φ V (freezeAt Q V).x).mid)

theorem SlopeInputs.trig (hi : SlopeInputs Q Φ V) {z : ℝ}
    (hφ : φ ∈ Φ.carrier) (hv : v ∈ V.carrier) (hz : z ∈ (freezeAt Q V).x.carrier) :
    Φ.trig.Contains φ ∧ V.trig.Contains v ∧
      (phaseBox Φ V (freezeAt Q V).x).trig.Contains (φ + sin v - z) := by
  have hm := abs_le_mag (hi.bounds.subset (mid_spec (hφ.1.trans hφ.2)).1)
  have hn := abs_le_mag (hi.angle.bounds.subset (mid_spec (hv.1.trans hv.2)).1)
  have hp := hi.orientation.trig_contains (hm.trans (by
    rw [piBox_raw]; norm_num [mag, hull, point, raw, grid])) hφ
  have ht := hi.angle.grid.trig_contains (hn.trans (by
    rw [tBox_raw, fBox_raw]; norm_num [mag, hull, raw, grid])) hv
  have hx : (freezeAt Q V).x.OnGrid := hi.param.grid.add (sn_onGrid _)
  have hg := phaseBox_onGrid hi.orientation hx V
  exact ⟨hp, ht, hg.trig_contains ((trigMidpointTest_iff hg).mp hi.phase)
    (mem_sub (mem_add hφ ht.1) hz)⟩

theorem FrozenPrice.mem_tiltedSlopeBox (hk : FrozenPrice P r₁ v (D.k v))
    (hx : Parametrizes D T v X) (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (ht : T ≤ v) (hi : SlopeInputs Q Φ V)
    (hφ : φ ∈ Φ.carrier) (hu : u ∈ U.carrier) (hv : v ∈ V.carrier) (hr : r ∈ Q.carrier ∩ J) :
    tiltedSlope C φ u v (X r) (k' (X r)) ∈ (tiltedSlopeBox Φ U V (freezeAt Q V)).carrier := by
  obtain ⟨hz, _, hp⟩ := hk.mem_freezeAt hx h hs hq hc ht hi.param hi.angle hv hr
  obtain ⟨hp', hv', hθ⟩ := hi.trig hφ hv hz
  exact mem_add hp (mem_roundedMul (mem_roundedMul (mem_cBox M) (mem_heightBox hp' hu hv')) hθ.2)

theorem FrozenPrice.cover_of_slope (hk : FrozenPrice P r₁ v (D.k v))
    (hx : Parametrizes D T v X) (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (ht : T ≤ v) (hi : SlopeInputs Q Φ V)
    (hφ : w.φ ∈ Φ.carrier) (hu : u ∈ U.carrier) (hv : v ∈ V.carrier)
    (test : let s := tiltedSlopeBox Φ U V (freezeAt Q V)
            SlopeTest tBox.hi fBox.lo Q.lo Q.hi s.lo s.hi) :
    MinimizerCover D w T C u Y v X k' Q.lo Q.hi := by
  have bound (a) (ha : a ∈ Q.carrier ∩ J) :=
    hk.mem_tiltedSlopeBox hx h hs hq hc ht hi hφ hu hv ha
  rcases test with ⟨hl, hp⟩ | ⟨hr, hn⟩
  · exact .positive ((mem_tBox M.ha0_root).2.trans_lt hl)
      (fun a ha => hp.trans_le (bound a ha).1)
  · exact .negative (hr.trans_le (mem_fBox M.ha0_root).1)
      (fun a ha => (bound a ha).2.trans_lt hn)

theorem FrozenPrice.mem_center (hk : FrozenPrice P r₁ v (D.k v))
    (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks) (hc : ClockChecks)
    (hg : MiddleGrid Q) (ha : MiddleGrid V) (hv : v ∈ V.carrier) (ho : Q.lo ≤ Q.hi)
    (test : ParameterMidpointTest tBox.hi fBox.lo Q.mid) :
    let m := freezeAt (point Q.mid) V
    Q.mid ∈ Q.carrier ∩ J ∧ X Q.mid ∈ m.x.carrier ∧ D.k v (X Q.mid) ∈ m.k.carrier := by
  have hj : Q.mid ∈ J := ⟨(mem_tBox M.ha0_root).2.trans test.1,
    test.2.trans (mem_fBox M.ha0_root).1⟩
  obtain ⟨hm, hg', _⟩ := hg.halves ho
  have he := h.mem_freezeAt hs hq hc hg' ha hv ⟨mem_point _, hj⟩
  dsimp only
  rw [hk _ hj]
  exact ⟨⟨hm, hj⟩, he.coord, he.value⟩

end ProfileGrid

end

end DelaunayDirect.SignChanges
