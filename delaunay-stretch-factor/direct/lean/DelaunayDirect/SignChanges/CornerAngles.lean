import DelaunayDirect.SignChanges.CornerGerm
import DelaunayDirect.SignChanges.CornerTrig

namespace DelaunayDirect.SignChanges.Corner

open DirectModel Real Set ExitInterval ProfileGrid TrigPoint

noncomputable section

def sig := bBox.minI (piBox.sub cornerTime)
def cotA := cA.cs.roundedDivPos (physicalS cA)
def cotBox (I : ExitInterval) := I.cs.roundedDivPos I.sn

def dyadic (l h : ℤ) := raw (l * 2 ^ 34) (h * 2 ^ 34)

def Ranges (I : ExitInterval) (a b c d : ℤ) :=
  (dyadic a b).Covers I.sn ∧ (dyadic c d).Covers I.cs

theorem ranges {l h : ℤ} (j a b c d : ℤ)
    (hm : let m := midIndex l h
          l ≤ h ∧ 0 ≤ m ∧ m ≤ 8 * 2 ^ 44 ∧ TrigPoint.index m = j ∧ h - m ≤ 2 ^ 36)
    (hk : let p := Band.lookup j
          a * 2 ^ 34 ≤ p.1.l ∧ p.1.h ≤ b * 2 ^ 34 ∧ c * 2 ^ 34 ≤ p.2.l ∧ p.2.h ≤ d * 2 ^ 34) :
    Ranges (raw l h) a b c d := by
  obtain ⟨ho, hl, hu, he, hr⟩ := hm
  have hg : (raw l h).OnGrid := ⟨_, _, rfl⟩
  have hm : units (raw l h).mid = midIndex l h := by rw [mid_raw, units_grid]; rfl
  have hw : (raw l h).hi - (raw l h).mid ≤ 1 / 256 := by
    rw [mid_raw, raw, ← grid_sub]
    exact (ProfileSearch.grid_strictMono.monotone hr).trans (by norm_num [grid])
  obtain ⟨hs, hc⟩ := Band.covers hg (ProfileSearch.grid_strictMono.monotone ho)
    (by rw [hm]; exact ⟨hl, hu⟩) ((congrArg TrigPoint.index hm).trans he) hw
  obtain ⟨al, ah, cl, ch⟩ := hk
  have mono := ProfileSearch.grid_strictMono.monotone
  exact ⟨⟨(mono al).trans hs.1, hs.2.trans (mono ah)⟩,
    (mono cl).trans hc.1, hc.2.trans (mono ch)⟩

set_option maxRecDepth 4096 in
theorem fixed_ranges : Ranges cA 748 762 (-699) (-684) ∧ Ranges cp 747 762 685 700 := by
  rw [cA_raw, cp_raw]
  exact ⟨ranges 296 _ _ _ _ (by decide) (by decide), ranges 106 _ _ _ _ (by decide) (by decide)⟩

theorem sig_raw {l h : ℤ} (ha : StartAngleChecks) (hb : bBox = raw l h) :
    18809565318690 < l ∧ h < 18811324537294 ∧ sig = raw 18693327651381 h := by
  rw [StartAngleChecks, hb] at ha
  change grid 18809565318690 < grid l ∧ grid h < grid 18811324537294 at ha
  simp only [ProfileSearch.grid_strictMono.lt_iff_lt] at ha
  refine ⟨ha.1, ha.2, ?_⟩
  rw [sig, hb, piBox_raw, cornerTime_raw, sub_raw]
  simp only [minI, raw, ← ProfileSearch.grid_strictMono.monotone.map_min]
  rw [min_eq_right (by omega), min_eq_left (by omega)]
  rfl

set_option maxRecDepth 4096 in
theorem reflected_ranges (ha : StartAngleChecks) (ho : bBox.lo ≤ bBox.hi) :
    Ranges bBox 888 905 483 506 ∧ Ranges sig 888 905 483 506 := by
  obtain ⟨l, h, hb⟩ := bBox_onGrid
  obtain ⟨hl, hh, he⟩ := sig_raw ha hb
  rw [hb, he]
  rw [hb] at ho
  have := ProfileSearch.grid_strictMono.le_iff_le.mp ho
  constructor
  · refine ranges 137 _ _ _ _ ?_ (by decide)
    norm_num [TrigPoint.index, midIndex, TrigPoint.step]; omega
  · refine ranges 136 _ _ _ _ ?_ (by decide)
    norm_num [TrigPoint.index, midIndex, TrigPoint.step]; omega

theorem quotient {X Y U V : ExitInterval} {x y : ℝ} (hu : U.Covers X) (hv : V.Covers Y)
    (hp : 0 < V.lo) (hx : x ∈ X.carrier) (hy : y ∈ Y.carrier) :
    0 < Y.lo ∧ x / y ∈ (X.roundedDivPos Y).carrier ∧
      (U.roundedDivPos V).Covers (X.roundedDivPos Y) := by
  have h := hp.trans_le hv.1
  have den (p : Prop) [Decidable p] : (if p then Y.hi else Y.lo) ∈ V.carrier := by
    apply hv.subset
    split
    · exact right_mem_Icc.mpr (hy.1.trans hy.2)
    · exact left_mem_Icc.mpr (hy.1.trans hy.2)
  have lo := mem_divPos (hu.subset (left_mem_Icc.mpr (hx.1.trans hx.2))) (den (0 ≤ X.lo)) hp
  have hi := mem_divPos (hu.subset (right_mem_Icc.mpr (hx.1.trans hx.2))) (den (X.hi ≤ 0)) hp
  exact ⟨h, mem_roundedDivPos hx hy h, down_mono lo.1, neg_le_neg (down_mono (neg_le_neg hi.2))⟩

def AngleChecks (I : ExitInterval) : Prop :=
  0 < I.sn.lo ∧ (cotA.add (cotBox I)).hi < (rat (-3) 10).lo ∧
    (rat 7 10).hi < cp.sn.lo ∧ cotA.absI.hi < 1

variable {M : MatchingRootBounds} {P : ProfileBounds M} {D : Candidates}
  {A y φ t v r₁ : ℝ} {I J J₀ : ExitInterval} {f : ℝ → ℝ} {w : FacePoint} {u : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

theorem Region.check_angle (h : Region M A y φ t) (hi : Ranges I 888 905 483 506)
    (hv : I.trig.Contains v) :
    AngleChecks I ∧ CornerAngles (cos A / sin A) (cos v / sin v) (sin φ) := by
  have ha := h.angles (left_mem_Icc.mpr (sub_nonneg.mp h.xi.1))
  have ht := (AngleGrid.of_mode (m := .middle) cA_grid.grid cA_grid.bounds).trig ha.1
  have hs : (dyadic 748 762).Covers (physicalS cA) :=
    ⟨fixed_ranges.1.1.1.trans (le_max_left _ _), (min_le_left _ _).trans fixed_ranges.1.1.2⟩
  obtain ⟨_, hA, hU⟩ := quotient fixed_ranges.1.2 hs (by norm_num [dyadic, raw, grid]) ht.2
    (mem_physicalS (A := cA) ht.1 ha.2)
  obtain ⟨hp, hV, hW⟩ := quotient hi.2 hi.1 (by norm_num [dyadic, raw, grid]) hv.2 hv.1
  have test : AngleChecks I := by
    refine ⟨hp, lt_of_le_of_lt (add_le_add hU.2 hW.2) ?_,
      lt_of_lt_of_le ?_ fixed_ranges.2.1.1, max_lt (lt_of_le_of_lt (neg_le_neg hU.1) ?_)
        (lt_of_le_of_lt hU.2 ?_)⟩ <;>
      norm_num [roundedDivPos, divPos, rat, dyadic, raw, point, outward, down, grid]
  have hn : (-3 : ℝ) / 10 ∈ (rat (-3) 10).carrier := by simpa using mem_rat (-3) 10
  have hl : (7 : ℝ) / 10 ∈ (rat 7 10).carrier := by simpa using mem_rat 7 10
  exact ⟨test, (mem_add hA hV).2.trans_lt (test.2.1.trans_le hn.1),
    hl.2.trans_lt (test.2.2.1.trans_le (cp_grid.trig h.mem_cp).1.1),
    (mem_absI hA).2.trans_lt test.2.2.2⟩

theorem mem_sig (hb : v ∈ bBox.carrier) (ht : t ∈ cornerTime.carrier) :
    min v (π - t) ∈ sig.carrier :=
  mem_minI hb (mem_sub mem_piBox ht)

theorem Region.angles_checked (h : Region M A y φ t) (hs : Steps) (ha : StartAngleChecks)
    (hb : D.b = P.beta_ext T) :
    let σ := min D.b (π - t)
    (AngleChecks bBox ∧ CornerAngles (cos A / sin A) (cos D.b / sin D.b) (sin φ)) ∧
    (AngleChecks sig ∧ CornerAngles (cos A / sin A) (cos σ / sin σ) (sin φ)) := by
  have hm : D.b ∈ bBox.carrier := hb.symm ▸ mem_bBox P hs
  have ho := hm.1.trans hm.2
  have hx := mem_sig hm h.mem_time
  have hg : sig.OnGrid := bBox_onGrid.minI (OnGrid.sub ⟨_, _, piBox_raw⟩ cornerTime_grid.grid)
  have hl : 0 ≤ sig.lo := le_min
    (le_trans (by norm_num) (ha.subset (left_mem_Icc.mpr ho)).1.le)
    (by rw [piBox_raw, cornerTime_raw]; norm_num [sub, raw, grid])
  have hu : sig.hi ≤ 2 := (min_le_left _ _).trans
    ((ha.subset (right_mem_Icc.mpr ho)).2.le.trans (by norm_num))
  have hmid := (mid_spec (hx.1.trans hx.2)).1
  have hσ : |sig.mid| ≤ 8 := by
    rw [abs_of_nonneg (hl.trans hmid.1)]
    exact hmid.2.trans (hu.trans (by norm_num))
  obtain ⟨h₁, h₂⟩ := reflected_ranges ha ho
  exact ⟨h.check_angle h₁ (bBox_onGrid.trig_contains (ha.mid_bounds ho).1 hm),
    h.check_angle h₂ (hg.trig_contains hσ hx)⟩

theorem reflected_endpoint (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hv : v ≤ D.b)
    (hx : D.X v = Icc (T + sin (min v D.b)) (F + sin T))
    (hk : FrozenPrice P r₁ v (D.k v)) :
    T + sin v ∈ D.X v ∧ D.k v (T + sin v) =
      P_pi2 - v + sin v - C * sin (T + v) + 2 * sin v * (C * cos T - 1) := by
  have ht := (start_lt_root P).le
  have hT := left_mem_Icc.mpr (ht.trans (root_bounds P).1.le)
  constructor
  · rw [hx, min_eq_left hv]
    apply left_mem_Icc.mpr
    rw [sin_cut M]
    linarith only [M.hr0_bounds.2, M.ha0_root.1, pi_gt_three, sin_le_one v]
  · simpa only [frozenX, frozenD, hr, ↓reduceIte, min_eq_left (hv.trans_eq hb), rawK,
      profileB_profile P (left_mem_Icc.mpr ht), P.hV_ext_reg.1] using hk T hT

theorem Region.sigma_mem (h : Region M A y φ t) (hs : Steps) (ha : StartAngleChecks)
    (hb : D.b = P.beta_ext T) : min D.b (π - t) ∈ Icc T D.b := by
  have h₁ := (ha.subset (mem_bBox P hs)).1
  rw [hb]
  exact ⟨le_min (by linarith only [M.hr0_bounds.2, h₁])
    (by linarith only [M.hr0_bounds.2, h.time.2, pi_gt_three]), min_le_left _ _⟩

theorem Region.timeTest_of_frozen (h : Region M w.A w.y w.φ t) (hw : OuterData M P .middle w u)
    (hf : IsExitInverse T f) (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ht : t ∈ I.carrier)
    (test : CornerJ (State.jp (exitRanges cA J J₀)).hi) (ha : StartAngleChecks)
    (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hG : D.G T = profileG P T)
    (price : let σ := min D.b (π - t)
             σ ∈ Icc T D.b → D.X σ = Icc (T + sin (min σ D.b)) (F + sin T) ∧
               FrozenPrice P r₁ σ (D.k σ))
    (check : let e := box.face .middle J J₀ I
             ∀ c ∈ cBox.carrier, ∀ s ∈ e.state.φ.s.carrier, ∀ z ∈ e.Z0.carrier,
             ∀ a ∈ (State.DA e.x e.g).carrier, ∀ b ∈ (State.Dy e.x e.g).carrier,
             ∀ d ∈ e.E0A.carrier, ∀ v ∈ e.E0y.carrier, CornerSlopes c s z a b d v) :
    TimeTest M P D w t := by
  have hσ := h.sigma_mem hs ha hb
  obtain ⟨hx, hk⟩ := price hσ
  obtain ⟨hz, hv⟩ := reflected_endpoint hr hb hσ.2 hx hk
  exact h.timeTest_of_slice hw hf run atCut hs hc hi ht test rfl
    (h.angles_checked hs ha hb).2.2 (hG.trans (profileG_T P)) hz hv check

end

end DelaunayDirect.SignChanges.Corner
