import DelaunayDirect.SignChanges.ActivityState
import DelaunayDirect.SignChanges.OuterInterval

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitInterval

variable {I J : ExitInterval} {x y : ℝ}

def Overlaps (I J : ExitInterval) : Prop := J.lo ≤ I.hi ∧ I.lo ≤ J.hi

theorem disjoint_of_not_overlaps (h : ¬ I.Overlaps J) : Disjoint I.carrier J.carrier :=
  disjoint_left.mpr fun _ hi hj => h ⟨hj.1.trans hi.2, hi.1.trans hj.2⟩

def Separated (I : ExitInterval) (d : ℕ) : Prop :=
  (rat 1 d).hi < I.lo ∨ I.hi < (rat (-1) d).lo

theorem Separated.zero_notMem {d : ℕ} (h : I.Separated d) : 0 ∉ I.carrier := by
  intro hz
  rcases h with hp | hn
  · exact hp.not_ge (hz.1.trans ((show 0 ≤ (↑(1 : ℤ) : ℝ) / d by positivity).trans
      (mem_rat 1 d).2))
  · exact hn.not_ge ((mem_rat (-1) d).1.trans
      ((div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)).trans hz.2))

def roundedDiv (I J : ExitInterval) :=
  if J.hi < 0 then I.neg.roundedDivPos J.neg else I.roundedDivPos J

theorem mem_roundedDiv (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) (hn : 0 ∉ J.carrier) :
    x / y ∈ (I.roundedDiv J).carrier := by
  unfold roundedDiv
  split
  next h =>
    rw [← neg_div_neg_eq x y]
    exact mem_roundedDivPos (mem_neg hx) (mem_neg hy) (neg_pos.mpr h)
  next h =>
    exact mem_roundedDivPos hx hy (lt_of_not_ge fun hl => hn ⟨hl, le_of_not_gt h⟩)

theorem cs_onGrid (I : ExitInterval) : I.cs.OnGrid := by
  have hp (m : ℤ) : (TrigPoint.scpt TrigPoint.smallsc m).c.OnGrid := by
    have hadd (p q : SinCos) : (p.add q).c.OnGrid :=
      (OnGrid.outward _).sub (OnGrid.outward _)
    dsimp only [TrigPoint.scpt]
    split <;> exact hadd _ _
  have hb : (sym 1).OnGrid := ⟨-(2 ^ 44), 2 ^ 44, by norm_num [sym, raw, grid]⟩
  simp only [cs, trig, sc]
  split
  · exact hp _
  · exact ((hp _).add (OnGrid.outward _)).inter hb

end ExitInterval

namespace ProfileGrid.State

open scoped Classical

def HeightGuard (ct : ExitInterval) : Prop :=
  grid (2 ^ 44 / 100) ≤ ct.mag ∧ ct.Separated 200

theorem heightGuard_raw (l h : ℤ) :
    HeightGuard (raw l h) ↔
      175921860444 ≤ max (-l) h ∧ (87960930223 < l ∨ h < -87960930223) := by
  rw [HeightGuard, Separated, rat_raw _ (by decide), rat_raw _ (by decide)]
  simp only [mag, raw, ← grid_neg, ← ProfileSearch.grid_strictMono.monotone.map_max,
    ProfileSearch.grid_strictMono.le_iff_le, ProfileSearch.grid_strictMono.lt_iff_lt]
  norm_num

theorem heightGuard_input (x : Exit) (Y Φ : ExitInterval) (j : Jet) :
    let ct := (input x Y Φ j).θ.c
    HeightGuard ct ↔
      2 ^ 44 / 100 ≤ max (-units ct.lo) (units ct.hi) ∧
        (units (rat 1 200).hi < units ct.lo ∨ units ct.hi < units (rat (-1) 200).lo) := by
  have hg : (input x Y Φ j).θ.c.OnGrid := cs_onGrid (theta x Y Φ)
  obtain ⟨l, h, he⟩ := hg
  dsimp only
  rw [he, heightGuard_raw, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [raw, units_grid]

variable {ct : ExitInterval} {c : ℝ}

def guardedCos (ct : ExitInterval) :=
  if HeightGuard ct then ct else ct.hull (point 0)

theorem mem_guardedCos (hc : c ∈ ct.carrier) : c ∈ (guardedCos ct).carrier := by
  unfold guardedCos
  split
  · exact hc
  · exact hull_covers hc (mem_point 0) left_mem_uIcc

theorem guardedCos_iff : 0 ∉ (guardedCos ct).carrier ↔ HeightGuard ct := by
  unfold guardedCos
  split
  next h => exact iff_of_true h.2.zero_notMem h
  next h => exact iff_of_false (fun hn => hn ⟨min_le_right _ _, le_max_right _ _⟩) h

structure Height where
  yf : ExitInterval
  z : ExitVal.Input
  U : ExitInterval

def height (x : Exit) (Y Φ U : ExitInterval) (j : Jet) : Height :=
  ⟨Y.add x.f, input x Y Φ j, U⟩

namespace Height

variable (t : Height)

def product := (t.z.height t.U).roundedMul t.z.θ.c
def quotient := t.z.N.roundedDiv t.z.θ.c

def recovered :=
  ((t.quotient.inter (sym 1)).sub (t.z.c.roundedMul t.z.φ.c)).roundedDivPos t.z.s

def ranges : HeightRanges :=
  ⟨t.yf.carrier, t.z.H.carrier, t.z.N.carrier, t.product.carrier,
    (guardedCos t.z.θ.c).carrier, (t.z.height t.U).carrier,
    t.quotient.carrier, t.recovered.carrier⟩

variable {t} {w : FacePoint} {C u : ℝ}

theorem encloses (hy : w.y + w.f ∈ t.yf.carrier)
    (e : t.z.Encloses C w.A w.f w.φ w.y w.G w.g)
    (hs : 0 < t.z.s.lo) (hu : u ∈ t.U.carrier) : t.ranges.Encloses C w u := by
  have hh := e.mem_height hu
  refine ⟨hy, e.residual, e.normal, mem_roundedMul hh e.phase.2,
    mem_guardedCos e.phase.2, hh, ?_⟩
  intro h
  have hd := (guardedCos_iff.mp h).2.zero_notMem
  refine ⟨mem_roundedDiv e.normal e.phase.2 hd, ?_⟩
  rintro v ⟨hv, hb⟩
  exact mem_roundedDivPos (mem_sub (ExitInterval.mem_inter hv hb)
    (mem_roundedMul e.cosine e.orientation.2)) e.sine hs

variable (t)

def Rejects : Prop :=
  piBox.hi < t.yf.lo ∨ 0 ∉ t.z.H.carrier ∨ ¬ t.product.Overlaps t.z.N ∨
    (HeightGuard t.z.θ.c ∧ (¬ t.quotient.Overlaps (t.z.height t.U) ∨
      ¬ t.quotient.Overlaps (sym 1) ∨ ¬ t.recovered.Overlaps t.U))

def updated :=
  if HeightGuard t.z.θ.c then t.recovered.inter t.U else t.U

theorem zero_cos (hc : 0 ∈ t.z.θ.c.carrier) :
    t.updated = t.U ∧ (t.Rejects ↔
      piBox.hi < t.yf.lo ∨ 0 ∉ t.z.H.carrier ∨ ¬ t.product.Overlaps t.z.N) := by
  have h : ¬ HeightGuard t.z.θ.c := fun hd => hd.2.zero_notMem hc
  simp only [updated, Rejects, h, ↓reduceIte, false_and, or_false, true_and]

theorem discard (bad : t.Rejects) : t.U.carrier ∩ t.ranges.keep = ∅ := by
  apply t.ranges.discard
  rcases bad with hy | hz | hp | ⟨hc, h⟩
  · exact .inl fun _ hv => mem_piBox.2.trans_lt (hy.trans_le hv.1)
  · exact .inr (.inl hz)
  · exact .inr (.inr (.inl (disjoint_of_not_overlaps hp).symm))
  · refine .inr (.inr (.inr ⟨guardedCos_iff.mpr hc, ?_⟩))
    rcases h with hh | hb | hq
    · exact .inl (disjoint_of_not_overlaps hh)
    · exact .inr (.inl (disjoint_of_not_overlaps hb))
    · exact .inr (.inr (disjoint_of_not_overlaps hq))

theorem keep_subset : t.U.carrier ∩ t.ranges.keep ⊆ t.updated.carrier := by
  rintro v ⟨hv, _, _, _, hd⟩
  unfold updated
  split
  next h => exact ExitInterval.mem_inter (hd (guardedCos_iff.mpr h)).2.2 hv
  next => exact hv

theorem updated_grid (hu : t.U.OnGrid) : t.updated.OnGrid := by
  unfold updated
  split
  · exact (OnGrid.outward _).inter hu
  · exact hu

theorem mem_updated (e : t.ranges.Encloses C w u) (hu : u ∈ t.U.carrier)
    (ha : 0 < sin w.A) (hp : |u| ≤ sin w.φ) (hs : w.stationary C u) :
    ¬ t.Rejects ∧ u ∈ t.updated.carrier := by
  have hk : u ∈ t.U.carrier ∩ t.ranges.keep := ⟨hu, t.ranges.mem_keep e ha hp hs⟩
  exact ⟨fun bad => (notMem_empty u) (t.discard bad ▸ hk), t.keep_subset hk⟩

end Height

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {m : ExitMode} {x : Exit} {w : FacePoint} {Y Φ U : ExitInterval} {u : ℝ}

local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem mem_height (hx : x.Bounds M f) (hs : Steps) (hc : CurvatureChecks)
    (hy : Y.OnGrid) (hY : (modeBox m).Covers Y) (hp : AngleGrid Φ)
    (ha : w.A ∈ x.A.carrier ∩ Icc T (π - T)) (he : f w.A = w.f)
    (hb : w.y ∈ Y.carrier) (hφ : w.φ ∈ Φ.carrier) (hu : u ∈ U.carrier)
    (hm : ModeSlope C T P.R_zero (π - T) P.V_ext m w.y w.G w.g w.gg) :
    (height x Y Φ U (gj Y m)).ranges.Encloses C w u := by
  have hj := mem_gj P hs hc hy hY hb hm
  have hz := mem_input hx (AngleGrid.of_mode hy hY) hp ha hφ hb hj.value hj.slope
  have hf := (hx.fields _ ha).inverse
  rw [he] at hz hf
  exact Height.encloses (mem_add hb hf) hz hx.sinePos hu

def initialU (Φ : ExitInterval) := sym Φ.sn.mag

theorem initialU_grid (Φ : ExitInterval) : (initialU Φ).OnGrid := by
  obtain ⟨l, h, he⟩ := sn_onGrid Φ
  refine ⟨-max (-l) h, max (-l) h, ?_⟩
  simp only [initialU, he, mag, sym, raw, grid_neg, ProfileSearch.grid_strictMono.monotone.map_max]

end ProfileGrid.State

open ProfileGrid

def OuterBox.exits (B : OuterBox) : ExitInterval := ⟨B.ylo, B.yhi⟩

structure OuterBox.Grid (B : OuterBox) (m : ExitMode) : Prop where
  angles : MiddleGrid B.angles
  exits : B.exits.OnGrid
  mode : (modeBox m).Covers B.exits
  orientations : AngleGrid B.orientations

def OuterBox.height (B : OuterBox) (m : ExitMode) (U J J₀ : ExitInterval) :=
  State.height (exitRanges B.angles J J₀) B.exits B.orientations U (gj B.exits m)

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {D : Candidates} {m : ExitMode} {B : OuterBox} {w : FacePoint} {u : ℝ}
  {U J J₀ : ExitInterval}

local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem OuterCover.start_grid (hp : AngleGrid B.orientations)
    (next : OuterCover M P D m B (State.initialU B.orientations).carrier) :
    OuterCover M P D m B univ :=
  .start (s := B.orientations.sn.mag) (fun _ hφ => abs_le_mag (hp.trig hφ).1) next

theorem OuterData.height_ranges (hw : OuterData M P m w u) (hb : B.Contains w)
    (hu : u ∈ U.carrier) (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) :
    (B.height m U J J₀).ranges.Encloses C w u := by
  have ha : w.A ∈ B.angles.carrier ∩ Icc T (π - T) := ⟨hb.angle, hw.angle⟩
  have hx := ProfileGrid.exit_bounds hf hg.angles run atCut ⟨_, ha⟩
  exact State.mem_height hx hs hc hg.exits hg.mode hg.orientations ha (hw.exit_eq hf)
    hb.exit hb.orientation hu hw.slope

theorem OuterData.height_survives (hw : OuterData M P m w u) (hb : B.Contains w)
    (hu : u ∈ U.carrier) (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (stat : w.stationary C u) :
    let t := B.height m U J J₀
    ¬ t.Rejects ∧ u ∈ t.updated.carrier := by
  have ha : 0 < sin w.A := lt_trans (by norm_num)
    (M.ha0_root.1.trans_le (physical_sine hw.angle).1)
  exact (B.height m U J J₀).mem_updated (hw.height_ranges hb hu hf hg run atCut hs hc)
    hu ha hw.height stat

theorem OuterCover.height_grid {W : Set ℝ} (hW : W ⊆ U.carrier)
    (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks)
    (next : ¬ (B.height m U J J₀).Rejects →
      ∀ W' ⊆ (B.height m U J J₀).updated.carrier, OuterCover M P D m B W') :
    OuterCover M P D m B W := by
  let t := B.height m U J J₀
  refine .height t.ranges (fun _ _ hw hb hu =>
    hw.height_ranges hb (hW hu) hf hg run atCut hs hc) ?_
  have hsub := inter_subset_inter_left t.ranges.keep hW
  by_cases bad : t.Rejects
  · exact .empty (.inl (eq_empty_of_subset_empty (t.discard bad ▸ hsub)))
  · exact next bad _ (hsub.trans t.keep_subset)

end

end DelaunayDirect.SignChanges
