import DelaunayDirect.SignChanges.StateSegment
import DelaunayDirect.SignChanges.StateDerivatives

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval ProfileGrid

noncomputable section

namespace ExitInterval

variable {I J : ExitInterval} {a z : ℝ}

def deviation (I : ExitInterval) := I.sub (point I.mid)

theorem mem_speed (h₀ : z = I.mid) (h₁ : SignChanges.coord z a 1 ∈ I.carrier) :
    a ∈ I.deviation.carrier := by
  simpa only [deviation, SignChanges.coord, one_mul, h₀, add_sub_cancel_left] using
    mem_sub h₁ (mem_point I.mid)

theorem roundedDiv_grid (I J : ExitInterval) : (I.roundedDiv J).OnGrid := by
  unfold roundedDiv
  split <;> exact OnGrid.outward _

theorem OnGrid.zero_iff (hg : I.OnGrid) :
    0 ∈ I.carrier ↔ units I.lo ≤ 0 ∧ 0 ≤ units I.hi := by
  obtain ⟨l, h, rfl⟩ := hg
  simp only [carrier, mem_Icc, raw, units_grid]
  rw [← show grid 0 = 0 by norm_num [grid], ProfileSearch.grid_strictMono.le_iff_le,
    ProfileSearch.grid_strictMono.le_iff_le]

theorem OnGrid.overlaps_iff (hi : I.OnGrid) (hj : J.OnGrid) :
    I.Overlaps J ↔ units J.lo ≤ units I.hi ∧ units I.lo ≤ units J.hi := by
  obtain ⟨_, _, rfl⟩ := hi
  obtain ⟨_, _, rfl⟩ := hj
  simp only [Overlaps, raw, units_grid, ProfileSearch.grid_strictMono.le_iff_le]

theorem separated_thousand_raw (l h : ℤ) :
    (raw l h).Separated 1000 ↔ 17592186045 < l ∨ h < -17592186045 := by
  rw [Separated, rat_raw _ (by decide), rat_raw _ (by decide)]
  simp only [raw, ProfileSearch.grid_strictMono.lt_iff_lt]
  norm_num

theorem width_test_iff (hi : I.OnGrid) (hj : J.OnGrid) :
    I.widthUnits * 4 < J.widthUnits * 3 ↔
      (I.hi - I.lo) * 4 < (J.hi - J.lo) * 3 := by
  rw [← hi.width_eq, ← hj.width_eq, ← ProfileSearch.grid_strictMono.lt_iff_lt]
  simp only [grid, Int.cast_mul, Int.cast_ofNat, div_mul_eq_mul_div]

end ExitInterval

namespace ProfileGrid.State

structure Center where
  star : ExitInterval
  Hy : ExitInterval

def center (A Φ Hm : ExitInterval) (z : Partials) : Center :=
  ⟨(Hm.add (z.HA.roundedMul A.deviation)).add (z.Hp.roundedMul Φ.deviation), z.Hy⟩

theorem input_H_grid (x : Exit) (Y Φ : ExitInterval) (j : Jet) :
    (input x Y Φ j).H.OnGrid := by
  have h : ((x.k.roundedMul j.v).sub (x.l.roundedMul j.p)).OnGrid :=
    (OnGrid.outward _).sub (OnGrid.outward _)
  exact (h.add h).sub (OnGrid.outward _)

theorem hy_grid (x : Exit) (Y Φ : ExitInterval) (j : Jet) :
    (partials x Y Φ j).Hy.OnGrid := by
  have h : (Dy x j).OnGrid := by
    have hd : ((x.k.roundedMul j.p).sub (x.l.roundedMul j.q)).OnGrid :=
      (OnGrid.outward _).sub (OnGrid.outward _)
    exact hd.add hd
  exact h.add (OnGrid.outward _)

namespace Center

variable (z : Center) (Y : ExitInterval)

def ranges : CenterRanges :=
  ⟨Y.mid, z.star.carrier, z.Hy.carrier, convex_Icc _ _, convex_Icc _ _⟩

def residual := z.star.add (z.Hy.roundedMul Y.deviation)
def proposal := (point Y.mid).sub (z.star.roundedDiv z.Hy)
def clipped := Y.inter (z.proposal Y)

def Divides (it : ℕ) : Prop := it < 2 ∧ z.Hy.Separated 1000

def Passes (it : ℕ) : Prop :=
  0 ∈ (z.residual Y).carrier ∧ (z.Divides it → (z.proposal Y).Overlaps Y)

def Retry (it : ℕ) : Prop :=
  z.Divides it ∧ (z.clipped Y).widthUnits * 4 < Y.widthUnits * 3

theorem clipped_eq : z.clipped Y = (z.proposal Y).inter Y := by
  simp only [clipped, inter, max_comm Y.lo, min_comm Y.hi]

theorem proposal_grid (hg : Y.OnGrid) : (z.proposal Y).OnGrid :=
  hg.midPoint.sub (roundedDiv_grid _ _)

theorem clipped_grid (hg : Y.OnGrid) : (z.clipped Y).OnGrid :=
  hg.inter (z.proposal_grid Y hg)

theorem clipped_subset : Y.Covers (z.clipped Y) := ⟨le_max_left _ _, min_le_left _ _⟩

variable {z Y} {it : ℕ} {y v d : ℝ}

theorem mem_residual (hy : y ∈ Y.carrier) (hv : v ∈ z.star.carrier) (hd : d ∈ z.Hy.carrier) :
    v + d * (y - Y.mid) ∈ (z.residual Y).carrier :=
  mem_add hv (mem_roundedMul hd (mem_sub hy (mem_point _)))

theorem mem_proposal (h : z.Divides it) (hv : v ∈ z.star.carrier) (hd : d ∈ z.Hy.carrier) :
    Y.mid - v / d ∈ (z.proposal Y).carrier :=
  mem_sub (mem_point _) (mem_roundedDiv hv hd h.2.zero_notMem)

theorem disjoint (h : ¬ (z.proposal Y).Overlaps Y) :
    (z.clipped Y).hi < (z.clipped Y).lo := by
  apply lt_of_not_ge
  intro he
  exact h ⟨(le_max_left _ _).trans (he.trans (min_le_right _ _)),
    (le_max_right _ _).trans (he.trans (min_le_left _ _))⟩

theorem Retry.width (h : z.Retry Y it) (hg : Y.OnGrid) :
    ((z.clipped Y).hi - (z.clipped Y).lo) * 4 < (Y.hi - Y.lo) * 3 :=
  (width_test_iff (z.clipped_grid Y hg) hg).mp h.2

theorem zero_partial (h : 0 ∈ z.Hy.carrier) (Y : ExitInterval) (it : ℕ) :
    (z.Passes Y it ↔ 0 ∈ (z.residual Y).carrier) ∧ ¬ z.Retry Y it := by
  have hn : ¬ z.Divides it := fun hd => hd.2.zero_notMem h
  simp only [Passes, Retry, hn, false_implies, and_true, false_and, not_false_eq_true]

end Center

end ProfileGrid.State

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {m : ExitMode} {B : OuterBox} {w : FacePoint} {u : ℝ} {J Jm J₀ : ExitInterval}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

namespace OuterBox

def midInput (B : OuterBox) (m : ExitMode) (Jm J₀ : ExitInterval) :=
  let Y := point B.exits.mid
  State.input (exitRanges (point B.angles.mid) Jm J₀) Y (point B.orientations.mid) (gj Y m)

def partials (B : OuterBox) (m : ExitMode) (J J₀ : ExitInterval) :=
  State.partials (exitRanges B.angles J J₀) B.exits B.orientations (gj B.exits m)

def center (B : OuterBox) (m : ExitMode) (J Jm J₀ : ExitInterval) :=
  State.center B.angles B.orientations (B.midInput m Jm J₀).H (B.partials m J J₀)

theorem center_guard (B : OuterBox) (m : ExitMode) (J Jm J₀ : ExitInterval) :
    let d := (B.center m J Jm J₀).Hy
    d.Separated 1000 ↔ 17592186045 < units d.lo ∨ units d.hi < -17592186045 := by
  have hg : (B.center m J Jm J₀).Hy.OnGrid :=
    State.hy_grid (exitRanges B.angles J J₀) B.exits B.orientations (gj B.exits m)
  obtain ⟨l, h, he⟩ := hg
  dsimp only
  rw [he, separated_thousand_raw]
  simp only [raw, units_grid]

theorem center_passes (B : OuterBox) (m : ExitMode) (J Jm J₀ : ExitInterval)
    (hg : B.exits.OnGrid) (it : ℕ) :
    let z := B.center m J Jm J₀
    let r := z.residual B.exits
    let p := z.proposal B.exits
    z.Passes B.exits it ↔ (units r.lo ≤ 0 ∧ 0 ≤ units r.hi) ∧
      (it < 2 ∧ (17592186045 < units z.Hy.lo ∨ units z.Hy.hi < -17592186045) →
        units B.ylo ≤ units p.hi ∧ units p.lo ≤ units B.yhi) := by
  have hh : (B.midInput m Jm J₀).H.OnGrid := State.input_H_grid _ _ _ _
  have hr : ((B.center m J Jm J₀).residual B.exits).OnGrid :=
    ((hh.add (OnGrid.outward _)).add (OnGrid.outward _)).add (OnGrid.outward _)
  have hp := (B.center m J Jm J₀).proposal_grid B.exits hg
  have hd := B.center_guard m J Jm J₀
  dsimp only at hd ⊢
  rw [State.Center.Passes, State.Center.Divides, hr.zero_iff, hd, hp.overlaps_iff hg]
  rfl

end OuterBox

theorem OuterBox.mem_mid_H {a b : ℝ} {S : ExitSegment a b} (p : ℝ)
    (hx : (exitRanges (point B.angles.mid) Jm J₀).Bounds M f)
    (hg : B.Grid m) (test : B.SmoothMidpoints m)
    (hs : Steps) (hc : CurvatureChecks) (ho : B.φlo ≤ B.φhi)
    (ha : S.A₀ = B.angles.mid) (hy : S.y₀ = B.exits.mid)
    (he : f (S.A 0) = S.f 0)
    (hm : ModeSlope C T P.R_zero F P.V_ext m (S.y 0) (S.G 0) (S.g 0) (some (S.gg 0))) :
    S.H C (SignChanges.coord B.orientations.mid p) 0 ∈ (B.midInput m Jm J₀).H.carrier := by
  have hA : S.A 0 = B.angles.mid := by simp [ExitSegment.A, SignChanges.coord, ha]
  have hY : S.y 0 = B.exits.mid := by simp [ExitSegment.y, SignChanges.coord, hy]
  have hbox : (modeBox m).Covers (point B.exits.mid) :=
    modeBox_covers M m (test.exit_mem M)
  have hb : S.y 0 ∈ (point B.exits.mid).carrier := hY.symm ▸ mem_point _
  have hj := mem_gj P hs hc hg.exits.midPoint hbox hb hm
  have hangle : S.A 0 ∈ (point B.angles.mid).carrier ∩ Icc T F := by
    rw [hA]
    exact ⟨mem_point _, Compare.angle_mid_mem M test.angle⟩
  have hφ : SignChanges.coord B.orientations.mid p 0 ∈ (point B.orientations.mid).carrier := by
    rw [SignChanges.coord, zero_mul, add_zero]
    exact mem_point _
  have h := State.mem_input hx (AngleGrid.of_mode hg.exits.midPoint hbox)
    (hg.orientations.midPoint ho) hangle hφ hb hj.value hj.slope
  rw [he] at h
  exact h.residual

theorem CenterSegment.encloses (seg : CenterSegment P f m B w)
    (hw : OuterData M P m w u) (hb : B.Contains w)
    (hf : IsExitInverse T f) (hg : B.Grid m) (test : B.SmoothMidpoints m)
    (run : GridInverse B.angles J) (center : GridInverse (point B.angles.mid) Jm)
    (atCut : GridInverse tBox J₀) (hs : Steps) (hc : CurvatureChecks) :
    ((B.center m J Jm J₀).ranges B.exits).Encloses M P m w := by
  cases seg with
  | @segment a b S p ha hy he hm hd =>
    have ho := hb.orientation.1.trans hb.orientation.2
    obtain ⟨hA, _, hx⟩ := exit_pair hf hg.angles (hb.angle.1.trans hb.angle.2) test.angle
      run center atCut
    have hzero := left_mem_Icc.mpr (zero_le_one' ℝ)
    have hH := B.mem_mid_H p hx hg test hs hc ho ha hy (he 0 hzero) (hm 0 hzero)
    have ha₀ : S.A₀ ∈ B.angles.carrier ∩ Icc T F := ha.symm ▸ hA
    have hy₀ : S.y₀ ∈ m.yRange T F := hy.symm ▸ test.exit_mem M
    have hb₀ : S.y₀ ∈ B.exits.carrier := by
      rw [hy]
      exact (mid_spec (hb.exit.1.trans hb.exit.2)).1
    have hp : SignChanges.coord B.orientations.mid p 1 ∈ B.orientations.carrier := hb.orientation
    have hpart := State.mem_partials_segment hf hg.angles run atCut hs hc hg.exits hg.mode
      hg.orientations ha₀ ⟨hb.angle, hw.angle⟩ hb₀ hb.exit (mid_spec ho).1 hp he hm
    refine .segment S B.orientations.mid p test.smooth ha₀.2 hy₀ hy hd ?_
    intro q hq
    have h := hpart q (Ioo_subset_Icc_self hq)
    exact ⟨mem_add (mem_add hH (mem_roundedMul h.angle (mem_speed ha hb.angle)))
      (mem_roundedMul h.orientation (mem_speed rfl hp)), h.exit⟩

variable {D : Candidates} {W : Set ℝ} {z : State.Center} {it : ℕ}

theorem ProfileGrid.State.Center.survives (he : (z.ranges B.exits).Encloses M P m w)
    (hb : B.Contains w) (hs : w.stationary C u) (it : ℕ) :
    z.Passes B.exits it ∧ (z.Divides it → w.y ∈ (z.clipped B.exits).carrier) := by
  obtain ⟨v, hv, d, hd, hz, hdiv⟩ := he.mem_keep hs
  have hy : w.y ∈ B.exits.carrier := hb.exit
  have hn (h : z.Divides it) : w.y ∈ (z.proposal B.exits).carrier := by
    rw [hdiv h.2.zero_notMem]
    exact State.Center.mem_proposal h hv hd
  refine ⟨⟨?_, fun h => ⟨hy.1.trans (hn h).2, (hn h).1.trans hy.2⟩⟩,
    fun h => ExitInterval.mem_inter hy (hn h)⟩
  rw [← hz]
  exact State.Center.mem_residual hy hv hd

def OuterBox.narrow (B : OuterBox) (z : State.Center) : OuterBox :=
  {B with ylo := (z.clipped B.exits).lo, yhi := (z.clipped B.exits).hi}

theorem OuterBox.Grid.narrow (hg : B.Grid m) (z : State.Center) : (B.narrow z).Grid m := by
  have h := z.clipped_subset B.exits
  exact ⟨hg.angles, z.clipped_grid B.exits hg.exits,
    ⟨hg.mode.1.trans h.1, h.2.trans hg.mode.2⟩, hg.orientations⟩

theorem OuterCover.center_step
    (bound : ∀ x u, OuterData M P m x u → B.Contains x → u ∈ W →
      (z.ranges B.exits).Encloses M P m x)
    (again : z.Passes B.exits it → z.Retry B.exits it → OuterCover M P D m (B.narrow z) W)
    (stay : z.Passes B.exits it → ¬ z.Retry B.exits it → OuterCover M P D m B W) :
    OuterCover M P D m B W := by
  by_cases hz : 0 ∈ (z.residual B.exits).carrier
  · have narrow (hd : z.Divides it) (next : OuterCover M P D m (B.narrow z) W) :
        OuterCover M P D m B W :=
      .tighten (l := (z.proposal B.exits).lo) (h := (z.proposal B.exits).hi)
        (z.ranges B.exits) bound hd.2.zero_notMem
        (fun _ hv _ hy => State.Center.mem_proposal hd hv hy) next
    by_cases hp : z.Divides it → (z.proposal B.exits).Overlaps B.exits
    · by_cases hr : z.Retry B.exits it
      · exact narrow hr.1 (again ⟨hz, hp⟩ hr)
      · exact stay ⟨hz, hp⟩ hr
    · obtain ⟨hd, ho⟩ := not_forall.mp hp
      exact narrow hd (.empty (.inr (State.Center.disjoint ho)))
  · refine .exclude (z.ranges B.exits) bound ?_
    intro y hy v hv d hd he
    apply hz
    rw [← he]
    exact State.Center.mem_residual hy hv hd

theorem OuterCover.height_center_grid {U : ExitInterval} (it : ℕ)
    (hW : W ⊆ U.carrier) (hu : U.OnGrid)
    (hf : IsExitInverse T f) (hg : B.Grid m) (test : B.SmoothMidpoints m)
    (run : GridInverse B.angles J) (center : GridInverse (point B.angles.mid) Jm)
    (atCut : GridInverse tBox J₀) (hs : Steps) (hc : CurvatureChecks)
    (again : let t := B.height m U J J₀
             let z := B.center m J Jm J₀
             ¬ t.Rejects → z.Passes B.exits it → z.Retry B.exits it →
               (B.narrow z).Grid m → t.updated.OnGrid →
               ∀ W' ⊆ t.updated.carrier, OuterCover M P D m (B.narrow z) W')
    (stay : let t := B.height m U J J₀
            let z := B.center m J Jm J₀
            ¬ t.Rejects → z.Passes B.exits it → ¬ z.Retry B.exits it →
              t.updated.OnGrid → ∀ W' ⊆ t.updated.carrier, OuterCover M P D m B W') :
    OuterCover M P D m B W := by
  apply height_grid hW hf hg run atCut hs hc
  intro ht W' hW'
  have hu' := (B.height m U J J₀).updated_grid hu
  refine center_step (z := B.center m J Jm J₀) (it := it) ?_ ?_ ?_
  · intro x v hx hb _
    exact (hx.center_segment hf test).encloses hx hb hf hg test run center atCut hs hc
  · exact fun hp hr => again ht hp hr (hg.narrow _) hu' W' hW'
  · exact fun hp hr => stay ht hp hr hu' W' hW'

end

end DelaunayDirect.SignChanges
