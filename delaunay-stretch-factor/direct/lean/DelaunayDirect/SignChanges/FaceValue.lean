import DelaunayDirect.SignChanges.StateHeight

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval ProfileGrid

noncomputable section

namespace ExitInterval

def initialTime (A : ExitInterval) := tBox.hull (point A.hi)

def trimTime (I A : ExitInterval) : ExitInterval := ⟨I.lo, min I.hi A.hi⟩

variable {I A : ExitInterval} {t : ℝ}

theorem mem_trimTime : t ∈ (I.trimTime A).carrier ↔ t ∈ I.carrier ∧ t ≤ A.hi := by
  simp only [carrier, trimTime, mem_Icc, le_min_iff, and_assoc]

theorem trimTime_ordered (ho : I.lo ≤ I.hi) :
    (I.trimTime A).lo ≤ (I.trimTime A).hi ↔ ¬ A.hi < I.lo := by
  simp only [trimTime, le_min_iff, ho, true_and, not_lt]

theorem OnGrid.pos_iff (h : I.OnGrid) : 0 < I.lo ↔ 0 < units I.lo := by
  obtain ⟨l, u, rfl⟩ := h
  simp only [raw, units_grid]
  rw [← show grid 0 = 0 by norm_num [grid], ProfileSearch.grid_strictMono.lt_iff_lt]

end ExitInterval

namespace ProfileGrid

variable {A I : ExitInterval}

theorem MiddleGrid.initialTime (h : MiddleGrid A) (ho : A.lo ≤ A.hi) :
    MiddleGrid A.initialTime := by
  have ht : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  exact ⟨ht.hull h.grid.hiPoint, le_min (min_le_left _ _) (h.bounds.1.trans ho),
    max_le (le_max_left _ _) h.bounds.2⟩

theorem MiddleGrid.trimTime (h : MiddleGrid I) (hg : A.OnGrid) :
    MiddleGrid (I.trimTime A) := by
  refine ⟨?_, h.bounds.1, (min_le_left _ _).trans h.bounds.2⟩
  obtain ⟨l, u, he⟩ := h.grid
  obtain ⟨a, b, rfl⟩ := hg
  rw [he]
  exact ⟨l, min u b, by simp only [ExitInterval.trimTime, raw,
    ProfileSearch.grid_strictMono.monotone.map_min]⟩

structure Face where
  x : Exit
  y : ExitInterval
  φ : ExitInterval
  g : Jet
  time : ExitInterval

namespace Face

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

variable (e : Face)

def state := State.input e.x e.y e.φ e.g
def rt := (e.state.r +ᵢ e.time).trig
def cot := e.x.c /ᵢ e.x.s
def m := e.time.sn +ᵢ e.time.cs *ᵢ e.cot
def n := e.time.cs *ᵢ (e.x.A -ᵢ e.time).sn /ᵢ e.x.s
def Z0 := e.m *ᵢ e.state.φ.s +ᵢ e.n *ᵢ e.state.φ.c
def W := e.g.v +ᵢ e.time.sn *ᵢ e.g.p

def E₀ := (point 1 -ᵢ e.time.cs).neg *ᵢ (point 1 +ᵢ cBox *ᵢ e.rt.c) +ᵢ
  e.time.cs.twice *ᵢ e.x.p *ᵢ e.W

def E := e.E₀ +ᵢ cBox *ᵢ e.state.om *ᵢ e.Z0

theorem Z0_grid : e.Z0.OnGrid := (OnGrid.outward _).add (OnGrid.outward _)

theorem E_grid : e.E.OnGrid :=
  ((OnGrid.outward _).add (OnGrid.outward _)).add (OnGrid.outward _)

theorem direct_iff : 0 < e.E.lo ↔ 0 < units e.E.lo := e.E_grid.pos_iff

structure Bounds (C : ℝ) (w : FacePoint) (t : ℝ) : Prop where
  cost : C ∈ cBox.carrier
  exit : e.x.Encloses w.A w.f
  state : e.state.Encloses C w.A w.f w.φ w.y w.G w.g
  guards : e.state.Guards
  value : w.G ∈ e.g.v.carrier
  slope : w.g ∈ e.g.p.carrier
  time : e.time.trig.Contains t
  shift : e.rt.Contains (exitR w.A w.f w.y + t)
  difference : sin (w.A - t) ∈ (e.x.A -ᵢ e.time).sn.carrier

variable {e} {c t : ℝ} {w : FacePoint}

namespace Bounds

variable (h : e.Bounds c w t)

include h

theorem mem_cot : cos w.A / sin w.A ∈ e.cot.carrier :=
  mem_roundedDivPos h.exit.cosine h.exit.sine h.guards.sine

theorem mem_m : sin t + cos t * (cos w.A / sin w.A) ∈ e.m.carrier :=
  mem_add h.time.1 (mem_roundedMul h.time.2 h.mem_cot)

theorem mem_n : cos t * sin (w.A - t) / sin w.A ∈ e.n.carrier :=
  mem_roundedDivPos (mem_roundedMul h.time.2 h.difference) h.exit.sine h.guards.sine

theorem mem_Z0 : faceZ w.A t w.φ ∈ e.Z0.carrier :=
  mem_add (mem_roundedMul h.mem_m h.state.orientation.1)
    (mem_roundedMul h.mem_n h.state.orientation.2)

theorem mem_W : w.G + sin t * w.g ∈ e.W.carrier :=
  mem_add h.value (mem_roundedMul h.time.1 h.slope)

theorem mem_E₀ :
    faceBase c t (exitR w.A w.f w.y) (sin w.f / sin w.A) w.G w.g ∈ e.E₀.carrier :=
  mem_add (mem_roundedMul (mem_neg (mem_sub (mem_point 1) h.time.2))
    (mem_add (mem_point 1) (mem_roundedMul h.cost h.shift.2)))
    (mem_roundedMul (mem_roundedMul (mem_twice h.time.2) h.exit.ratio) h.mem_W)

theorem mem_E : w.E c t ∈ e.E.carrier :=
  mem_add h.mem_E₀ (mem_roundedMul (mem_roundedMul h.cost h.state.omega) h.mem_Z0)

end Bounds

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {x : Exit} {Y Φ : ExitInterval} {mode : ExitMode}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

theorem argument_limits (hx : e.x.Bounds M f) (ha : MiddleGrid e.x.A)
    (hy : AngleGrid e.y) (hi : MiddleGrid e.time) :
    (sym 8).Covers (e.state.r +ᵢ e.time) ∧ (sym 4).Covers (e.x.A -ᵢ e.time) := by
  have hr := State.r_limits hx hy
  have hA := (AngleGrid.of_mode (m := .middle) ha.grid ha.bounds).limits
  have ht := (AngleGrid.of_mode (m := .middle) hi.grid hi.bounds).limits
  exact ⟨⟨le_trans (by norm_num [sym]) (add_le_add hr.1 ht.1),
      (add_le_add hr.2 ht.2).trans (by norm_num [sym])⟩,
    ⟨le_trans (by norm_num [sym]) (sub_le_sub hA.1 ht.2),
      (sub_le_sub hA.2 ht.1).trans (by norm_num [sym])⟩⟩

theorem bounds_of_jet (hx : e.x.Bounds M f) (hA : MiddleGrid e.x.A)
    (hy : AngleGrid e.y) (hp : AngleGrid e.φ) (hi : MiddleGrid e.time)
    (ha : w.A ∈ e.x.A.carrier ∩ Icc T F) (he : f w.A = w.f)
    (hb : w.y ∈ e.y.carrier) (hφ : w.φ ∈ e.φ.carrier) (ht : t ∈ e.time.carrier)
    (hv : w.G ∈ e.g.v.carrier) (hg : w.g ∈ e.g.p.carrier) : e.Bounds C w t := by
  have h := hx.fields _ ha
  have hz := State.mem_input (j := e.g) hx hy hp ha hφ hb hv hg
  rw [he] at h hz
  have hs := mem_add hz.r_mem ht
  have hd := mem_sub ha.1 ht
  obtain ⟨hsum, hdiff⟩ := argument_limits (e := e) hx hA hy hi
  have ms := hsum.subset (mid_spec (hs.1.trans hs.2)).1
  have md := hdiff.subset (mid_spec (hd.1.trans hd.2)).1
  exact ⟨mem_cBox M, h, hz, State.guards hx hy ha hb e.φ e.g, hv, hg,
    (AngleGrid.of_mode (m := .middle) hi.grid hi.bounds).trig ht,
    ((State.r_grid hx hy.grid).add hi.grid).trig_contains (abs_le.mpr ms) hs,
    (hA.grid.sub hi.grid).mem_sn ((abs_le.mpr md).trans (by norm_num)) hd⟩

theorem bounds (hx : x.Bounds M f) (hA : MiddleGrid x.A)
    (hs : Steps) (hc : CurvatureChecks) (hy : Y.OnGrid) (hY : (modeBox mode).Covers Y)
    (hp : AngleGrid Φ) (hi : MiddleGrid I) (ha : w.A ∈ x.A.carrier ∩ Icc T F)
    (he : f w.A = w.f) (hb : w.y ∈ Y.carrier) (hφ : w.φ ∈ Φ.carrier) (ht : t ∈ I.carrier)
    (hm : ModeSlope C T P.R_zero F P.V_ext mode w.y w.G w.g w.gg) :
    (Face.mk x Y Φ (gj Y mode) I).Bounds C w t := by
  have hj := mem_gj P hs hc hy hY hb hm
  exact bounds_of_jet (e := ⟨x, Y, Φ, gj Y mode, I⟩) hx hA (AngleGrid.of_mode hy hY)
    hp hi ha he hb hφ ht hj.value hj.slope

end Face

end ProfileGrid

def OuterBox.face (B : OuterBox) (m : ExitMode) (J J₀ I : ExitInterval) : Face :=
  ⟨exitRanges B.angles J J₀, B.exits, B.orientations, gj B.exits m, I⟩

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {D : Candidates} {m : ExitMode} {B : OuterBox} {w : FacePoint} {u t l r : ℝ}
  {J J₀ I : ExitInterval} {W : Set ℝ}

local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem OuterData.face_bounds (hw : OuterData M P m w u) (hb : B.Contains w)
    (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ht : t ∈ I.carrier) :
    (B.face m J J₀ I).Bounds C w t := by
  have ha : w.A ∈ B.angles.carrier ∩ Icc T (π - T) := ⟨hb.angle, hw.angle⟩
  have hx := ProfileGrid.exit_bounds hf hg.angles run atCut ⟨_, ha⟩
  exact Face.bounds hx hg.angles hs hc hg.exits hg.mode hg.orientations hi ha
    (hw.exit_eq hf) hb.exit hb.orientation ht hw.slope

theorem TimeLeaf.direct_grid (hw : OuterData M P m w u) (hb : B.Contains w)
    (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (hbox : Icc l r ⊆ I.carrier)
    (test : 0 < (B.face m J J₀ I).E.lo) : TimeLeaf M P D w u l r := by
  refine .sign fun t ht _ => .direct test ?_
  exact (hw.face_bounds hb hf hg run atCut hs hc hi (hbox ht)).mem_E.1

theorem TimeCover.direct_grid (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ho : I.lo ≤ I.hi)
    (hl : I.lo ≤ l) (hr : r ≤ I.hi)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → 0 < units (B.face m J J₀ Q).E.lo) :
    TimeCover B.Ahi (fun i j => ∀ x u, OuterData M P m x u → B.Contains x →
      u ∈ W → TimeLeaf M P D x u i j) l r := by
  by_cases above : B.Ahi < I.lo
  · exact .above (above.trans_le hl)
  have hpos := test ((trimTime_ordered ho).mpr above)
  refine .leaf fun _ _ hw hb _ => TimeLeaf.direct_grid hw hb hf hg run atCut hs hc
    (hi.trimTime hg.angles.grid) ?_ ((B.face m J J₀ _).direct_iff.mpr hpos)
  exact Icc_subset_Icc hl (min_le_min hr le_rfl)

theorem OuterCover.direct_grid (hf : IsExitInverse T f) (hg : B.Grid m)
    (run : GridInverse B.angles J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (ho : B.Alo ≤ B.Ahi)
    (test : 0 < units (B.face m J J₀ (B.angles.initialTime.trimTime B.angles)).E.lo) :
    OuterCover M P D m B W := by
  have ht : T ∈ B.angles.initialTime.carrier :=
    hull_covers (mem_tBox M.ha0_root) (mem_point B.Ahi) left_mem_uIcc
  exact .time (TimeCover.direct_grid hf hg run atCut hs hc (hg.angles.initialTime ho)
    (ht.1.trans ht.2) ht.1 (le_max_right _ _) (fun _ => test))

end

end DelaunayDirect.SignChanges
