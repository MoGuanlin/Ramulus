import DelaunayDirect.SignChanges.ActivityGapInterval
import DelaunayDirect.SignChanges.ProfileModes

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitVal

structure Input where
  s : ExitInterval
  c : ExitInterval
  p : ExitInterval
  r : ExitInterval
  φ : SinCos
  θ : SinCos
  om : ExitInterval
  α : ExitInterval
  N : ExitInterval
  H : ExitInterval

structure Input.Encloses (z : Input) (C A f φ Y G g : ℝ) : Prop where
  sine : sin A ∈ z.s.carrier
  cosine : cos A ∈ z.c.carrier
  ratio : sin f / sin A ∈ z.p.carrier
  r_mem : exitR A f Y ∈ z.r.carrier
  orientation : z.φ.Contains φ
  phase : z.θ.Contains (exitR A f Y - φ)
  omega : 1 - cos (exitR A f Y - φ) ∈ z.om.carrier
  speed : 1 - exitJ A f ∈ z.α.carrier
  normal : stationN C f Y g ∈ z.N.carrier
  residual : stationH C A f (exitJ A f) Y φ G g ∈ z.H.carrier

structure Input.Guards (z : Input) : Prop where
  sine : 0 < z.s.lo
  square : 0 < z.s.square.lo
  grid : z.r.OnGrid
  trig : TrigMidpointTest (units z.r.mid)

variable {z : Input} {C A f φ Y G g u : ℝ} {U : ExitInterval} {j : Jet}
  {D : Candidates} {w : FacePoint}

theorem Input.guards_of_lower (hs : aBox.lo ≤ z.s.lo) (hr : z.r.OnGrid)
    (ht : TrigMidpointTest (units z.r.mid)) : z.Guards := by
  have hl : 1 / 2 ≤ z.s.lo := le_trans (by rw [aBox_raw]; norm_num [raw, grid]) hs
  exact ⟨lt_of_lt_of_le (by norm_num) hl,
    lt_of_lt_of_le (by norm_num [down, grid]) (square_lo (by norm_num) hl), hr, ht⟩

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

def Input.height (z : Input) (U : ExitInterval) :=
  z.c *ᵢ z.φ.c +ᵢ z.s *ᵢ U

def Input.eval (z : Input) (j : Jet) (U : ExitInterval) : ExitVal :=
  let h := z.height U
  ⟨point 1 -ᵢ cBox *ᵢ z.r.cs +ᵢ z.p.twice *ᵢ j.v +ᵢ
      cBox *ᵢ z.om *ᵢ z.φ.s *ᵢ z.c /ᵢ z.s +ᵢ cBox *ᵢ U *ᵢ z.θ.s,
    z.H /ᵢ z.s.square +ᵢ cBox *ᵢ z.α *ᵢ (z.N -ᵢ h *ᵢ z.θ.c) /ᵢ z.s,
    cBox *ᵢ (z.c *ᵢ (z.φ.c -ᵢ z.φ.s *ᵢ z.θ.s) -ᵢ h *ᵢ z.θ.c) /ᵢ z.s,
    cBox *ᵢ z.θ.s⟩

structure Contains (a : ExitVal) (D : Candidates) (w : FacePoint) (C u Y g : ℝ) : Prop where
  value : D.L w C u Y ∈ a.L.carrier
  angle : D.LA w C u Y g ∈ a.LA.carrier
  orientation : w.Lφ C u Y ∈ a.Lφ.carrier
  trial : w.Lu C Y ∈ a.Lu.carrier

theorem Input.Encloses.mem_height (e : z.Encloses C A f φ Y G g) (hu : u ∈ U.carrier) :
    cos A * cos φ + sin A * u ∈ (z.height U).carrier :=
  mem_add (mem_roundedMul e.cosine e.orientation.2) (mem_roundedMul e.sine hu)

theorem Input.Encloses.mem_cos_r (e : z.Encloses C A f φ Y G g) (h : z.Guards) :
    cos (exitR A f Y) ∈ z.r.cs.carrier :=
  h.grid.mem_cs ((trigMidpointTest_iff h.grid).mp h.trig) e.r_mem

theorem Input.Encloses.mem_L (e : z.Encloses C w.A w.f w.φ Y (D.G Y) g)
    (h : z.Guards) (hc : C ∈ cBox.carrier) (hv : D.G Y ∈ j.v.carrier)
    (hu : u ∈ U.carrier) : D.L w C u Y ∈ (z.eval j U).L.carrier := by
  have hD := mem_add (mem_sub (mem_point 1) (mem_roundedMul hc (e.mem_cos_r h)))
    (mem_roundedMul (mem_twice e.ratio) hv)
  have hΩ := mem_roundedMul (mem_roundedMul hc e.omega) e.orientation.1
  have ht := mem_roundedDivPos (mem_roundedMul hΩ e.cosine) e.sine h.sine
  rw [Candidates.L, exitQuotient, ← mul_div_assoc _ (cos w.A) (sin w.A)]
  exact mem_add (mem_add hD ht) (mem_roundedMul (mem_roundedMul hc hu) e.phase.1)

theorem Input.Encloses.mem_eval (e : z.Encloses C w.A w.f w.φ Y (D.G Y) g)
    (h : z.Guards) (hc : C ∈ cBox.carrier) (hv : D.G Y ∈ j.v.carrier)
    (hu : u ∈ U.carrier) : (z.eval j U).Contains D w C u Y g := by
  have hh := mem_roundedMul (e.mem_height hu) e.phase.2
  have hA := mem_roundedDivPos e.residual (mem_square e.sine) h.square
  have hn := mem_roundedMul (mem_roundedMul hc e.speed) (mem_sub e.normal hh)
  have hφ := mem_roundedMul e.cosine
    (mem_sub e.orientation.2 (mem_roundedMul e.orientation.1 e.phase.1))
  exact ⟨e.mem_L h hc hv hu, mem_add hA (mem_roundedDivPos hn e.sine h.sine),
    mem_roundedDivPos (mem_roundedMul hc (mem_sub hφ hh)) e.sine h.sine,
    mem_roundedMul hc e.phase.1⟩

end ExitVal

variable {M : MatchingRootBounds} {P : ProfileBounds M} {D : Candidates}
  {A y Φ U V : ExitInterval} {z m : ExitVal.Input} {f : ℝ → ℝ}
  {w : FacePoint} {u v : ℝ}

local notation "T" => r0_of M.a0
local notation "C" => M.C_circ
local notation "J" => Icc T (π - T)

def testYBox (y : ExitInterval) := tBox.clamp fBox y.mid

variable (M) in
theorem mem_testYBox (y : ExitInterval) :
    testY T y.mid ∈ (testYBox y).carrier ∩ J :=
  ⟨mem_clamp (mem_tBox M.ha0_root) (mem_fBox M.ha0_root) _, testY_mem _⟩

theorem testY_feasible (hf : IsExitInverse T f) {a : ℝ} (ha : a ∈ J) (y : ExitInterval) :
    testY T y.mid ∈ Icc (f a) (π - f a) := by
  have h := (hf.value a ha).2
  exact Icc_subset_Icc h (sub_le_sub_left h π) (mem_testYBox M y).2

theorem testYBox_middle (hy : y.OnGrid) : MiddleGrid (testYBox y) := by
  have ht : tBox.OnGrid := ⟨_, _, tBox_raw⟩
  have hf : fBox.OnGrid := ⟨_, _, fBox_raw⟩
  exact ⟨hf.minI (ht.maxI hy.midPoint),
    le_min (min_le_right _ _) ((min_le_left _ _).trans (le_max_left _ _)),
    (min_le_left _ _).trans (le_max_right _ _)⟩

def testYJet (y : ExitInterval) := gj (testYBox y) .middle

theorem mem_testYJet (P : ProfileBounds M) (hs : Steps) (hq : CurvatureChecks)
    (hy : y.OnGrid) :
    profileG P (testY T y.mid) ∈ (testYJet y).v.carrier ∧
    middleGSlope P (testY T y.mid) ∈ (testYJet y).p.carrier := by
  have h := testYBox_middle hy
  obtain ⟨hb, hd⟩ := mem_testYBox M y
  obtain ⟨q, hm⟩ := exists_middle_curvature P hd
  have hj := mem_gj (m := .middle) P hs hq h.grid h.bounds hb hm
  exact ⟨hj.value, hj.slope⟩

variable (M) in
structure ExitVal.Input.Bounds (z : ExitVal.Input)
    (f : ℝ → ℝ) (A Y Φ : ExitInterval) (j : Jet) : Prop where
  guards : z.Guards
  fields : ∀ a ∈ A.carrier ∩ J, ∀ φ ∈ Φ.carrier, ∀ b ∈ Y.carrier ∩ J,
    ∀ G ∈ j.v.carrier, ∀ g ∈ j.p.carrier, z.Encloses C a (f a) φ b G g

theorem ExitVal.Input.Bounds.mem_test
    (h : z.Bounds M f A (testYBox y) Φ (testYJet y))
    (ha : w.A ∈ A.carrier ∩ J) (he : f w.A = w.f) (hφ : w.φ ∈ Φ.carrier)
    (hu : u ∈ U.carrier) {g : ℝ} (hv : D.G (testY T y.mid) ∈ (testYJet y).v.carrier)
    (hg : g ∈ (testYJet y).p.carrier) :
    (z.eval (testYJet y) U).Contains D w C u (testY T y.mid) g := by
  have e := h.fields _ ha _ hφ _ (mem_testYBox M y) _ hv _ hg
  rw [he] at e
  exact e.mem_eval h.guards (mem_cBox M) hv hu

namespace Compare

def ofExit (A y Φ U V : ExitInterval) (z m : ExitVal.Input) : Compare :=
  let j := testYJet y
  ⟨A, Φ, U, V, z.eval j U, m.eval j (point U.mid)⟩

variable (M) in
theorem angle_mid_mem (hm : ParameterMidpointTest tBox.hi fBox.lo A.mid) :
    A.mid ∈ J :=
  ⟨(mem_tBox M.ha0_root).2.trans hm.1, hm.2.trans (mem_fBox M.ha0_root).1⟩

def segment (Φ U : ExitInterval) (x₀ x : ℝ) (hf : IsExitInverse T f)
    (hm : A.mid ∈ J) (hw : w.A ∈ J) (he : f w.A = w.f) : GapSegment w u x :=
  GapSegment.of_exit Φ.mid U.mid x₀ f (by linarith [M.hr0_bounds.1]) hm hw he hf.df

private theorem center_coord (I : ExitInterval) (a : ℝ) :
    SignChanges.coord I.mid (a - I.mid) 0 ∈ (point I.mid).carrier := by
  rw [SignChanges.coord, zero_mul, add_zero]
  exact mem_point _

private theorem segment_coord {I : ExitInterval} {a q : ℝ} (ha : a ∈ I.carrier)
    (hq : q ∈ Icc (0 : ℝ) 1) : SignChanges.coord I.mid (a - I.mid) q ∈ I.carrier :=
  coord_mapsTo (convex_Icc _ _) (mid_spec (ha.1.trans ha.2)).1 ha hq

theorem encloses_of_exit (hf : IsExitInverse T f) (hw : w.A ∈ J) (he : f w.A = w.f)
    (h₀ : A.mid ∈ J) (ha : w.A ∈ A.carrier) (hφ : w.φ ∈ Φ.carrier)
    (hu : u ∈ U.carrier) (ht : v ∈ V.carrier)
    (hy : y.OnGrid) (hs : Steps) (hq : CurvatureChecks)
    (hG : D.G (testY T y.mid) = profileG P (testY T y.mid))
    (hz : z.Bounds M f A (testYBox y) Φ (testYJet y))
    (hm : m.Bounds M f (point A.mid) (testYBox y) (point Φ.mid) (testYJet y))
    (x₀ x : ℝ) :
    (ofExit A y Φ U V z m).Encloses (segment (u := u) Φ U x₀ x hf h₀ hw he) D C
      (testY T y.mid) (middleGSlope P (testY T y.mid)) v := by
  let S : GapSegment w u x := segment Φ U x₀ x hf h₀ hw he
  have hA : MapsTo S.A (Icc 0 1) J := coord_mapsTo (convex_Icc _ _) h₀ hw
  have hF (q : ℝ) : f (S.point q).A = (S.point q).f := rfl
  obtain ⟨hval, hg⟩ := mem_testYJet P hs hq hy
  rw [← hG] at hval
  refine ⟨ha, hφ, hu, ht, rfl, rfl, rfl, ?_, ?_⟩
  · have hc := hm.mem_test (w := S.point 0) ⟨center_coord A w.A, hA (left_mem_Icc.mpr zero_le_one)⟩
      (hF 0) (center_coord Φ w.φ) (center_coord U u) hval hg
    exact hc.value
  · intro q hq'
    have hb := hz.mem_test (w := S.point q) ⟨segment_coord ha hq', hA hq'⟩ (hF q)
      (segment_coord hφ hq') (segment_coord hu hq') hval hg
    exact ⟨hb.angle, hb.orientation, hb.trial⟩

end Compare

end

end DelaunayDirect.SignChanges.ProfileGrid
