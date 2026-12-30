import DelaunayDirect.SignChanges.FaceValue
import DelaunayDirect.SignChanges.StateDerivatives
import DelaunayDirect.SignChanges.StateSegment

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

def ExitSegment.pointAt {a b : ℝ} (S : ExitSegment a b) (φ q : ℝ) : FacePoint :=
  ⟨S.A q, S.f q, S.y q, φ, S.G q, S.g q, some (S.gg q)⟩

namespace ProfileGrid.Face

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

variable (e : Face)

def E0A := (point 1 -ᵢ e.time.cs).neg *ᵢ cBox *ᵢ e.rt.s *ᵢ e.state.α +ᵢ
  e.time.cs.twice *ᵢ e.x.k *ᵢ e.W /ᵢ e.x.s.square

def E0y := (point 1 -ᵢ e.time.cs).neg *ᵢ cBox *ᵢ e.rt.s +ᵢ
  e.time.cs.twice *ᵢ e.x.p *ᵢ (e.g.p +ᵢ e.time.sn *ᵢ e.g.q)

def omegaZA := e.state.om *ᵢ e.time.cs *ᵢ
  (e.time.sn *ᵢ e.state.φ.c -ᵢ e.state.φ.s) /ᵢ e.x.s.square

def EA := e.E0A +ᵢ cBox *ᵢ (e.state.θ.s.neg *ᵢ e.state.α *ᵢ e.Z0 +ᵢ e.omegaZA)
def Ey := e.E0y -ᵢ cBox *ᵢ e.state.θ.s *ᵢ e.Z0
def Ep := cBox *ᵢ (e.state.θ.s.neg *ᵢ e.Z0 +ᵢ
  e.state.om *ᵢ (e.m *ᵢ e.state.φ.c -ᵢ e.n *ᵢ e.state.φ.s))

def sqDiff := e.time.cs.square -ᵢ e.time.sn.square

def Et₀ := e.time.sn.neg *ᵢ (point 1 +ᵢ cBox *ᵢ e.rt.c) +ᵢ
  (point 1 -ᵢ e.time.cs) *ᵢ cBox *ᵢ e.rt.s +ᵢ
  e.x.p.twice *ᵢ (e.time.sn.neg *ᵢ e.g.v +ᵢ e.sqDiff *ᵢ e.g.p)

def Zt := (e.time.cs -ᵢ e.time.sn *ᵢ e.cot) *ᵢ e.state.φ.s +ᵢ
  (e.time.sn.twice.neg *ᵢ e.time.cs -ᵢ e.sqDiff *ᵢ e.cot) *ᵢ e.state.φ.c

def Et := e.Et₀ +ᵢ cBox *ᵢ e.state.om *ᵢ e.Zt

theorem partials_grid :
    e.E0A.OnGrid ∧ e.E0y.OnGrid ∧ e.EA.OnGrid ∧ e.Ey.OnGrid ∧ e.Ep.OnGrid ∧ e.Et.OnGrid := by
  have ha : e.E0A.OnGrid := (OnGrid.outward _).add (OnGrid.outward _)
  have hy : e.E0y.OnGrid := (OnGrid.outward _).add (OnGrid.outward _)
  have ht : e.Et₀.OnGrid :=
    ((OnGrid.outward _).add (OnGrid.outward _)).add (OnGrid.outward _)
  exact ⟨ha, hy, ha.add (OnGrid.outward _), hy.sub (OnGrid.outward _),
    OnGrid.outward _, ht.add (OnGrid.outward _)⟩

variable {a b c t φ q : ℝ} {S : ExitSegment a b}

structure PartialBounds (S : ExitSegment a b) (C t φ q : ℝ) : Prop where
  values : e.Bounds C (S.pointAt φ q) t
  state : (State.partials e.x e.y e.φ e.g).Encloses S C φ q
  baseAngle : S.EA₀ C t q ∈ e.E0A.carrier
  baseExit : S.Ey₀ C t q ∈ e.E0y.carrier
  angle : S.EA C t φ q ∈ e.EA.carrier
  exit : S.Ey C t φ q ∈ e.Ey.carrier
  orientation : S.Eφ C t φ q ∈ e.Ep.carrier
  time : S.Et C t φ q ∈ e.Et.carrier

variable {e}

namespace Bounds

variable (h : e.Bounds c (S.pointAt φ q) t)

include h

theorem mem_E0A : S.EA₀ c t q ∈ e.E0A.carrier := by
  have hv := mem_roundedMul (mem_roundedMul (mem_neg (mem_sub (mem_point 1) h.time.2))
    h.cost) h.shift.1
  have hw := mem_roundedMul (mem_roundedMul (mem_twice h.time.2) h.exit.k_mem) h.mem_W
  exact mem_add (mem_roundedMul hv h.state.speed)
    (mem_roundedDivPos hw (mem_square h.exit.sine) h.guards.square)

theorem mem_E0y (hgg : S.gg q ∈ e.g.q.carrier) : S.Ey₀ c t q ∈ e.E0y.carrier :=
  mem_add (mem_roundedMul (mem_roundedMul (mem_neg (mem_sub (mem_point 1) h.time.2))
    h.cost) h.shift.1) (mem_roundedMul (mem_roundedMul (mem_twice h.time.2) h.exit.ratio)
      (mem_add h.slope (mem_roundedMul h.time.1 hgg)))

theorem mem_omegaZA :
    (1 - cos (S.r q - φ)) * faceZA (S.A q) t φ ∈ e.omegaZA.carrier := by
  rw [faceZA, ← mul_div_assoc, ← mul_assoc]
  have hd := mem_sub (mem_roundedMul h.time.1 h.state.orientation.2) h.state.orientation.1
  exact mem_roundedDivPos (mem_roundedMul (mem_roundedMul h.state.omega h.time.2) hd)
    (mem_square h.exit.sine) h.guards.square

theorem mem_EA : S.EA c t φ q ∈ e.EA.carrier := by
  rw [ExitSegment.EA, neg_mul, mul_comm (1 - S.j q), ← neg_mul]
  have hd := mem_roundedMul (mem_neg h.state.phase.1) h.state.speed
  exact mem_add h.mem_E0A (mem_roundedMul h.cost
    (mem_add (mem_roundedMul hd h.mem_Z0) h.mem_omegaZA))

theorem mem_Ey (hgg : S.gg q ∈ e.g.q.carrier) : S.Ey c t φ q ∈ e.Ey.carrier :=
  mem_sub (h.mem_E0y hgg) (mem_roundedMul (mem_roundedMul h.cost h.state.phase.1) h.mem_Z0)

theorem mem_Ep : S.Eφ c t φ q ∈ e.Ep.carrier := by
  have hz := mem_sub (mem_roundedMul h.mem_m h.state.orientation.2)
    (mem_roundedMul h.mem_n h.state.orientation.1)
  exact mem_roundedMul h.cost (mem_add (mem_roundedMul (mem_neg h.state.phase.1) h.mem_Z0)
    (mem_roundedMul h.state.omega hz))

theorem mem_sqDiff : cos t ^ 2 - sin t ^ 2 ∈ e.sqDiff.carrier :=
  mem_sub (mem_square h.time.2) (mem_square h.time.1)

theorem mem_Et₀ : S.Et₀ c t q ∈ e.Et₀.carrier := by
  have hw := mem_add (mem_point 1) (mem_roundedMul h.cost h.shift.2)
  have hv := mem_roundedMul (mem_roundedMul (mem_sub (mem_point 1) h.time.2) h.cost) h.shift.1
  have hg := mem_add (mem_roundedMul (mem_neg h.time.1) h.value)
    (mem_roundedMul h.mem_sqDiff h.slope)
  exact mem_add (mem_add (mem_roundedMul (mem_neg h.time.1) hw) hv)
    (mem_roundedMul (mem_twice h.exit.ratio) hg)

theorem mem_Zt : faceZt (S.A q) t φ ∈ e.Zt.carrier := by
  rw [faceZt, neg_mul (2 : ℝ)]
  have hm := mem_sub h.time.2 (mem_roundedMul h.time.1 h.mem_cot)
  have hn := mem_sub (mem_roundedMul (mem_neg (mem_twice h.time.1)) h.time.2)
    (mem_roundedMul h.mem_sqDiff h.mem_cot)
  exact mem_add (mem_roundedMul hm h.state.orientation.1)
    (mem_roundedMul hn h.state.orientation.2)

theorem mem_Et : S.Et c t φ q ∈ e.Et.carrier :=
  mem_add h.mem_Et₀ (mem_roundedMul (mem_roundedMul h.cost h.state.omega) h.mem_Zt)

theorem mem_partials (hd : 0 < (point 1 +ᵢ e.x.w).lo) (hgg : S.gg q ∈ e.g.q.carrier) :
    e.PartialBounds S c t φ q :=
  ⟨h, State.mem_partials_of_input h.cost h.exit hd ⟨h.value, h.slope, hgg⟩ h.state,
    h.mem_E0A, h.mem_E0y hgg, h.mem_EA, h.mem_Ey hgg, h.mem_Ep, h.mem_Et⟩

end Bounds

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {x : Exit} {Y Φ I : ExitInterval} {m : ExitMode}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "R" => P.R_zero
local notation "C" => M.C_circ
local notation "V" => P.V_ext

theorem mem_partials_of_jet (hx : e.x.Bounds M f) (hA : MiddleGrid e.x.A)
    (hy : AngleGrid e.y) (hp : AngleGrid e.φ) (hi : MiddleGrid e.time)
    (ha : S.A q ∈ e.x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ e.y.carrier) (hφ : φ ∈ e.φ.carrier) (ht : t ∈ e.time.carrier)
    (hj : e.g.Contains (S.G q) (S.g q) (S.gg q)) :
    e.PartialBounds S C t φ q := by
  have h := bounds_of_jet (e := e) (w := S.pointAt φ q) hx hA hy hp hi ha he hb hφ ht
    hj.value hj.slope
  exact h.mem_partials hx.divisor hj.curvature

theorem mem_partials (hx : x.Bounds M f) (hA : MiddleGrid x.A)
    (hs : Steps) (hc : CurvatureChecks) (hy : Y.OnGrid) (hY : (modeBox m).Covers Y)
    (hp : AngleGrid Φ) (hi : MiddleGrid I) (ha : S.A q ∈ x.A.carrier ∩ Icc T F)
    (he : f (S.A q) = S.f q) (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier) (ht : t ∈ I.carrier)
    (hm : ModeSlope C T R F V m (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    (Face.mk x Y Φ (gj Y m) I).PartialBounds S C t φ q :=
  mem_partials_of_jet hx hA (AngleGrid.of_mode hy hY) hp hi ha he hb hφ ht
    (Jet.encloses_some.mp (mem_gj P hs hc hy hY hb hm))

theorem mem_partials_upper (hx : x.Bounds M f) (hA : MiddleGrid x.A)
    (hy : Y.OnGrid) (hY : (modeBox .upper).Covers Y) (hp : AngleGrid Φ) (hi : MiddleGrid I)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier) (ht : t ∈ I.carrier)
    (hm : ModeSlope C T R F V .upper (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    (Face.mk x Y Φ (gj Y .upper) I).PartialBounds S C t φ q :=
  mem_partials_of_jet hx hA (AngleGrid.of_mode hy hY) hp hi ha he hb hφ ht
    (Jet.encloses_some.mp (mem_gj_upper P hy hY hb hm))

theorem mem_partials_R (hx : x.Bounds M f) (hA : MiddleGrid x.A)
    (hs : Steps) (hc : CurvatureChecks) (hy : MiddleGrid Y) (hp : AngleGrid Φ) (hi : MiddleGrid I)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier) (ht : t ∈ I.carrier) (hr : S.y q = R)
    (hv : S.G q = G_of C V R) (hg : S.g q = C * sin R)
    (hgg : S.gg q ∈ uIcc (C * cos R + deriv (deriv V) R) (C * cos R - 2 * quadScale P)) :
    (Face.mk x Y Φ (gj Y .middle) I).PartialBounds S C t φ q := by
  obtain ⟨hl, hu⟩ := mem_Gmid_R P hs hc hy.grid hy.bounds (hr ▸ hb)
  refine mem_partials_of_jet hx hA (AngleGrid.of_mode (m := .middle) hy.grid hy.bounds)
    hp hi ha he hb hφ ht ?_
  rw [hv, hg]
  exact ⟨hl.value, hl.slope, uIcc_subset_Icc hl.curvature hu.curvature hgg⟩

theorem mem_partials_segment {φ₀ t₀ p d : ℝ}
    (hx : x.Bounds M f) (hA : MiddleGrid x.A) (hs : Steps) (hc : CurvatureChecks)
    (hy : Y.OnGrid) (hY : (modeBox m).Covers Y) (hp : AngleGrid Φ) (hi : MiddleGrid I)
    (ha₀ : S.A₀ ∈ x.A.carrier ∩ Icc T F) (ha₁ : S.A 1 ∈ x.A.carrier ∩ Icc T F)
    (hb₀ : S.y₀ ∈ Y.carrier) (hb₁ : S.y 1 ∈ Y.carrier)
    (hφ₀ : φ₀ ∈ Φ.carrier) (hφ₁ : SignChanges.coord φ₀ p 1 ∈ Φ.carrier)
    (ht₀ : t₀ ∈ I.carrier) (ht₁ : SignChanges.coord t₀ d 1 ∈ I.carrier)
    (he : ∀ q ∈ Icc (0 : ℝ) 1, f (S.A q) = S.f q)
    (hm : ∀ q ∈ Icc (0 : ℝ) 1,
      ModeSlope C T R F V m (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    ∀ q ∈ Icc (0 : ℝ) 1, (Face.mk x Y Φ (gj Y m) I).PartialBounds S C
      (SignChanges.coord t₀ d q) (SignChanges.coord φ₀ p q) q := by
  have hangle : MapsTo S.A (Icc 0 1) (x.A.carrier ∩ Icc T F) :=
    State.coord_between ((convex_Icc _ _).inter (convex_Icc _ _)) ha₀ ha₁
  have hB : MapsTo S.y (Icc 0 1) Y.carrier := State.coord_between (convex_Icc _ _) hb₀ hb₁
  have hΦ := State.coord_between (convex_Icc _ _) hφ₀ hφ₁
  have htime := State.coord_between (convex_Icc _ _) ht₀ ht₁
  intro q hq
  exact mem_partials hx hA hs hc hy hY hp hi (hangle hq) (he q hq) (hB hq) (hΦ hq)
    (htime hq) (hm q hq)

end ProfileGrid.Face

open ProfileGrid

namespace OuterBox

def midFace (B : OuterBox) (m : ExitMode) (Jm J₀ I : ExitInterval) : Face :=
  ⟨exitRanges (point B.angles.mid) Jm J₀, point B.exits.mid, point B.orientations.mid,
    gj (point B.exits.mid) m, point I.mid⟩

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {B : OuterBox} {m : ExitMode} {J Jm J₀ I : ExitInterval}
  {a b p d : ℝ} {S : ExitSegment a b}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

theorem face_partials (hf : IsExitInverse T f) (hg : B.Grid m) (test : B.SmoothMidpoints m)
    (run : GridInverse B.angles J) (center : GridInverse (point B.angles.mid) Jm)
    (atCut : GridInverse tBox J₀) (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I)
    (ha : S.A₀ = B.angles.mid) (hy : S.y₀ = B.exits.mid)
    (hA : S.A 1 ∈ Icc T F) (hb : B.Contains (S.target (coord B.orientations.mid p 1)))
    (ht : coord I.mid d 1 ∈ I.carrier)
    (he : ∀ q ∈ Icc (0 : ℝ) 1, f (S.A q) = S.f q)
    (hm : ∀ q ∈ Icc (0 : ℝ) 1,
      ModeSlope C T P.R_zero F P.V_ext m (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    let φ := coord B.orientations.mid p
    let t := coord I.mid d
    (B.midFace m Jm J₀ I).PartialBounds S C (t 0) (φ 0) 0 ∧
      ∀ q ∈ Icc (0 : ℝ) 1, (B.face m J J₀ I).PartialBounds S C (t q) (φ q) q := by
  have ho := hb.angle.1.trans hb.angle.2
  have hp := hb.orientation.1.trans hb.orientation.2
  obtain ⟨hmid, hx, hx₀⟩ := exit_pair hf hg.angles ho test.angle run center atCut
  obtain ⟨ht₀, hi₀, _⟩ := hi.halves (ht.1.trans ht.2)
  constructor
  · have hzero := left_mem_Icc.mpr (zero_le_one' ℝ)
    have hY : (modeBox m).Covers (point B.exits.mid) := modeBox_covers M m (test.exit_mem M)
    refine Face.mem_partials hx₀ (hg.angles.halves ho).2.1 hs hc hg.exits.midPoint hY
      (hg.orientations.midPoint hp) hi₀ ?_ (he 0 hzero) ?_ ?_ ?_ (hm 0 hzero)
    · rw [ExitSegment.A, coord, zero_mul, add_zero, ha]
      exact ⟨mem_point _, hmid.2⟩
    · rw [ExitSegment.y, coord, zero_mul, add_zero, hy]
      exact mem_point _
    · rw [coord, zero_mul, add_zero]
      exact mem_point _
    · rw [coord, zero_mul, add_zero]
      exact mem_point _
  · have ha₀ : S.A₀ ∈ B.angles.carrier ∩ Icc T F := ha.symm ▸ hmid
    have hb₀ : S.y₀ ∈ B.exits.carrier := by
      rw [hy]
      exact (mid_spec (hb.exit.1.trans hb.exit.2)).1
    exact Face.mem_partials_segment hx hg.angles hs hc hg.exits hg.mode hg.orientations hi
      ha₀ ⟨hb.angle, hA⟩ hb₀ hb.exit (mid_spec hp).1 hb.orientation ht₀ ht he hm

end OuterBox

end

end DelaunayDirect.SignChanges
