import DelaunayDirect.SignChanges.ActivityState

namespace DelaunayDirect.SignChanges.ProfileGrid.State

open DirectModel Real Set ExitInterval

noncomputable section

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

variable {x : Exit} {j : Jet} {Y Φ : ExitInterval} {a p : ℝ}

def jp (x : Exit) := (x.s +ᵢ x.v *ᵢ x.j.square) /ᵢ (point 1 +ᵢ x.w)

def kp (x : Exit) :=
  x.s *ᵢ (x.v *ᵢ (point 1 -ᵢ x.j.square) +ᵢ x.w *ᵢ jp x)

def lp (x : Exit) :=
  (x.c *ᵢ x.v +ᵢ x.s *ᵢ x.w *ᵢ x.j) *ᵢ (point 1 -ᵢ x.j) -ᵢ x.s *ᵢ x.v *ᵢ jp x

theorem mem_jp (e : x.Encloses a p) (hd : 0 < (point 1 +ᵢ x.w).lo) :
    exitJ' a p (exitJ a p) ∈ (jp x).carrier :=
  mem_roundedDivPos (mem_add e.sine (mem_roundedMul e.sin_f (mem_square e.slope)))
    (mem_add (mem_point 1) e.cos_f) hd

theorem mem_kp (e : x.Encloses a p) (hd : 0 < (point 1 +ᵢ x.w).lo) :
    let t := exitJ a p
    sin a * (sin p * (1 - t ^ 2) + cos p * exitJ' a p t) ∈ (kp x).carrier :=
  mem_roundedMul e.sine (mem_add
    (mem_roundedMul e.sin_f (mem_sub (mem_point 1) (mem_square e.slope)))
    (mem_roundedMul e.cos_f (mem_jp e hd)))

theorem mem_lp (e : x.Encloses a p) (hd : 0 < (point 1 +ᵢ x.w).lo) :
    let t := exitJ a p
    (cos a * sin p + sin a * cos p * t) * (1 - t) - sin a * sin p * exitJ' a p t ∈
      (lp x).carrier := by
  have h := mem_add (mem_roundedMul e.cosine e.sin_f)
    (mem_roundedMul (mem_roundedMul e.sine e.cos_f) e.slope)
  exact mem_sub (mem_roundedMul h (mem_sub (mem_point 1) e.slope))
    (mem_roundedMul (mem_roundedMul e.sine e.sin_f) (mem_jp e hd))

def DA (x : Exit) (j : Jet) := (kp x *ᵢ j.v -ᵢ lp x *ᵢ j.p).twice
def Dy (x : Exit) (j : Jet) := (x.k *ᵢ j.p -ᵢ x.l *ᵢ j.q).twice

structure Partials where
  DA : ExitInterval
  Dy : ExitInterval
  HA : ExitInterval
  Hy : ExitInterval
  Hp : ExitInterval

def partials (x : Exit) (Y Φ : ExitInterval) (j : Jet) : Partials :=
  let z := input x Y Φ j
  let st := cBox *ᵢ z.θ.s
  ⟨DA x j, Dy x j, DA x j +ᵢ st *ᵢ z.α *ᵢ z.φ.s, Dy x j +ᵢ st *ᵢ z.φ.s,
    cBox *ᵢ (z.θ.s *ᵢ z.φ.s -ᵢ z.om *ᵢ z.φ.c)⟩

variable {u v q φ : ℝ} {S : ExitSegment u v}

structure Partials.Encloses (d : Partials) (S : ExitSegment u v) (C φ q : ℝ) : Prop where
  baseAngle : S.DA q ∈ d.DA.carrier
  baseExit : S.Dy q ∈ d.Dy.carrier
  angle : S.HA C φ q ∈ d.HA.carrier
  exit : S.Hy C φ q ∈ d.Hy.carrier
  orientation : S.Hφ C φ q ∈ d.Hp.carrier

theorem mem_DA (e : x.Encloses (S.A q) (S.f q)) (hd : 0 < (point 1 +ᵢ x.w).lo)
    (hv : S.G q ∈ j.v.carrier) (hg : S.g q ∈ j.p.carrier) :
    S.DA q ∈ (DA x j).carrier :=
  mem_twice (mem_sub (mem_roundedMul (mem_kp e hd) hv) (mem_roundedMul (mem_lp e hd) hg))

theorem mem_Dy (e : x.Encloses (S.A q) (S.f q))
    (hg : S.g q ∈ j.p.carrier) (hgg : S.gg q ∈ j.q.carrier) :
    S.Dy q ∈ (Dy x j).carrier :=
  mem_twice (mem_sub (mem_roundedMul e.k_mem hg) (mem_roundedMul e.l_mem hgg))

theorem mem_partials_of_input {C : ℝ} (hc : C ∈ cBox.carrier)
    (e : x.Encloses (S.A q) (S.f q)) (hd : 0 < (point 1 +ᵢ x.w).lo)
    (hj : j.Contains (S.G q) (S.g q) (S.gg q))
    (hz : (input x Y Φ j).Encloses C (S.A q) (S.f q) φ (S.y q) (S.G q) (S.g q)) :
    (partials x Y Φ j).Encloses S C φ q := by
  have hA := mem_DA e hd hj.value hj.slope
  have hy := mem_Dy e hj.slope hj.curvature
  have ht := mem_roundedMul hc hz.phase.1
  refine ⟨hA, hy, ?_, mem_add hy (mem_roundedMul ht hz.orientation.1), ?_⟩
  · rw [ExitSegment.HA, mul_right_comm C (1 - S.j q)]
    exact mem_add hA (mem_roundedMul (mem_roundedMul ht hz.speed) hz.orientation.1)
  · exact mem_roundedMul hc (mem_sub (mem_roundedMul hz.phase.1 hz.orientation.1)
      (mem_roundedMul hz.omega hz.orientation.2))

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ} {m : ExitMode}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "R" => P.R_zero
local notation "C" => M.C_circ
local notation "V" => P.V_ext

theorem mem_partials_of_jet (hx : x.Bounds M f) (hy : AngleGrid Y) (hp : AngleGrid Φ)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier)
    (hj : j.Contains (S.G q) (S.g q) (S.gg q)) :
    (partials x Y Φ j).Encloses S C φ q := by
  have e := hx.fields _ ha
  have hz := mem_input hx hy hp ha hφ hb hj.value hj.slope
  rw [he] at e hz
  exact mem_partials_of_input (mem_cBox M) e hx.divisor hj hz

theorem mem_partials (hx : x.Bounds M f) (hs : Steps) (hc : CurvatureChecks)
    (hy : Y.OnGrid) (hY : (modeBox m).Covers Y) (hp : AngleGrid Φ)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier)
    (hm : ModeSlope C T R F V m (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    (partials x Y Φ (gj Y m)).Encloses S C φ q := by
  have hj := mem_gj P hs hc hy hY hb hm
  exact mem_partials_of_jet hx (AngleGrid.of_mode hy hY) hp ha he hb hφ
    (Jet.encloses_some.mp hj)

theorem mem_partials_upper (hx : x.Bounds M f)
    (hy : Y.OnGrid) (hY : (modeBox .upper).Covers Y) (hp : AngleGrid Φ)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier)
    (hm : ModeSlope C T R F V .upper (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    (partials x Y Φ (gj Y .upper)).Encloses S C φ q :=
  mem_partials_of_jet hx (AngleGrid.of_mode hy hY) hp ha he hb hφ
    (Jet.encloses_some.mp (mem_gj_upper P hy hY hb hm))

theorem mem_partials_R (hx : x.Bounds M f) (hs : Steps) (hc : CurvatureChecks)
    (hy : MiddleGrid Y) (hp : AngleGrid Φ)
    (ha : S.A q ∈ x.A.carrier ∩ Icc T F) (he : f (S.A q) = S.f q)
    (hb : S.y q ∈ Y.carrier) (hφ : φ ∈ Φ.carrier) (hr : S.y q = R)
    (hv : S.G q = G_of C V R) (hg : S.g q = C * sin R)
    (hgg : S.gg q ∈ uIcc (C * cos R + deriv (deriv V) R) (C * cos R - 2 * quadScale P)) :
    (partials x Y Φ (gj Y .middle)).Encloses S C φ q := by
  obtain ⟨hl, hu⟩ := mem_Gmid_R P hs hc hy.grid hy.bounds (hr ▸ hb)
  refine mem_partials_of_jet hx (AngleGrid.of_mode (m := .middle) hy.grid hy.bounds)
    hp ha he hb hφ ?_
  rw [hv, hg]
  exact ⟨hl.value, hl.slope, uIcc_subset_Icc hl.curvature hu.curvature hgg⟩

theorem coord_between {z d : ℝ} {K : Set ℝ} (hk : Convex ℝ K)
    (h₀ : z ∈ K) (h₁ : SignChanges.coord z d 1 ∈ K) :
    MapsTo (SignChanges.coord z d) (Icc 0 1) K := by
  have h := coord_mapsTo hk h₀ h₁
  rwa [show SignChanges.coord z d 1 - z = d by simp [SignChanges.coord]] at h

theorem mem_partials_segment {A J J₀ : ExitInterval} {φ₀ : ℝ}
    (hf : IsExitInverse T f) (hg : MiddleGrid A)
    (run : GridInverse A J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks)
    (hy : Y.OnGrid) (hY : (modeBox m).Covers Y) (hp : AngleGrid Φ)
    (ha₀ : S.A₀ ∈ A.carrier ∩ Icc T F) (ha₁ : S.A 1 ∈ A.carrier ∩ Icc T F)
    (hb₀ : S.y₀ ∈ Y.carrier) (hb₁ : S.y 1 ∈ Y.carrier)
    (hφ₀ : φ₀ ∈ Φ.carrier) (hφ₁ : SignChanges.coord φ₀ p 1 ∈ Φ.carrier)
    (he : ∀ q ∈ Icc (0 : ℝ) 1, f (S.A q) = S.f q)
    (hm : ∀ q ∈ Icc (0 : ℝ) 1,
      ModeSlope C T R F V m (S.y q) (S.G q) (S.g q) (some (S.gg q))) :
    ∀ q ∈ Icc (0 : ℝ) 1,
      (partials (exitRanges A J J₀) Y Φ (gj Y m)).Encloses S C (SignChanges.coord φ₀ p q) q := by
  have hx := exit_bounds hf hg run atCut ⟨_, ha₀⟩
  have hA : MapsTo S.A (Icc 0 1) (A.carrier ∩ Icc T F) :=
    coord_between ((convex_Icc _ _).inter (convex_Icc _ _)) ha₀ ha₁
  have hB : MapsTo S.y (Icc 0 1) Y.carrier := coord_between (convex_Icc _ _) hb₀ hb₁
  have hΦ := coord_between (convex_Icc _ _) hφ₀ hφ₁
  intro q hq
  exact mem_partials hx hs hc hy hY hp (hA hq) (he q hq) (hB hq) (hΦ hq) (hm q hq)

end

end DelaunayDirect.SignChanges.ProfileGrid.State
