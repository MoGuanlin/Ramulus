import DelaunayDirect.SignChanges.ProfileFreeze

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

namespace ExitInterval

def scale (a : ℝ) (I : ExitInterval) : ExitInterval :=
  if a < 0 then ⟨I.hi * a, I.lo * a⟩ else ⟨I.lo * a, I.hi * a⟩

theorem mem_scale {I : ExitInterval} {x : ℝ} (a : ℝ) (hx : x ∈ I.carrier) :
    a * x ∈ (scale a I).carrier := by
  rw [mul_comm, scale]
  split
  · exact ⟨mul_le_mul_of_nonpos_right hx.2 (by order), mul_le_mul_of_nonpos_right hx.1 (by order)⟩
  · exact ⟨mul_le_mul_of_nonneg_right hx.1 (by order), mul_le_mul_of_nonneg_right hx.2 (by order)⟩

end ExitInterval

theorem GapSegment.atX_center {w : FacePoint} {u z : ℝ} (S : GapSegment w u z)
    (he : S.z₀ = z) (x : ℝ) : (S.atX x).z₀ = z := he

namespace ProfileGrid

structure ExitVal where
  L : ExitInterval
  LA : ExitInterval
  Lφ : ExitInterval
  Lu : ExitInterval

structure Compare where
  A : ExitInterval
  Φ : ExitInterval
  U : ExitInterval
  V : ExitInterval
  a : ExitVal
  b : ExitVal

namespace Compare

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul

def height (ι : ℝ) (Φ U V : ExitInterval) :=
  V.cs *ᵢ Φ.cs +ᵢ scale ι V.sn *ᵢ U

theorem mem_height {Φ U V : ExitInterval} {φ u v : ℝ} (ι : ℝ)
    (hφ : Φ.trig.Contains φ) (hu : u ∈ U.carrier) (hv : V.trig.Contains v) :
    cos v * cos φ + ι * sin v * u ∈ (height ι Φ U V).carrier :=
  mem_add (mem_roundedMul hv.2 hφ.2) (mem_roundedMul (mem_scale ι hv.1) hu)

variable (B : Compare)

def K (ι : ℝ) :=
  B.V.sn *ᵢ B.b.L -ᵢ scale ι (B.V -ᵢ pBox +ᵢ cBox *ᵢ B.V.cs *ᵢ (point B.Φ.mid).sn)

def dl := B.V.sn *ᵢ B.a.LA *ᵢ (B.A -ᵢ point B.A.mid)
def dp (ι : ℝ) := B.V.sn *ᵢ B.a.Lφ -ᵢ scale ι cBox *ᵢ B.V.cs *ᵢ B.Φ.cs
def du := B.V.sn *ᵢ B.a.Lu

def value (ι : ℝ) (m : Freeze) :=
  let hm := height ι (point B.Φ.mid) (point B.U.mid) B.V
  B.K ι -ᵢ scale ι m.k +ᵢ scale ι cBox *ᵢ hm *ᵢ (phaseBox (point B.Φ.mid) B.V m.x).sn

def gp (ι : ℝ) (g : Freeze) :=
  let θ := phaseBox B.Φ B.V g.x
  B.dp ι +ᵢ scale ι cBox *ᵢ
    (B.V.cs.neg *ᵢ B.Φ.sn *ᵢ θ.sn +ᵢ height ι B.Φ B.U B.V *ᵢ θ.cs)

def gu (g : Freeze) := B.du +ᵢ cBox *ᵢ B.V.sn *ᵢ (phaseBox B.Φ B.V g.x).sn

def gx (ι : ℝ) (g : Freeze) :=
  scale (-ι) (g.p +ᵢ cBox *ᵢ height ι B.Φ B.U B.V *ᵢ (phaseBox B.Φ B.V g.x).cs)

theorem gx_one (g : Freeze) : B.gx 1 g = (tiltedSlopeBox B.Φ B.U B.V g).neg := by
  have hp (I : ExitInterval) : scale 1 I = I := by simp [scale]
  have hn (I : ExitInterval) : scale (-1) I = I.neg := by simp [scale, ExitInterval.neg]
  rw [gx, hn, height, hp]
  rfl

def gap (ι : ℝ) (g m : Freeze) :=
  B.value ι m +ᵢ B.dl +ᵢ B.gp ι g *ᵢ (B.Φ -ᵢ point B.Φ.mid) +ᵢ
    B.gu g *ᵢ (B.U -ᵢ point B.U.mid) +ᵢ B.gx ι g *ᵢ (g.x -ᵢ m.x)

variable {B} {w : FacePoint} {D : Candidates} {u z C Y p v q : ℝ}
  {S : GapSegment w u z} {Q R : ExitInterval}

structure Encloses (B : Compare) (S : GapSegment w u z) (D : Candidates)
    (C Y p v : ℝ) : Prop where
  angle : w.A ∈ B.A.carrier
  orientation : w.φ ∈ B.Φ.carrier
  trial : u ∈ B.U.carrier
  time : v ∈ B.V.carrier
  A₀ : S.A₀ = B.A.mid
  φ₀ : S.φ₀ = B.Φ.mid
  u₀ : S.u₀ = B.U.mid
  center : D.L (S.point 0) C (S.U 0) Y ∈ B.b.L.carrier
  partials : ∀ q ∈ Icc (0 : ℝ) 1,
    D.LA (S.point q) C (S.U q) Y p ∈ B.a.LA.carrier ∧
    (S.point q).Lφ C (S.U q) Y ∈ B.a.Lφ.carrier ∧ (S.point q).Lu C Y ∈ B.a.Lu.carrier

theorem Encloses.atX (e : B.Encloses S D C Y p v) (x : ℝ) :
    B.Encloses (S.atX x) D C Y p v :=
  ⟨e.angle, e.orientation, e.trial, e.time, e.A₀, e.φ₀, e.u₀, e.center, e.partials⟩

theorem mem_value {m : Freeze} (ι : ℝ) (hC : C ∈ cBox.carrier)
    (ht : v ∈ B.V.carrier) (hv : B.V.trig.Contains v)
    (hφ : (point B.Φ.mid).trig.Contains w.φ) (hu : u ∈ (point B.U.mid).carrier)
    (hL : D.L w C u Y ∈ B.b.L.carrier) (hk : D.k v z ∈ m.k.carrier)
    (hθ : (phaseBox (point B.Φ.mid) B.V m.x).trig.Contains (w.φ + sin v - z)) :
    D.gap w C u Y v ι z ∈ (B.value ι m).carrier := by
  have hK := mem_sub (mem_roundedMul hv.1 hL) (mem_scale ι
    (mem_add (mem_sub ht mem_pBox) (mem_roundedMul (mem_roundedMul hC hv.2) hφ.1)))
  have hh := mem_height ι hφ hu hv
  have hs := mem_roundedMul (mem_roundedMul (mem_scale ι hC) hh) hθ.1
  convert! mem_add (mem_sub hK (mem_scale ι hk)) hs using 1
  unfold Candidates.gap
  ring

def CenterCheck (B : Compare) (R : ExitInterval) : Prop :=
  TrigMidpointTest (units (phaseBox (point B.Φ.mid) B.V (freezeAt R B.V).x).mid)

theorem Encloses.mem_center (e : B.Encloses S D C Y p v) (ι : ℝ)
    (hC : C ∈ cBox.carrier) (hi : SlopeInputs Q B.Φ B.V) (hr : MiddleGrid R)
    (test : B.CenterCheck R) (hm : S.z₀ ∈ (freezeAt R B.V).x.carrier)
    (hk : D.k v S.z₀ ∈ (freezeAt R B.V).k.carrier) :
    D.gap (S.point 0) C (S.U 0) Y v ι (S.X 0) ∈ (B.value ι (freezeAt R B.V)).carrier := by
  have hmid := (mid_spec (e.orientation.1.trans e.orientation.2)).1
  have hi' : SlopeInputs R (point B.Φ.mid) B.V :=
    ⟨hr, hi.angle, hi.orientation.midPoint, hi.bounds.subset hmid, test⟩
  have hφ : (S.point 0).φ ∈ (point B.Φ.mid).carrier := by
    simp only [GapSegment.point, GapSegment.φ, SignChanges.coord, zero_mul, add_zero, e.φ₀]
    exact mem_point _
  have hu : S.U 0 ∈ (point B.U.mid).carrier := by
    simp only [GapSegment.U, SignChanges.coord, zero_mul, add_zero, e.u₀]
    exact mem_point _
  rw [show S.X 0 = S.z₀ by simp [GapSegment.X, SignChanges.coord]]
  obtain ⟨hφ', hv, hθ⟩ := hi'.trig hφ e.time hm
  exact mem_value ι hC e.time hv hφ' hu e.center hk hθ

theorem Encloses.mem_gapForm (e : B.Encloses S D C Y p v) (ι : ℝ)
    (hC : C ∈ cBox.carrier) (hi : SlopeInputs Q B.Φ B.V) (hr : MiddleGrid R)
    (test : B.CenterCheck R) (hm : S.z₀ ∈ (freezeAt R B.V).x.carrier)
    (hk : D.k v S.z₀ ∈ (freezeAt R B.V).k.carrier) (hz : z ∈ (freezeAt Q B.V).x.carrier)
    {k' : ℝ → ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hx : S.X q ∈ (freezeAt Q B.V).x.carrier)
    (hp : k' (S.X q) ∈ (freezeAt Q B.V).p.carrier) :
    S.gapForm D C Y p v ι k' q ∈ (B.gap ι (freezeAt Q B.V) (freezeAt R B.V)).carrier := by
  have hval := e.mem_center ι hC hi hr test hm hk
  have hφ : S.φ q ∈ B.Φ.carrier :=
    coord_mapsTo (convex_Icc _ _) (e.φ₀.symm ▸ (mid_spec
      (e.orientation.1.trans e.orientation.2)).1) e.orientation hq
  have hu : S.U q ∈ B.U.carrier :=
    coord_mapsTo (convex_Icc _ _) (e.u₀.symm ▸ (mid_spec
      (e.trial.1.trans e.trial.2)).1) e.trial hq
  obtain ⟨hφ', hv, hθ⟩ := hi.trig hφ e.time hx
  have hh := mem_height ι hφ' hu hv
  obtain ⟨hA, hLφ, hLu⟩ := e.partials q hq
  have hdl := mem_roundedMul (mem_roundedMul hv.1 hA) (mem_sub e.angle (mem_point B.A.mid))
  have hdp := mem_sub (mem_roundedMul hv.1 hLφ)
    (mem_roundedMul (mem_roundedMul (mem_scale ι hC) hv.2) hφ'.2)
  have hdu := mem_roundedMul hv.1 hLu
  have hgp := mem_add hdp (mem_roundedMul (mem_scale ι hC) (mem_add
    (mem_roundedMul (mem_roundedMul (mem_neg hv.2) hφ'.1) hθ.1) (mem_roundedMul hh hθ.2)))
  have hgu := mem_add hdu (mem_roundedMul (mem_roundedMul hC hv.1) hθ.1)
  have hgx := mem_scale (-ι) (mem_add hp (mem_roundedMul (mem_roundedMul hC hh) hθ.2))
  have hpφ := mem_roundedMul hgp (mem_sub e.orientation (mem_point B.Φ.mid))
  have hpu := mem_roundedMul hgu (mem_sub e.trial (mem_point B.U.mid))
  have hpx := mem_roundedMul hgx (mem_sub hz hm)
  simp only [GapSegment.gapForm, GapSegment.gapSlope, e.A₀, e.φ₀, e.u₀, ← add_assoc]
  exact mem_add (mem_add (mem_add (mem_add hval hdl) hpφ) hpu) hpx

theorem Encloses.mem_reflected (e : B.Encloses S D C Y p v) (k' : ℝ → ℝ)
    (hC : C ∈ cBox.carrier) (hi : SlopeInputs Q B.Φ B.V) (test : B.CenterCheck Q)
    (he : S.z₀ = z) (hz : z ∈ (freezeAt Q B.V).x.carrier)
    (hk : D.k v z ∈ (freezeAt Q B.V).k.carrier) {d : ℝ}
    (hp : d ∈ (freezeAt Q B.V).p.carrier) (hq : q ∈ Icc (0 : ℝ) 1) :
    S.gapForm D C Y p v (-1) k' q ∈ (B.gap (-1) (freezeAt Q B.V) (freezeAt Q B.V)).carrier := by
  have h₀ : z - S.z₀ = 0 := sub_eq_zero.mpr he.symm
  have hx : S.X q = z := by rw [GapSegment.X, SignChanges.coord, h₀, mul_zero, add_zero, he]
  have h := e.mem_gapForm (-1) hC hi hi.param test (he.symm ▸ hz) (he.symm ▸ hk) hz
    (k' := fun _ => d) hq (hx.symm ▸ hz) hp
  simpa only [GapSegment.gapForm, GapSegment.gapSlope, h₀, mul_zero] using h

end Compare

variable {M : MatchingRootBounds} {P : ProfileBounds M} {D : Candidates}
  {w : FacePoint} {B : Compare} {Q : ExitInterval} {r₁ v u Y p : ℝ}

local notation "T" => r0_of M.a0
local notation "C" => M.C_circ
local notation "J" => Icc T (π - T)
local notation "X" => frozenX P.beta_ext T r₁ v
local notation "kᵥ'" => derivWithin (D.k v) (D.X v)

theorem mem_gap_piece {a c : ℝ} {x : ℝ → ℝ} (hx : Parametrizes D T v x)
    (S : GapSegment w u (x c)) (he : S.z₀ = x c)
    (hc : c ∈ Q.carrier ∩ J) (ha : a ∈ Q.carrier ∩ J) :
    MapsTo (S.atX (x a)).X (Icc 0 1) (x '' (Q.carrier ∩ J)) := by
  have sub : Q.carrier ∩ J ⊆ J := inter_subset_right
  rw [carrier, Icc_inter_Icc] at sub hc ha ⊢
  exact (S.atX (x a)).X_mem_piece (hx.continuous.mono sub)
    ⟨c, hc, he.symm⟩ (mem_image_of_mem x ha)

theorem FrozenPrice.cover_of_gap (hk : FrozenPrice P r₁ v (D.k v))
    (hx : Parametrizes D T v X) (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (ht : T ≤ v) (hi : SlopeInputs Q B.Φ B.V)
    (ho : Q.lo ≤ Q.hi) (mid : ParameterMidpointTest tBox.hi fBox.lo Q.mid)
    (phase : B.CenterCheck (point Q.mid)) (S : GapSegment w u (X Q.mid))
    (he : S.z₀ = X Q.mid) (e : B.Encloses S D C Y p v)
    (test : GapTest (B.gap 1 (freezeAt Q B.V) (freezeAt (point Q.mid) B.V)).hi) :
    MinimizerCover D w T C u Y v X kᵥ' Q.lo Q.hi := by
  obtain ⟨hm, hx₀, hk₀⟩ := hk.mem_center h hs hq hc hi.param hi.angle e.time ho mid
  have hg := (hi.param.halves ho).2.1
  refine .centered (g := p) hm S he ?_
  intro a ha q hq'
  have hq₀ := Ioo_subset_Icc_self hq'
  obtain ⟨r, hr, hrx⟩ := mem_gap_piece hx S he hm ha hq₀
  have bound (t : ℝ) (ht' : t ∈ Q.carrier ∩ J) :=
    hk.mem_freezeAt hx h hs hq hc ht hi.param hi.angle e.time ht'
  obtain ⟨hxr, _, hpr⟩ := bound r hr
  rw [hrx] at hxr hpr
  rw [← S.atX_center he (X a)] at hx₀ hk₀
  have hb := (e.atX (X a)).mem_gapForm 1 (mem_cBox M) hi hg phase
    hx₀ hk₀ (bound a ha).1 (k' := kᵥ') hq₀ hxr hpr
  exact hb.2.trans test

variable (M) in
def ProbeRange (Q : ExitInterval) : Prop :=
  MiddleGrid Q ∧ (Q.carrier ∩ J).Nonempty

theorem ProbeRange.average {L R : ExitInterval} (hl : ProbeRange M L) (hr : ProbeRange M R) :
    ProbeRange M (L.add R).half := by
  obtain ⟨⟨_, hL⟩, a, ha, ha'⟩ := hl
  obtain ⟨⟨_, hR⟩, b, hb, hb'⟩ := hr
  refine ⟨⟨OnGrid.outward _, ?_⟩, (a + b) / 2, mem_half (mem_add ha hb), ?_⟩
  · obtain ⟨l, r, he⟩ := MiddleGrid.initial.grid
    rw [he] at hL hR ⊢
    change grid l ≤ down ((L.lo + R.lo) / 2) ∧ -down (-((L.hi + R.hi) / 2)) ≤ grid r
    change grid l ≤ L.lo ∧ L.hi ≤ grid r at hL
    change grid l ≤ R.lo ∧ R.hi ≤ grid r at hR
    constructor
    · exact (down_grid l).ge.trans (down_mono (by linarith [hL.1, hR.1]))
    · rw [neg_le, ← grid_neg]
      exact (down_grid (-r)).ge.trans (down_mono (by rw [grid_neg]; linarith [hL.2, hR.2]))
  · exact ⟨by linarith [ha'.1, hb'.1], by linarith [ha'.2, hb'.2]⟩

def upperProbeBox (left : ExitInterval → Bool) : ℕ → ExitInterval → ExitInterval → ExitInterval
  | 0, L, R => (L.add R).half
  | n + 1, L, R =>
    let Q := (L.add R).half
    if left Q then upperProbeBox left n L Q else upperProbeBox left n Q R

theorem ProbeRange.probe (left : ExitInterval → Bool) (n : ℕ) {L R : ExitInterval}
    (hl : ProbeRange M L) (hr : ProbeRange M R) : ProbeRange M (upperProbeBox left n L R) := by
  induction n generalizing L R with
  | zero => exact hl.average hr
  | succ n ih =>
    simp only [upperProbeBox]
    split
    · exact ih hl (hl.average hr)
    · exact ih (hl.average hr) hr

variable (M) in
theorem upper_arguments (left : ExitInterval → Bool) :
    ProbeRange M tBox ∧ ProbeRange M fBox ∧ ProbeRange M (upperProbeBox left 10 tBox fBox) := by
  have ht : T ≤ π - T := by linarith [M.hr0_bounds.2, pi_gt_three]
  have hl : ProbeRange M tBox := ⟨⟨⟨_, _, tBox_raw⟩, min_le_left _ _, le_max_left _ _⟩,
    T, mem_tBox M.ha0_root, left_mem_Icc.mpr ht⟩
  have hr : ProbeRange M fBox := ⟨⟨⟨_, _, fBox_raw⟩, min_le_right _ _, le_max_right _ _⟩,
    π - T, mem_fBox M.ha0_root, right_mem_Icc.mpr ht⟩
  exact ⟨hl, hr, hl.probe left 10 hr⟩

variable {l r a m : ℝ}
local notation "σ" => D.σ T r
local notation "Xσ" => frozenX P.beta_ext T r₁ σ

theorem FrozenPrice.upper_of_gap (hk : FrozenPrice P r₁ σ (D.k σ))
    (hx : Parametrizes D T σ Xσ) (h : IsCrossing P r₁) (hs : Steps) (hq : CurvatureChecks)
    (hc : ClockChecks) (hb : D.b ∈ Ico T π) (hi : SlopeInputs Q B.Φ B.V)
    (phase : B.CenterCheck Q) (ha : a ∈ Q.carrier ∩ J) (S : GapSegment w u (Xσ a))
    (he : S.z₀ = Xσ a) (e : B.Encloses S D C (testY T m) p σ)
    (test : GapTest (B.gap (-1) (freezeAt Q B.V) (freezeAt Q B.V)).hi) :
    TimeLeaf M P D w u l r := by
  have hg := h.mem_freezeAt hs hq hc hi.param hi.angle e.time ha
  have hv : D.k σ (Xσ a) ∈ (freezeAt Q B.V).k.carrier := by
    rw [hk a ha.2]
    exact hg.value
  refine TimeLeaf.upper_of_param (m := m) (g := p) (k' := fun _ => 0) hb hx ha.2 S he ?_
  intro q hq'
  have hm := e.mem_reflected (fun _ => 0) (mem_cBox M) hi phase he hg.coord hv hg.slope
    (Ioo_subset_Icc_self hq')
  exact hm.2.trans test

end ProfileGrid

end

end DelaunayDirect.SignChanges
