import DelaunayDirect.SignChanges.ExitRanges

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {A Y Φ : ExitInterval} {x : Exit} {j : Jet} {a b φ G g : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

structure AngleGrid (X : ExitInterval) : Prop where
  grid : X.OnGrid
  bounds : ((point 0).hull piBox).Covers X

theorem AngleGrid.initial : AngleGrid ((point 0).hull piBox) := by
  have hz : (point 0).OnGrid := ⟨0, 0, by norm_num [point, raw, ExitInterval.grid]⟩
  exact ⟨hz.hull ⟨_, _, piBox_raw⟩, le_rfl, le_rfl⟩

theorem AngleGrid.of_mode {m : ExitMode} (hg : Y.OnGrid) (hb : (modeBox m).Covers Y) :
    AngleGrid Y := by
  have h : ((point 0).hull piBox).Covers (modeBox m) := by
    cases m <;> simp only [modeBox, tBox_raw, fBox_raw, piBox_raw] <;>
      norm_num [Covers, hull, point, raw, ExitInterval.grid]
  exact ⟨hg, h.1.trans hb.1, hb.2.trans h.2⟩

theorem AngleGrid.midPoint (h : AngleGrid Φ) (ho : Φ.lo ≤ Φ.hi) :
    AngleGrid (point Φ.mid) :=
  ⟨h.grid.midPoint, h.bounds.subset (mid_spec ho).1⟩

theorem AngleGrid.limits (h : AngleGrid Φ) : 0 ≤ Φ.lo ∧ Φ.hi ≤ 4 := by
  refine ⟨le_trans ?_ h.bounds.1, h.bounds.2.trans ?_⟩ <;>
    rw [piBox_raw] <;> norm_num [hull, point, raw, ExitInterval.grid]

theorem AngleGrid.trig (h : AngleGrid Φ) (hφ : φ ∈ Φ.carrier) : Φ.trig.Contains φ := by
  have hm := (mid_spec (hφ.1.trans hφ.2)).1
  refine h.grid.trig_contains ?_ hφ
  rw [abs_of_nonneg (h.limits.1.trans hm.1)]
  exact (hm.2.trans h.limits.2).trans (by norm_num)

theorem cBox_pos : 0 < cBox.lo := by
  rw [cBox_raw]
  norm_num [raw, grid]

namespace State

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

def r (x : Exit) (Y : ExitInterval) := piBox -ᵢ x.d -ᵢ Y
def theta (x : Exit) (Y Φ : ExitInterval) := r x Y -ᵢ Φ

def omega (Z : ExitInterval) :=
  Z.omc (TrigPoint.scpt TrigPoint.smallsc (units Z.half.mid))

def normal (x : Exit) (Y : ExitInterval) (j : Jet) :=
  (Y -ᵢ x.f).cs.neg +ᵢ x.v.twice *ᵢ j.p /ᵢ cBox

def H₀ (x : Exit) (j : Jet) := (x.k *ᵢ j.v -ᵢ x.l *ᵢ j.p).twice

def input (x : Exit) (Y Φ : ExitInterval) (j : Jet) : ExitVal.Input :=
  let θ := theta x Y Φ
  let om := omega θ
  ⟨x.s, x.c, x.p, r x Y, Φ.trig, θ.trig, om, point 1 -ᵢ x.j, normal x Y j,
    H₀ x j -ᵢ cBox *ᵢ om *ᵢ Φ.sn⟩

theorem r_grid (hx : x.Bounds M f) (hy : Y.OnGrid) : (r x Y).OnGrid :=
  (OnGrid.sub ⟨_, _, piBox_raw⟩ hx.offsetGrid).sub hy

theorem r_limits (hx : x.Bounds M f) (hy : AngleGrid Y) : (sym 4).Covers (r x Y) := by
  have hl : -4 ≤ piBox.lo - aBox.twice.hi - 4 := by
    rw [piBox_raw, aBox_raw]
    norm_num [twice, add, raw, grid]
  have hu : piBox.hi - (tBox.lo - tBox.hi) - 0 ≤ 4 := by
    rw [piBox_raw, tBox_raw]
    norm_num [raw, grid]
  exact ⟨hl.trans (sub_le_sub (sub_le_sub_left hx.offsetLimits.2 _) hy.limits.2),
    (sub_le_sub (sub_le_sub_left hx.offsetLimits.1 _) hy.limits.1).trans hu⟩

theorem theta_limits (hx : x.Bounds M f) (hy : AngleGrid Y) (hp : AngleGrid Φ) :
    (sym 8).Covers (theta x Y Φ) := by
  obtain ⟨hl, hu⟩ := r_limits hx hy
  exact ⟨le_trans (by norm_num [sym]) (sub_le_sub hl hp.limits.2),
    (sub_le_sub hu hp.limits.1).trans (by norm_num [sym])⟩

theorem difference_limits (hx : x.Bounds M f) (hy : AngleGrid Y) :
    (sym 4).Covers (Y -ᵢ x.f) :=
  ⟨le_trans (by norm_num [sym]) (sub_le_sub hy.limits.1 hx.inverseLimits.2),
    (sub_le_sub hy.limits.2 hx.inverseLimits.1).trans (by norm_num [sym])⟩

variable {Z : ExitInterval} {z : ℝ}

theorem half_limits (h : (sym 8).Covers Z) : (sym 4).Covers Z.half := by
  have hl : -8 ≤ Z.lo := h.1
  have hu : Z.hi ≤ 8 := h.2
  have he : down (-8 / 2) = -4 := by norm_num [down, grid]
  change -4 ≤ down (Z.lo / 2) ∧ -down (-(Z.hi / 2)) ≤ 4
  exact ⟨he.ge.trans (down_mono (by linarith)), neg_le.mpr (he.ge.trans (down_mono (by linarith)))⟩

private theorem mid_le {d : ℝ} (h : (sym d).Covers Z) (hz : z ∈ Z.carrier) : |Z.mid| ≤ d :=
  abs_le.mpr (h.subset (mid_spec (hz.1.trans hz.2)).1)

theorem mem_omega (h : (sym 8).Covers Z) (hz : z ∈ Z.carrier) :
    1 - cos z ∈ (omega Z).carrier := by
  have hg : Z.half.OnGrid := OnGrid.outward _
  have hm := mid_le (half_limits h) (mem_half hz)
  have ht := (trigMidpointTest_iff hg).mpr (hm.trans (by norm_num))
  have hp := TrigPoint.mem_scpt (abs_le.mpr ht)
  rw [hg.mid_eq] at hp
  exact mem_omc hp hz

theorem mem_r {p : ℝ} (e : x.Encloses a p) (hb : b ∈ Y.carrier) :
    exitR a p b ∈ (r x Y).carrier := by
  rw [exitR, sub_right_comm]
  exact mem_sub (mem_sub mem_piBox e.offset) hb

theorem mem_theta {p : ℝ} (e : x.Encloses a p) (hb : b ∈ Y.carrier) (hφ : φ ∈ Φ.carrier) :
    exitR a p b - φ ∈ (theta x Y Φ).carrier :=
  mem_sub (mem_r e hb) hφ

theorem mem_normal (hx : x.Bounds M f) (hy : AngleGrid Y) (e : x.Encloses a (f a))
    (hb : b ∈ Y.carrier) (hg : g ∈ j.p.carrier) :
    stationN C (f a) b g ∈ (normal x Y j).carrier := by
  have hd := mem_sub hb e.inverse
  have hm := mid_le (difference_limits hx hy) hd
  have hc := (hy.grid.sub hx.inverseGrid).mem_cs (hm.trans (by norm_num)) hd
  exact mem_add (mem_neg hc)
    (mem_roundedDivPos (mem_roundedMul (mem_twice e.sin_f) hg) (mem_cBox M) cBox_pos)

theorem mem_H₀ {p : ℝ} (e : x.Encloses a p) (hv : G ∈ j.v.carrier) (hg : g ∈ j.p.carrier) :
    stationBase a p (exitJ a p) G g ∈ (H₀ x j).carrier :=
  mem_twice (mem_sub (mem_roundedMul e.k_mem hv) (mem_roundedMul e.l_mem hg))

theorem mem_input (hx : x.Bounds M f) (hy : AngleGrid Y) (hp : AngleGrid Φ)
    (ha : a ∈ x.A.carrier ∩ Icc T F) (hφ : φ ∈ Φ.carrier) (hb : b ∈ Y.carrier)
    (hv : G ∈ j.v.carrier) (hg : g ∈ j.p.carrier) :
    (input x Y Φ j).Encloses C a (f a) φ b G g := by
  have e := hx.fields a ha
  have hθ := mem_theta e hb hφ
  have hl := theta_limits hx hy hp
  have ht := ((r_grid hx hy.grid).sub hp.grid).trig_contains (mid_le hl hθ) hθ
  have ho := mem_omega hl hθ
  have hsc := hp.trig hφ
  have hH := mem_sub (mem_H₀ e hv hg) (mem_roundedMul (mem_roundedMul (mem_cBox M) ho) hsc.1)
  exact ⟨e.sine, e.cosine, e.ratio, mem_r e hb, hsc, ht, ho,
    mem_sub (mem_point 1) e.slope, mem_normal hx hy e hb hg, hH⟩

theorem guards (hx : x.Bounds M f) (hy : AngleGrid Y) (ha : a ∈ x.A.carrier ∩ Icc T F)
    (hb : b ∈ Y.carrier) (Φ : ExitInterval) (j : Jet) : (input x Y Φ j).Guards := by
  have hg := r_grid hx hy.grid
  have hm := mid_le (r_limits hx hy) (mem_r (hx.fields a ha) hb)
  exact ExitVal.Input.guards_of_lower hx.sineLower hg
    ((trigMidpointTest_iff hg).mpr (hm.trans (by norm_num)))

theorem bounds (hx : x.Bounds M f) (hy : MiddleGrid Y) (hp : AngleGrid Φ)
    (ha : a ∈ x.A.carrier ∩ Icc T F) (hb : b ∈ Y.carrier) (j : Jet) :
    (input x Y Φ j).Bounds M f x.A Y Φ j := by
  have h := AngleGrid.of_mode (m := .middle) hy.grid hy.bounds
  refine ⟨guards hx h ha hb Φ j, ?_⟩
  intro a' ha' φ' hφ b' hb' G' hv g' hg
  exact mem_input hx h hp ha' hφ hb'.1 hv hg

end State

namespace Compare

variable {y U V J Jm J₀ : ExitInterval} {D : Candidates} {w : FacePoint} {u v : ℝ}

def ofState (A y Φ U V J Jm J₀ : ExitInterval) : Compare :=
  let Y := testYBox y
  let j := testYJet y
  ofExit A y Φ U V (State.input (exitRanges A J J₀) Y Φ j)
    (State.input (exitRanges (point A.mid) Jm J₀) Y (point Φ.mid) j)

theorem encloses_of_state (hf : IsExitInverse T f) (hw : w.A ∈ Icc T F) (he : f w.A = w.f)
    (ha : w.A ∈ A.carrier) (hφ : w.φ ∈ Φ.carrier) (hu : u ∈ U.carrier) (ht : v ∈ V.carrier)
    (hg : MiddleGrid A) (hp : AngleGrid Φ) (hy : y.OnGrid)
    (test : ParameterMidpointTest tBox.hi fBox.lo A.mid)
    (run : GridInverse A J) (center : GridInverse (point A.mid) Jm) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hq : CurvatureChecks)
    (hG : D.G (testY T y.mid) = profileG P (testY T y.mid)) (x₀ x : ℝ) :
    (ofState A y Φ U V J Jm J₀).Encloses
      (segment (u := u) Φ U x₀ x hf (angle_mid_mem M test) hw he) D C
      (testY T y.mid) (middleGSlope P (testY T y.mid)) v := by
  obtain ⟨hm, hz, hc⟩ := exit_pair hf hg (ha.1.trans ha.2) test run center atCut
  have hY := testYBox_middle hy
  have hb := (mem_testYBox M y).1
  have hfull := State.bounds hz hY hp hm hb (testYJet y)
  have hmid := State.bounds hc hY (hp.midPoint (hφ.1.trans hφ.2))
    ⟨mem_point A.mid, hm.2⟩ hb (testYJet y)
  exact encloses_of_exit hf hw he hm.2 ha hφ hu ht hy hs hq hG hfull hmid x₀ x

end Compare

end

end DelaunayDirect.SignChanges.ProfileGrid
