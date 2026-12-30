import DelaunayDirect.SignChanges.ExitCosine
import DelaunayDirect.SignChanges.ProfileValue
import DelaunayDirect.SignChanges.ActivityExitVal

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

structure GridInverse (A J : ExitInterval) : Prop where
  run : FFor tBox fBox A J
  grid : J.OnGrid

variable {A J J₀ Jm : ExitInterval} {M : MatchingRootBounds} {f : ℝ → ℝ} {a : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)

theorem GridInverse.limits (h : GridInverse A J) : 0 ≤ J.lo ∧ J.hi ≤ 7 / 8 := by
  refine ⟨le_trans ?_ h.run.clipped.1, h.run.clipped.2.trans ?_⟩ <;>
    rw [tBox_raw] <;> norm_num [hull, point, raw, ExitInterval.grid]

theorem GridInverse.mem (h : GridInverse A J) (hf : IsExitInverse T f)
    (ha : a ∈ A.carrier ∩ Icc T F) : f a ∈ J.carrier :=
  h.run.mem hf (mem_tBox M.ha0_root) (mem_fBox M.ha0_root) ha.2 ha.1

theorem GridInverse.trig (h : GridInverse A J) (hg : MiddleGrid A)
    (ha : a ∈ A.carrier) {b : ℝ} (hb : b ∈ J.carrier) :
    A.trig.Contains a ∧ J.trig.Contains b := by
  have hm := (mid_spec (ha.1.trans ha.2)).1
  have hn := (mid_spec (hb.1.trans hb.2)).1
  have huv : |A.mid| ≤ 8 := (abs_le_mag (hg.bounds.subset hm)).trans (by
    rw [tBox_raw, fBox_raw]; norm_num [mag, hull, raw, ExitInterval.grid])
  have hj : |J.mid| ≤ 8 := by
    rw [abs_of_nonneg (h.limits.1.trans hn.1)]
    exact (hn.2.trans h.limits.2).trans (by norm_num)
  exact ⟨hg.grid.trig_contains huv ha, h.grid.trig_contains hj hb⟩

theorem GridInverse.divisor (h : GridInverse A J) (ho : J.lo ≤ J.hi) :
    0 < ((point 1).add J.cs).lo :=
  h.grid.exit_divisor h.limits.1 ho h.limits.2

theorem GridInverse.offset_hi (h : GridInverse tBox J₀) (A J : ExitInterval) :
    (offsetBox A J J₀).hi ≤ aBox.twice.hi := by
  refine (min_le_right _ _).trans (max_le ?_ le_rfl)
  exact (sub_le_self _ h.limits.1).trans (by
    rw [tBox_raw, aBox_raw]; norm_num [twice, add, raw, ExitInterval.grid])

def physicalS (A : ExitInterval) := A.sn.inter (aBox.hull (point 1))

theorem physicalS_lo (A : ExitInterval) : aBox.lo ≤ (physicalS A).lo := by
  refine (le_min le_rfl ?_).trans (le_max_right _ _)
  rw [aBox_raw]
  norm_num [point, raw, ExitInterval.grid]

theorem physicalS_pos (A : ExitInterval) : 0 < (physicalS A).lo :=
  lt_of_lt_of_le (by rw [aBox_raw]; norm_num [raw, ExitInterval.grid]) (physicalS_lo A)

theorem mem_physicalS (hs : sin a ∈ A.sn.carrier) (ha : a ∈ Icc T F) :
    sin a ∈ (physicalS A).carrier :=
  mem_inter hs (hull_covers (mem_aBox M.ha0_root) (mem_point 1)
    (Icc_subset_uIcc (physical_sine ha)))

structure Exit where
  A : ExitInterval
  s : ExitInterval
  c : ExitInterval
  f : ExitInterval
  v : ExitInterval
  w : ExitInterval
  d : ExitInterval
  p : ExitInterval
  j : ExitInterval
  k : ExitInterval
  l : ExitInterval

local infixl:65 " +ᵢ " => ExitInterval.add
local infixl:65 " -ᵢ " => ExitInterval.sub
local infixl:70 " *ᵢ " => ExitInterval.roundedMul
local infixl:70 " /ᵢ " => ExitInterval.roundedDivPos

def exitRanges (A J J₀ : ExitInterval) : Exit :=
  let s := physicalS A
  let j := ((point 1 -ᵢ A.cs) /ᵢ (point 1 +ᵢ J.cs)).inter ((point 0).hull (point 1))
  ⟨A, s, A.cs, J, J.sn, J.cs, offsetBox A J J₀, J.sn /ᵢ s, j,
    s *ᵢ J.cs *ᵢ j -ᵢ A.cs *ᵢ J.sn, s *ᵢ J.sn *ᵢ (point 1 -ᵢ j)⟩

structure Exit.Encloses (x : Exit) (a b : ℝ) : Prop where
  angle : a ∈ x.A.carrier
  sine : sin a ∈ x.s.carrier
  cosine : cos a ∈ x.c.carrier
  inverse : b ∈ x.f.carrier
  sin_f : sin b ∈ x.v.carrier
  cos_f : cos b ∈ x.w.carrier
  offset : a - b ∈ x.d.carrier
  ratio : sin b / sin a ∈ x.p.carrier
  slope : exitJ a b ∈ x.j.carrier
  k_mem : kappa a b (exitJ a b) ∈ x.k.carrier
  l_mem : ell a b (exitJ a b) ∈ x.l.carrier

theorem mem_exit (hf : IsExitInverse T f) (hg : MiddleGrid A)
    (run : GridInverse A J) (atCut : GridInverse tBox J₀) (ha : a ∈ A.carrier ∩ Icc T F) :
    (exitRanges A J J₀).Encloses a (f a) := by
  have hb := run.mem hf ha
  obtain ⟨hA, hJ⟩ := run.trig hg ha.1 hb
  have hs := mem_physicalS (A := A) hA.1 ha.2
  have hd := mem_offsetBox hf ha.2 ha.1 run.run atCut.run
  have hp := mem_roundedDivPos hJ.1 hs (physicalS_pos A)
  have hq := mem_roundedDivPos (mem_sub (mem_point 1) hA.2) (mem_add (mem_point 1) hJ.2)
    (run.divisor (hb.1.trans hb.2))
  have hj := ExitInterval.mem_inter hq (hull_covers (mem_point 0) (mem_point 1)
    (Icc_subset_uIcc (hf.slope a ha.2)))
  exact ⟨ha.1, hs, hA.2, hb, hJ.1, hJ.2, hd, hp, hj,
    mem_sub (mem_roundedMul (mem_roundedMul hs hJ.2) hj) (mem_roundedMul hA.2 hJ.1),
    mem_roundedMul (mem_roundedMul hs hJ.1) (mem_sub (mem_point 1) hj)⟩

variable (M) in
structure Exit.Bounds (x : Exit) (f : ℝ → ℝ) : Prop where
  sineLower : aBox.lo ≤ x.s.lo
  sinePos : 0 < x.s.lo
  divisor : 0 < ((point 1).add x.w).lo
  inverseGrid : x.f.OnGrid
  inverseLimits : 0 ≤ x.f.lo ∧ x.f.hi ≤ 7 / 8
  offsetGrid : x.d.OnGrid
  offsetLimits : tBox.lo - tBox.hi ≤ x.d.lo ∧ x.d.hi ≤ aBox.twice.hi
  fields : ∀ a ∈ x.A.carrier ∩ Icc T F, x.Encloses a (f a)

theorem exit_bounds (hf : IsExitInverse T f) (hg : MiddleGrid A)
    (run : GridInverse A J) (atCut : GridInverse tBox J₀)
    (hne : (A.carrier ∩ Icc T F).Nonempty) : (exitRanges A J J₀).Bounds M f := by
  obtain ⟨a, ha⟩ := hne
  have hb := run.mem hf ha
  exact ⟨physicalS_lo A, physicalS_pos A, run.divisor (hb.1.trans hb.2), run.grid, run.limits,
    offsetBox_onGrid hg.grid run.grid atCut.grid, ⟨offsetBox_lo A J atCut.run, atCut.offset_hi A J⟩,
    fun _ => mem_exit hf hg run atCut⟩

theorem exit_pair (hf : IsExitInverse T f) (hg : MiddleGrid A) (ho : A.lo ≤ A.hi)
    (test : ParameterMidpointTest tBox.hi fBox.lo A.mid)
    (run : GridInverse A J) (center : GridInverse (point A.mid) Jm)
    (atCut : GridInverse tBox J₀) :
    A.mid ∈ A.carrier ∩ Icc T F ∧ (exitRanges A J J₀).Bounds M f ∧
      (exitRanges (point A.mid) Jm J₀).Bounds M f := by
  obtain ⟨hm, hmGrid, _⟩ := hg.halves ho
  have h := Compare.angle_mid_mem M test
  exact ⟨⟨hm, h⟩, exit_bounds hf hg run atCut ⟨_, hm, h⟩,
    exit_bounds hf hmGrid center atCut ⟨_, mem_point _, h⟩⟩

end

end DelaunayDirect.SignChanges.ProfileGrid
