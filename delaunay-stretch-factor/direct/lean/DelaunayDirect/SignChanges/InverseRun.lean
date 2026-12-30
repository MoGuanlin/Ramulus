import DelaunayDirect.SignChanges.ActivityState

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

variable {M : MatchingRootBounds} {f : ℝ → ℝ} {A I Q E : ExitInterval}
  {q e y a : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)

namespace InverseRun

def sample (I : ExitInterval) := TrigPoint.scpt TrigPoint.smallsc (units I.mid)

theorem sample_eq (I : ExitInterval) : (point I.mid).trig = sample I := by
  rw [trig, mid_point, sc_point]
  rfl

theorem sample_contains (hg : I.OnGrid) (hm : |I.mid| ≤ 8) :
    (sample I).Contains I.mid := by
  rw [← sample_eq]
  exact hg.midPoint.trig_contains (by rwa [mid_point]) (mem_point _)

def loop (Q E I : ExitInterval) : ℕ → ExitInterval
  | 0 => I
  | n + 1 =>
    let J := loop Q E I n
    J.inverseStep Q E (sample J)

theorem loop_succ (Q E I : ExitInterval) (n : ℕ) :
    let J := loop Q E I n
    let z := point J.mid
    loop Q E I (n + 1) = J.inter (z.add
      ((((Q.sub z).sub z.sn).add E).roundedDivPos ((point 1).add J.cs))) := by
  simp only [sn, sample_eq]
  rfl

theorem loop_grid (Q E : ExitInterval) (hg : I.OnGrid) (n : ℕ) :
    (loop Q E I n).OnGrid := by
  induction n with
  | zero => exact hg
  | succ n ih => exact ih.inter (ih.midPoint.add (OnGrid.outward _))

theorem loop_steps (hg : I.OnGrid) (hl : 0 ≤ I.lo) (hu : I.hi ≤ 7 / 8)
    (hy : y ∈ I.carrier) (hq : q ∈ Q.carrier) (he : e ∈ E.carrier)
    (eq : y + sin y = q + e) (n : ℕ) :
    InverseSteps Q E I n (loop Q E I n) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    have hj := ih.retain hy hq he eq
    have ho := hj.1.trans hj.2
    have low := hl.trans ih.shrink.1
    have high := ih.shrink.2.trans hu
    have hm := (mid_spec ho).1
    have hr : |(loop Q E I n).mid| ≤ 8 := by
      rw [abs_of_nonneg (low.trans hm.1)]
      exact (hm.2.trans high).trans (by norm_num)
    have hJ := loop_grid Q E hg n
    exact ih.step_sc ho (sample_contains hJ hr) (hJ.exit_divisor low ho high)

def initial := (point 0).hull tBox

theorem zero_grid : (point 0).OnGrid := ⟨0, 0, by norm_num [point, raw, grid]⟩

theorem initial_grid : initial.OnGrid := zero_grid.hull ⟨_, _, tBox_raw⟩

theorem initial_limits : 0 ≤ initial.lo ∧ initial.hi ≤ 7 / 8 := by
  rw [initial, tBox_raw]
  norm_num [hull, point, raw, grid]

def rhs (A : ExitInterval) := (testYBox A).sub (testYBox A).sn

def centered (A : ExitInterval) := loop (rhs A) (point 0) initial 6

def displacement (A : ExitInterval) := (point 0).hull (A.sub (testYBox A))

def enlarged (A : ExitInterval) := A.hull (testYBox A)

def restart (A : ExitInterval) := ((centered A).add (displacement A)).inter initial

def correction (A : ExitInterval) := (displacement A).roundedMul (State.omega (enlarged A))

theorem restart_grid (hg : MiddleGrid A) : (restart A).OnGrid := by
  have hj := loop_grid (rhs A) (point 0) initial_grid 6
  have hd := zero_grid.hull (hg.grid.sub (testYBox_middle hg.grid).grid)
  exact (hj.add hd).inter initial_grid

theorem restart_limits (A : ExitInterval) :
    0 ≤ (restart A).lo ∧ (restart A).hi ≤ 7 / 8 :=
  ⟨initial_limits.1.trans (le_max_right _ _), (min_le_right _ _).trans initial_limits.2⟩

private theorem limits (hg : MiddleGrid A) : (sym 8).Covers A := by
  refine ⟨le_trans ?_ hg.bounds.1, hg.bounds.2.trans ?_⟩ <;>
    rw [tBox_raw, fBox_raw] <;> norm_num [sym, hull, raw, grid]

theorem samples (hg : MiddleGrid A) (ha : a ∈ A.carrier) {b : ℝ}
    (hb : b ∈ (testYBox A).carrier) :
    (sample (testYBox A)).Contains (testYBox A).mid ∧
      (sample (enlarged A).half).Contains (enlarged A).half.mid := by
  have hB := testYBox_middle hg.grid
  have hH : (sym 8).Covers (enlarged A) :=
    ⟨le_min (limits hg).1 (limits hB).1, max_le (limits hg).2 (limits hB).2⟩
  have hz : a ∈ (enlarged A).carrier := hull_covers ha hb left_mem_uIcc
  have hh := mem_half hz
  have hm := (mid_spec (hh.1.trans hh.2)).1
  exact ⟨sample_contains hB.grid (abs_le.mpr ((limits hB).subset (mid_spec (hb.1.trans hb.2)).1)),
    sample_contains (OnGrid.outward _) ((abs_le.mpr ((State.half_limits hH).subset hm)).trans
      (by norm_num))⟩

theorem steps (hf : IsExitInverse T f) (hg : MiddleGrid A) (ho : A.lo ≤ A.hi) :
    InverseSteps (rhs A) (point 0) initial 6 (centered A) ∧
    InverseSteps (rhs A) (correction A) (restart A) 2
      (loop (rhs A) (correction A) (restart A) 2) := by
  let b := testY T A.mid
  obtain ⟨hb, hp⟩ := mem_testYBox M A
  have ha := (mid_spec ho).1
  obtain ⟨hs, hw⟩ := samples hg ha hb
  have hq : b - sin b ∈ (rhs A).carrier := mem_sub hb (mem_sc hs hb).1
  have hy : f b ∈ initial.carrier :=
    hull_covers (mem_point 0) (mem_tBox M.ha0_root)
      (mem_uIcc_of_le (hf.value b hp).1.le (hf.value b hp).2)
  have eq : f b + sin (f b) = b - sin b + 0 := by rw [hf.equation b hp, add_zero]
  have six := loop_steps initial_grid initial_limits.1 initial_limits.2 hy hq (mem_point 0) eq 6
  have hj : f b ∈ (centered A).carrier := six.retain hy hq (mem_point 0) eq
  have hd : 0 ∈ (displacement A).carrier :=
    hull_covers (mem_point 0) (mem_sub ha hb) left_mem_uIcc
  have hstart : f b ∈ (restart A).carrier := by
    have h := mem_add hj hd
    rw [add_zero] at h
    exact mem_inter h hy
  have hz : b ∈ (enlarged A).carrier := hull_covers ha hb right_mem_uIcc
  have he : 0 ∈ (correction A).carrier := by
    have h := mem_roundedMul hd (mem_omc hw hz)
    rw [zero_mul] at h
    exact h
  exact ⟨six, loop_steps (restart_grid hg) (restart_limits A).1 (restart_limits A).2
    hstart hq he eq 2⟩

end InverseRun

open InverseRun

def fFor (A : ExitInterval) := loop (rhs A) (correction A) (restart A) 2

theorem gridInverse (hf : IsExitInverse T f) (hg : MiddleGrid A) (ho : A.lo ≤ A.hi) :
    GridInverse A (fFor A) := by
  obtain ⟨hs, hw⟩ := samples hg (mid_spec ho).1 (mem_testYBox M A).1
  obtain ⟨six, two⟩ := steps hf hg ho
  exact ⟨FFor.of_sc (sample (testYBox A)) (sample (enlarged A).half) hs hw six two,
    loop_grid _ _ (restart_grid hg) 2⟩

theorem mem_fFor (hf : IsExitInverse T f) (hg : MiddleGrid A)
    (ha : a ∈ A.carrier ∩ Icc T F) : f a ∈ (fFor A).carrier :=
  (gridInverse hf hg (ha.1.1.trans ha.1.2)).mem hf ha

theorem gridInverse_tBox (hf : IsExitInverse T f) : GridInverse tBox (fFor tBox) := by
  have ht := mem_tBox M.ha0_root
  exact gridInverse hf ⟨⟨_, _, tBox_raw⟩, min_le_left _ _, le_max_left _ _⟩ (ht.1.trans ht.2)

theorem gridInverse_mid (hf : IsExitInverse T f) (hg : MiddleGrid A) (ho : A.lo ≤ A.hi) :
    GridInverse (point A.mid) (fFor (point A.mid)) :=
  gridInverse hf (hg.halves ho).2.1 le_rfl

theorem fFor_bounds (hf : IsExitInverse T f) (hg : MiddleGrid A)
    (hne : (A.carrier ∩ Icc T F).Nonempty) : (exitRanges A (fFor A) (fFor tBox)).Bounds M f := by
  obtain ⟨a, ha⟩ := hne
  exact exit_bounds hf hg (gridInverse hf hg (ha.1.1.trans ha.1.2)) (gridInverse_tBox hf) ⟨a, ha⟩

theorem fFor_pair (hf : IsExitInverse T f) (hg : MiddleGrid A) (ho : A.lo ≤ A.hi)
    (test : ParameterMidpointTest tBox.hi fBox.lo A.mid) :
    A.mid ∈ A.carrier ∩ Icc T F ∧ (exitRanges A (fFor A) (fFor tBox)).Bounds M f ∧
      (exitRanges (point A.mid) (fFor (point A.mid)) (fFor tBox)).Bounds M f :=
  exit_pair hf hg ho test (gridInverse hf hg ho) (gridInverse_mid hf hg ho) (gridInverse_tBox hf)

end

end DelaunayDirect.SignChanges.ProfileGrid
