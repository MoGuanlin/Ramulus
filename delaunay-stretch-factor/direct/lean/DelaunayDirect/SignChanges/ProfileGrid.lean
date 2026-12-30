import DelaunayDirect.SignChanges.Constants
import DelaunayDirect.SignChanges.TrigInterval

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

def step : ℤ := 2 ^ 44 / 8192
def cells : ℕ := 8560
def coord (j : ℕ) := tBox.add (point (grid (step * j)))
def knot (a : ℝ) (j : ℕ) := r0_of a + j / 8192

theorem grid_step : grid step = 1 / 8192 := by norm_num [step, grid]

theorem displacement (j : ℕ) : grid (step * j) = (j : ℝ) / 8192 := by
  rw [grid, Int.cast_mul, Int.cast_natCast, mul_comm, mul_div_assoc, ← grid, grid_step,
    ← mul_div_assoc, mul_one]

theorem coord_raw (j : ℕ) :
    coord j = raw (14631618052676 + step * j) (14631618052679 + step * j) := by
  rw [coord, tBox_raw]
  exact add_raw _ _ _ _

theorem last_raw : coord cells = raw 33014078079556 33014078079559 := by
  rw [coord_raw]
  rfl

theorem checks :
    (rat 8317 10000).hi < tBox.lo ∧ tBox.hi < (rat 8318 10000).lo ∧
    rBox.hi < fBox.lo ∧ rBox.hi < (coord cells).lo ∧ (coord cells).hi < (rat 204 100).lo := by
  rw [tBox_raw, fBox_raw, rBox_raw, last_raw, rat_raw _ (by decide),
    rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [raw, grid]

variable {a x : ℝ} {j : ℕ} {M : MatchingRootBounds}

theorem mem_coord (ha : IsCosineRoot a) (j : ℕ) : knot a j ∈ (coord j).carrier := by
  rw [coord, displacement]
  exact mem_add (mem_tBox ha) (mem_point _)

theorem start_bounds (ha : IsCosineRoot a) :
    8317 / 10000 < r0_of a ∧ r0_of a < 8318 / 10000 := by
  obtain ⟨hl, hu, _⟩ := checks
  have ht := mem_tBox ha
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using And.intro
    ((mem_rat 8317 10000).2.trans_lt (hl.trans_le ht.1))
    (ht.2.trans_lt (hu.trans_le (mem_rat 8318 10000).1))

theorem root_bounds (P : ProfileBounds M) :
    P.R_zero < π - r0_of M.a0 ∧ P.R_zero < knot M.a0 cells := by
  obtain ⟨_, _, hf, hr, _⟩ := checks
  have h := (mem_rBox P).2
  exact ⟨h.trans_lt (hf.trans_le (mem_fBox M.ha0_root).1),
    h.trans_lt (hr.trans_le (mem_coord M.ha0_root cells).1)⟩

theorem last_lt (ha : IsCosineRoot a) : knot a cells < 204 / 100 := by
  have h := checks.2.2.2.2.trans_le (mem_rat 204 100).1
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using (mem_coord ha cells).2.trans_lt h

theorem knot_zero (a : ℝ) : knot a 0 = r0_of a := by simp [knot]

theorem knot_succ (a : ℝ) (j : ℕ) : knot a (j + 1) = knot a j + grid step := by
  rw [knot, knot, Nat.cast_succ, add_div, add_assoc, grid_step]

theorem knot_strictMono (a : ℝ) : StrictMono (knot a) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [knot_succ, grid_step]
  exact lt_add_of_pos_right _ (by norm_num)

theorem step_subset (ha : IsCosineRoot a) (hj : j < cells) :
    Icc (knot a j) (knot a (j + 1)) ⊆ domExt a := by
  have hm := (knot_strictMono a).monotone
  have hl := hm (Nat.zero_le j)
  rw [knot_zero] at hl
  exact Icc_subset_Icc hl ((hm (Nat.succ_le_of_lt hj)).trans (last_lt ha).le)

theorem mem_segment (ha : IsCosineRoot a) (hx : x ∈ Icc (knot a j) (knot a (j + 1))) :
    x ∈ ((coord j).hull (coord (j + 1))).carrier :=
  hull_covers (mem_coord ha j) (mem_coord ha (j + 1)) (mem_uIcc_of_le hx.1 hx.2)

def index (a x : ℝ) := ⌊(x - r0_of a) * 8192⌋₊

theorem locate (P : ProfileBounds M) (hx : x ∈ Icc (r0_of M.a0) P.R_zero) :
    index M.a0 x < cells ∧
      x ∈ Ico (knot M.a0 (index M.a0 x)) (knot M.a0 (index M.a0 x + 1)) := by
  have h := mul_nonneg (sub_nonneg.mpr hx.1) (by norm_num : (0 : ℝ) ≤ 8192)
  have hu := hx.2.trans_lt (root_bounds P).2
  have hp : (0 : ℝ) < 8192 := by norm_num
  unfold knot at hu ⊢
  rw [index, Nat.floor_lt h]
  refine ⟨(lt_div_iff₀ hp).mp (sub_lt_iff_lt_add'.mpr hu), ?_, ?_⟩
  · exact le_sub_iff_add_le'.mp ((div_le_iff₀ hp).mpr (Nat.floor_le h))
  · rw [Nat.cast_succ]
    exact sub_lt_iff_lt_add'.mp ((lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _))

open TrigPoint

def initialTrig := tBox.sc (scpt smallsc (midIndex 14631618052676 14631618052679))
def initialValue := (cBox.roundedMul initialTrig.c).sub (point 1)

theorem initialTrig_contains (ha : IsCosineRoot a) : initialTrig.Contains (r0_of a) := by
  have ht := mem_tBox ha
  rw [tBox_raw] at ht
  rw [initialTrig, tBox_raw]
  exact smallsc_bounds.mem_sc_raw (by decide) ht

theorem mem_initialValue (P : ProfileBounds M) :
    P.V_ext (knot M.a0 0) ∈ initialValue.carrier := by
  rw [knot_zero, P.hV_ext_reg.1]
  exact mem_sub (mem_roundedMul (mem_cBox M) (initialTrig_contains M.ha0_root).2) (mem_point 1)

end

end DelaunayDirect.SignChanges.ProfileGrid
