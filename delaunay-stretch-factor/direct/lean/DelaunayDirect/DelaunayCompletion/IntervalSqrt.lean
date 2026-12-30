module

public import DelaunayDirect.DelaunayCompletion.IntervalArithmetic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Real

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.RatInterval

open Filter Set Topology

variable {I : RatInterval} {q : ℚ} {x : ℝ}

structure SqrtBracket (I : RatInterval) (q : ℚ) : Prop where
  nonneg : 0 ≤ I.lo
  ordered : I.lo ≤ I.hi
  lo_sq : I.lo ^ 2 ≤ q
  hi_sq : q ≤ I.hi ^ 2

theorem SqrtBracket.mem (h : I.SqrtBracket q) : Real.sqrt q ∈ I.carrier := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast h.lo_sq)
  · apply (Real.sqrt_le_left (Rat.cast_nonneg.mpr (h.nonneg.trans h.ordered))).mpr
    exact_mod_cast h.hi_sq

def sqrtStep (I : RatInterval) (q : ℚ) : RatInterval :=
  if I.mid ^ 2 = q then ⟨I.mid, I.mid⟩
  else if I.mid ^ 2 < q then ⟨I.mid, I.hi⟩
  else ⟨I.lo, I.mid⟩

theorem SqrtBracket.mid_mem (h : I.SqrtBracket q) : I.mid ∈ Icc I.lo I.hi := by
  unfold mid
  constructor <;> linarith [h.ordered]

theorem SqrtBracket.step (h : I.SqrtBracket q) : (I.sqrtStep q).SqrtBracket q := by
  obtain ⟨hl, hr⟩ := h.mid_mem
  unfold sqrtStep
  split
  · rename_i he
    exact ⟨h.nonneg.trans hl, le_rfl, he.le, he.ge⟩
  · split
    · rename_i hlt
      exact ⟨h.nonneg.trans hl, hr, hlt.le, h.hi_sq⟩
    · rename_i hn
      exact ⟨h.nonneg, hl, h.lo_sq, le_of_not_gt hn⟩

theorem SqrtBracket.step_subset (h : I.SqrtBracket q) :
    (I.sqrtStep q).carrier ⊆ I.carrier := by
  have hl : (I.lo : ℝ) ≤ I.mid := Rat.cast_le.mpr h.mid_mem.1
  have hr : (I.mid : ℝ) ≤ I.hi := Rat.cast_le.mpr h.mid_mem.2
  unfold sqrtStep
  split_ifs
  · exact Icc_subset_Icc hl hr
  · exact Icc_subset_Icc hl le_rfl
  · exact Icc_subset_Icc le_rfl hr

theorem SqrtBracket.step_width (h : I.SqrtBracket q) :
    (I.sqrtStep q).width ≤ I.width / 2 := by
  unfold sqrtStep
  split_ifs <;> simp only [width, mid] <;> linarith [h.ordered]

def sqrtBounds (q : ℚ) : ℕ → RatInterval
  | 0 => if q ^ 2 = q then ⟨q, q⟩ else ⟨0, max 1 q⟩
  | n + 1 => (sqrtBounds q n).sqrtStep q

theorem sqrtBounds_bracket (hq : 0 ≤ q) (n : ℕ) : (sqrtBounds q n).SqrtBracket q := by
  induction n with
  | zero =>
    rw [sqrtBounds]
    split
    · rename_i he
      exact ⟨hq, le_rfl, he.le, he.ge⟩
    · exact ⟨le_rfl, hq.trans (le_max_right ..), by simpa using hq,
        (le_max_right 1 q).trans (le_self_pow₀ (le_max_left ..) (by decide))⟩
  | succ n ih => exact ih.step

theorem mem_sqrtBounds (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt q ∈ (sqrtBounds q n).carrier :=
  (sqrtBounds_bracket hq n).mem

theorem sqrtBounds_nested (hq : 0 ≤ q) : Antitone (fun n => (sqrtBounds q n).carrier) :=
  antitone_nat_of_succ_le fun n => (sqrtBounds_bracket hq n).step_subset

theorem sqrtBounds_width_le (hq : 0 ≤ q) (n : ℕ) :
    (sqrtBounds q n).width ≤ max 1 q / 2 ^ n := by
  induction n with
  | zero =>
    rw [sqrtBounds, pow_zero, div_one]
    split <;> simp only [width, sub_zero, sub_self]
    · exact hq.trans (le_max_right ..)
    · exact le_rfl
  | succ n ih =>
    rw [pow_succ, div_mul_eq_div_div]
    exact (sqrtBounds_bracket hq n).step_width.trans
      (div_le_div_of_nonneg_right ih (by norm_num))

private theorem sqrtStep_singleton (r q : ℚ) : (mk r r).sqrtStep q = mk r r := by
  have hm : (mk r r).mid = r := by simp [mid]
  simp [sqrtStep, hm]

theorem sqrtBounds_fixed (he : q ^ 2 = q) (n : ℕ) : sqrtBounds q n = ⟨q, q⟩ := by
  induction n with
  | zero => rw [sqrtBounds, ite_eq_left he]
  | succ n ih => rw [sqrtBounds, ih, sqrtStep_singleton]

@[simp] theorem sqrtBounds_zero (n : ℕ) : sqrtBounds 0 n = ⟨0, 0⟩ :=
  sqrtBounds_fixed (by norm_num) n

@[simp] theorem sqrtBounds_one (n : ℕ) : sqrtBounds 1 n = ⟨1, 1⟩ :=
  sqrtBounds_fixed (by norm_num) n

theorem sqrtBounds_midpoint {n : ℕ} (he : (sqrtBounds q n).mid ^ 2 = q) (k : ℕ) :
    sqrtBounds q (n + 1 + k) = ⟨(sqrtBounds q n).mid, (sqrtBounds q n).mid⟩ := by
  induction k with
  | zero => rw [Nat.add_zero, sqrtBounds, sqrtStep, ite_eq_left he]
  | succ k ih => rw [← Nat.add_assoc, sqrtBounds, ih, sqrtStep_singleton]

theorem sqrtBounds_sq (r : ℚ) (n : ℕ) :
    |r| ∈ Icc (sqrtBounds (r ^ 2) n).lo (sqrtBounds (r ^ 2) n).hi := by
  have h := sqrtBounds_bracket (sq_nonneg r) n
  constructor
  · exact (sq_le_sq₀ h.nonneg (abs_nonneg r)).mp (by rw [sq_abs]; exact h.lo_sq)
  · exact (sq_le_sq₀ (abs_nonneg r) (h.nonneg.trans h.ordered)).mp
      (by rw [sq_abs]; exact h.hi_sq)

theorem tendsto_sqrtBounds_of_mem {u : ℕ → ℚ} (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ (sqrtBounds (u n) n).carrier) :
    Tendsto v atTop (𝓝 (Real.sqrt x)) := by
  have hε : Tendsto (fun n : ℕ => max 1 (u n : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    (tendsto_const_nhds.max ht).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine ht.sqrt.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hε)
  refine (Real.dist_le_of_mem_Icc (mem_sqrtBounds (hu n) n) (hv n)).trans ?_
  have hw := sqrtBounds_width_le (hu n) n
  unfold width at hw
  exact_mod_cast hw

theorem tendsto_sqrtBounds {u : ℕ → ℚ} (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((sqrtBounds (u n) n).lo : ℝ)) atTop (𝓝 (Real.sqrt x)) ∧
    Tendsto (fun n => ((sqrtBounds (u n) n).hi : ℝ)) atTop (𝓝 (Real.sqrt x)) := by
  have hle (n : ℕ) : ((sqrtBounds (u n) n).lo : ℝ) ≤ (sqrtBounds (u n) n).hi :=
    Rat.cast_le.mpr (sqrtBounds_bracket (hu n) n).ordered
  exact ⟨tendsto_sqrtBounds_of_mem hu ht fun n => ⟨le_rfl, hle n⟩,
    tendsto_sqrtBounds_of_mem hu ht fun n => ⟨hle n, le_rfl⟩⟩

theorem sqrtBounds_encloses (hq : 0 ≤ q) : Encloses (sqrtBounds q) (Real.sqrt q) := by
  have ht := tendsto_sqrtBounds (u := fun _ => q) (fun _ => hq) tendsto_const_nhds
  exact ⟨mem_sqrtBounds hq, ht.1, ht.2⟩

def sqrt (I : RatInterval) (n : ℕ) : RatInterval :=
  ⟨(sqrtBounds (max 0 I.lo) n).lo, (sqrtBounds I.hi n).hi⟩

theorem sqrt_singleton (hq : 0 ≤ q) (n : ℕ) : (mk q q).sqrt n = sqrtBounds q n := by
  simp [sqrt, max_eq_right hq]

theorem sqrt_lo_nonneg (I : RatInterval) (n : ℕ) : 0 ≤ (I.sqrt n).lo :=
  (sqrtBounds_bracket (le_max_left 0 I.lo) n).nonneg

theorem sqrt_lo_of_nonpos (hl : I.lo ≤ 0) (n : ℕ) : (I.sqrt n).lo = 0 := by
  simp [sqrt, max_eq_left hl]

theorem mem_sqrt (hx : x ∈ I.carrier) (hx₀ : 0 ≤ x) (n : ℕ) :
    Real.sqrt x ∈ (I.sqrt n).carrier := by
  have hl : ((max 0 I.lo : ℚ) : ℝ) ≤ x := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hx₀ hx.1
  have hh : 0 ≤ I.hi := Rat.cast_nonneg.mp (hx₀.trans hx.2)
  exact ⟨(mem_sqrtBounds (le_max_left 0 I.lo) n).1.trans (Real.sqrt_le_sqrt hl),
    (Real.sqrt_le_sqrt hx.2).trans (mem_sqrtBounds hh n).2⟩

theorem Encloses.sqrt {J : ℕ → RatInterval} (hx : Encloses J x) (hx₀ : 0 ≤ x) :
    Encloses (fun n => (J n).sqrt n) (Real.sqrt x) := by
  have hl : Tendsto (fun n => ((max 0 (J n).lo : ℚ) : ℝ)) atTop (𝓝 x) := by
    simpa only [Rat.cast_max, Rat.cast_zero, max_eq_right hx₀] using
      (tendsto_const_nhds (x := (0 : ℝ))).max hx.tendsto_lo
  have hh (n : ℕ) : 0 ≤ (J n).hi := Rat.cast_nonneg.mp (hx₀.trans (hx.mem n).2)
  exact ⟨fun n => mem_sqrt (hx.mem n) hx₀ n,
    (tendsto_sqrtBounds (fun n => le_max_left 0 (J n).lo) hl).1,
    (tendsto_sqrtBounds hh hx.tendsto_hi).2⟩

end DelaunayDirect.DelaunayCompletion.RatInterval
