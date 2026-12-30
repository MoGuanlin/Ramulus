module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Filter Polynomial Set Topology

structure RatInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace RatInterval

def mid (I : RatInterval) : ℚ := (I.lo + I.hi) / 2

def width (I : RatInterval) : ℚ := I.hi - I.lo

def carrier (I : RatInterval) : Set ℝ := Icc (I.lo : ℝ) I.hi

structure Isolates (I : RatInterval) (p : ℚ[X]) (x : ℝ) : Prop where
  mem : x ∈ Ioo (I.lo : ℝ) I.hi
  signs : p.eval I.lo * p.eval I.hi < 0
  root : aeval x p = 0
  unique : ∀ y ∈ Ioo (I.lo : ℝ) I.hi, aeval y p = 0 → y = x

variable {I J : RatInterval} {p : ℚ[X]} {x : ℝ}

theorem Isolates.ne_zero (h : I.Isolates p x) : p ≠ 0 := by
  rintro rfl
  simpa using h.signs

theorem Isolates.mid_mem (h : I.Isolates p x) : I.mid ∈ Ioo I.lo I.hi := by
  have hlt : I.lo < I.hi := Rat.cast_lt.mp (h.mem.1.trans h.mem.2)
  unfold mid
  constructor <;> linarith

theorem aeval_rat (p : ℚ[X]) (q : ℚ) : aeval (q : ℝ) p = ↑(p.eval q) :=
  aeval_algebraMap_apply_eq_algebraMap_eval q p

theorem Isolates.subinterval (h : I.Isolates p x) (hl : I.lo ≤ J.lo) (hr : J.hi ≤ I.hi)
    (hlt : J.lo < J.hi) (hs : p.eval J.lo * p.eval J.hi < 0) : J.Isolates p x := by
  have hsub : Ioo (J.lo : ℝ) J.hi ⊆ Ioo (I.lo : ℝ) I.hi :=
    Ioo_subset_Ioo (Rat.cast_le.mpr hl) (Rat.cast_le.mpr hr)
  have hs' : aeval (J.lo : ℝ) p * aeval (J.hi : ℝ) p < 0 := by
    rw [aeval_rat, aeval_rat]
    exact_mod_cast hs
  have he : (0 : ℝ) ∈ (fun y : ℝ => aeval y p) '' Ioo (J.lo : ℝ) J.hi := by
    have hle : (J.lo : ℝ) ≤ J.hi := Rat.cast_le.mpr hlt.le
    rcases mul_neg_iff.mp hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Ioo' hle p.continuousOn_aeval ⟨hb, ha⟩
    · exact intermediate_value_Ioo hle p.continuousOn_aeval ⟨ha, hb⟩
  obtain ⟨y, hy, heq⟩ := he
  exact ⟨h.unique y (hsub hy) heq ▸ hy, hs, h.root, fun z hz => h.unique z (hsub hz)⟩

theorem mid_error (hx : x ∈ I.carrier) : |(I.mid : ℝ) - x| ≤ (I.width : ℝ) / 2 := by
  unfold mid width
  push_cast
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

theorem exists_depth (I : RatInterval) {δ : ℚ} (hδ : 0 < δ) :
    ∃ n : ℕ, I.width / 2 ^ n ≤ 2 * δ := by
  have ht : Tendsto (fun n : ℕ => I.width / 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℚ) < 2)).const_div_atTop _
  obtain ⟨n, hn⟩ := (ht.eventually_lt tendsto_const_nhds (show 0 < 2 * δ by positivity)).exists
  exact ⟨n, hn.le⟩

def depth (I : RatInterval) (δ : ℚ) (hδ : 0 < δ) : ℕ := Nat.find (I.exists_depth hδ)

theorem depth_spec (I : RatInterval) {δ : ℚ} (hδ : 0 < δ) :
    I.width / 2 ^ I.depth δ hδ ≤ 2 * δ :=
  Nat.find_spec (I.exists_depth hδ)

theorem depth_eq_zero (I : RatInterval) {δ : ℚ} (hδ : 0 < δ) :
    I.depth δ hδ = 0 ↔ I.width ≤ 2 * δ := by
  simp [depth]

theorem depth_succ {δ : ℚ} (hδ : 0 < δ) (hw : 2 * δ < I.width)
    (he : J.width = I.width / 2) : I.depth δ hδ = J.depth δ hδ + 1 := by
  apply (Nat.find_eq_iff (I.exists_depth hδ)).mpr
  constructor
  · rw [pow_succ', div_mul_eq_div_div, ← he]
    exact J.depth_spec hδ
  · rintro (_ | n) hn
    · simpa using hw.not_ge
    · rw [pow_succ', div_mul_eq_div_div, ← he]
      exact Nat.find_min (J.exists_depth hδ) (Nat.lt_of_succ_lt_succ hn)

end RatInterval

inductive AlgebraicInput where
  | rational (q : ℚ)
  | root (cs : List ℚ) (I : RatInterval)
  deriving DecidableEq, Repr

namespace AlgebraicInput

def Represents : AlgebraicInput → ℝ → Prop
  | .rational q, x => x = q
  | .root cs I, x => I.Isolates (ofCoeffList cs) x

theorem represents_coeffList (p : ℚ[X]) (I : RatInterval) (x : ℝ) :
    (root p.coeffList.reverse I).Represents x ↔ I.Isolates p x := by
  simp [Represents]

def bounds : AlgebraicInput → RatInterval
  | .rational q => ⟨q, q⟩
  | .root _ I => I

def value (cs : List ℚ) (q : ℚ) : ℚ := cs.foldr (fun c y => c + q * y) 0

theorem value_eq_eval (cs : List ℚ) (q : ℚ) : value cs q = (ofCoeffList cs).eval q := by
  unfold value
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ofCoeffList_cons, ih]

def step : AlgebraicInput → AlgebraicInput
  | .rational q => .rational q
  | .root cs I =>
    let z := value cs I.mid
    if z = 0 then .rational I.mid
    else if value cs I.lo * z < 0 then .root cs ⟨I.lo, I.mid⟩
    else .root cs ⟨I.mid, I.hi⟩

variable {a : AlgebraicInput} {x : ℝ}

private theorem right_sign {l m r : ℚ} (h : l * r < 0) (hm : m ≠ 0)
    (hl : ¬ l * m < 0) : m * r < 0 := by
  rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact mul_neg_of_pos_of_neg (hm.lt_or_gt.resolve_left
      fun h' => hl (mul_neg_of_pos_of_neg h₁ h')) h₂
  · exact mul_neg_of_neg_of_pos (hm.lt_or_gt.resolve_right
      fun h' => hl (mul_neg_of_neg_of_pos h₁ h')) h₂

theorem Represents.step (h : a.Represents x) : a.step.Represents x := by
  cases a with
  | rational => exact h
  | root cs I =>
    change I.Isolates (ofCoeffList cs) x at h
    obtain ⟨hl, hr⟩ := h.mid_mem
    simp only [AlgebraicInput.step, value_eq_eval]
    split
    · rename_i hz
      exact (h.unique I.mid ⟨Rat.cast_lt.mpr hl, Rat.cast_lt.mpr hr⟩
        (by rw [RatInterval.aeval_rat, hz, Rat.cast_zero])).symm
    · rename_i hz
      split
      · exact h.subinterval (J := ⟨I.lo, I.mid⟩) le_rfl hr.le hl (by assumption)
      · exact h.subinterval (J := ⟨I.mid, I.hi⟩) hl.le le_rfl hr
          (right_sign h.signs hz (by assumption))

theorem Represents.mem_bounds (h : a.Represents x) : x ∈ a.bounds.carrier := by
  cases a with
  | rational q =>
    change x = q at h
    exact ⟨h.ge, h.le⟩
  | root cs I =>
    change I.Isolates (ofCoeffList cs) x at h
    exact Ioo_subset_Icc_self h.mem

theorem step_width (a : AlgebraicInput) :
    (∃ q, a.step = rational q) ∨ a.step.bounds.width = a.bounds.width / 2 := by
  cases a with
  | rational q => exact .inl ⟨q, rfl⟩
  | root cs I =>
    simp only [step]
    split
    · exact .inl ⟨_, rfl⟩
    · right
      split <;> simp only [bounds, RatInterval.width, RatInterval.mid] <;> ring

theorem Represents.step_bounds (h : a.Represents x) :
    a.step.bounds.carrier ⊆ a.bounds.carrier ∧ a.step.bounds.width ≤ a.bounds.width / 2 := by
  constructor
  · cases a with
    | rational => exact Subset.rfl
    | root cs I =>
      change I.Isolates (ofCoeffList cs) x at h
      have hl : (I.lo : ℝ) ≤ I.mid := Rat.cast_le.mpr h.mid_mem.1.le
      have hr : (I.mid : ℝ) ≤ I.hi := Rat.cast_le.mpr h.mid_mem.2.le
      simp only [AlgebraicInput.step]
      split_ifs
      · exact Icc_subset_Icc hl hr
      · exact Icc_subset_Icc le_rfl hr
      · exact Icc_subset_Icc hl le_rfl
  · rcases a.step_width with ⟨q, hq⟩ | he
    · have hle := Rat.cast_le.mp (h.mem_bounds.1.trans h.mem_bounds.2)
      rw [hq, show (rational q).bounds.width = 0 from sub_self q]
      exact div_nonneg (sub_nonneg.mpr hle) (by norm_num)
    · exact he.le

def refine (a : AlgebraicInput) (n : ℕ) : AlgebraicInput := step^[n] a

def enclosure (a : AlgebraicInput) (n : ℕ) : RatInterval := (a.refine n).bounds

theorem refine_succ (a : AlgebraicInput) (n : ℕ) : a.refine (n + 1) = (a.refine n).step :=
  Function.iterate_succ_apply' step n a

@[simp] theorem refine_rational (q : ℚ) (n : ℕ) : (rational q).refine n = rational q :=
  Function.iterate_fixed (f := step) rfl n

theorem refine_midpoint_root {cs : List ℚ} {I : RatInterval} (hz : value cs I.mid = 0)
    (n : ℕ) : (root cs I).refine (n + 1) = rational I.mid := by
  rw [refine, Function.iterate_succ_apply, show (root cs I).step = rational I.mid by
    simp [step, hz]]
  exact refine_rational _ _

theorem Represents.refine (h : a.Represents x) (n : ℕ) : (a.refine n).Represents x := by
  induction n with
  | zero => exact h
  | succ n ih => rw [refine_succ]; exact ih.step

theorem Represents.mem_enclosure (h : a.Represents x) (n : ℕ) : x ∈ (a.enclosure n).carrier :=
  (h.refine n).mem_bounds

theorem Represents.nested (h : a.Represents x) :
    Antitone (fun n => (a.enclosure n).carrier) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [enclosure, refine_succ]
  exact (h.refine n).step_bounds.1

theorem Represents.width_le (h : a.Represents x) (n : ℕ) :
    (a.enclosure n).width ≤ a.bounds.width / 2 ^ n := by
  induction n with
  | zero => simp [enclosure, AlgebraicInput.refine]
  | succ n ih =>
    rw [enclosure, refine_succ, pow_succ, div_mul_eq_div_div]
    exact (h.refine n).step_bounds.2.trans (div_le_div_of_nonneg_right ih (by norm_num))

theorem Represents.tendsto_width (h : a.Represents x) :
    Tendsto (fun n => ((a.enclosure n).width : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (a.bounds.width : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop _
  refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · rw [RatInterval.width, Rat.cast_sub]
    exact sub_nonneg.mpr ((h.mem_enclosure n).1.trans (h.mem_enclosure n).2)
  · exact_mod_cast h.width_le n

theorem Represents.tendsto_of_mem (h : a.Represents x) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ (a.enclosure n).carrier) : Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.tendsto_width
  rw [RatInterval.width, Rat.cast_sub]
  exact Real.dist_le_of_mem_Icc (hu n) (h.mem_enclosure n)

theorem Represents.tendsto_endpoints (h : a.Represents x) :
    Tendsto (fun n => ((a.enclosure n).lo : ℝ)) atTop (𝓝 x) ∧
    Tendsto (fun n => ((a.enclosure n).hi : ℝ)) atTop (𝓝 x) := by
  have hle (n : ℕ) := (h.mem_enclosure n).1.trans (h.mem_enclosure n).2
  exact ⟨h.tendsto_of_mem fun n => ⟨le_rfl, hle n⟩,
    h.tendsto_of_mem fun n => ⟨hle n, le_rfl⟩⟩

theorem Represents.tendsto_mid (h : a.Represents x) :
    Tendsto (fun n => ((a.enclosure n).mid : ℝ)) atTop (𝓝 x) := by
  refine h.tendsto_of_mem fun n => ?_
  have hm := h.mem_enclosure n
  simp only [RatInterval.carrier, mem_Icc, RatInterval.mid]
  push_cast
  constructor <;> linarith [hm.1, hm.2]

def approximate (a : AlgebraicInput) (δ : ℚ) (hδ : 0 < δ) : ℚ :=
  (a.enclosure (a.bounds.depth δ hδ)).mid

@[simp] theorem mid_enclosure_rational (q : ℚ) (n : ℕ) : ((rational q).enclosure n).mid = q := by
  simp only [enclosure, refine_rational, bounds, RatInterval.mid]
  ring

@[simp] theorem approximate_rational (q δ : ℚ) (hδ : 0 < δ) :
    (rational q).approximate δ hδ = q :=
  mid_enclosure_rational _ _

theorem approximate_eq (a : AlgebraicInput) (δ : ℚ) (hδ : 0 < δ) :
    a.approximate δ hδ =
      if 2 * δ < a.bounds.width then a.step.approximate δ hδ else a.bounds.mid := by
  rw [approximate]
  split
  · rename_i hw
    rcases a.step_width with ⟨q, hq⟩ | he
    · cases hn : a.bounds.depth δ hδ with
      | zero => exact (hw.not_ge ((a.bounds.depth_eq_zero hδ).mp hn)).elim
      | succ n =>
        change (a.step.enclosure n).mid = _
        rw [hq, mid_enclosure_rational, approximate_rational]
    · rw [RatInterval.depth_succ hδ hw he]
      rfl
  · rename_i hw
    rw [(a.bounds.depth_eq_zero hδ).mpr (le_of_not_gt hw)]
    rfl

theorem approximate_midpoint_root {cs : List ℚ} {I : RatInterval} (hz : value cs I.mid = 0)
    (δ : ℚ) (hδ : 0 < δ) : (root cs I).approximate δ hδ = I.mid := by
  rw [approximate_eq]
  simp [step, hz, bounds]

theorem Represents.approximate_error (h : a.Represents x) {δ : ℚ} (hδ : 0 < δ) :
    |(a.approximate δ hδ : ℝ) - x| ≤ δ := by
  have hw := (h.width_le _).trans (a.bounds.depth_spec hδ)
  refine (RatInterval.mid_error (h.mem_enclosure _)).trans ?_
  have hw' : ((a.enclosure (a.bounds.depth δ hδ)).width : ℝ) ≤ 2 * (δ : ℝ) := by
    exact_mod_cast hw
  linarith

end AlgebraicInput
end DelaunayDirect.DelaunayCompletion
