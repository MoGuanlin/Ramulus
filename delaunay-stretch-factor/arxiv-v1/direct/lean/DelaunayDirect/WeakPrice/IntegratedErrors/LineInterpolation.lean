module

public import DelaunayDirect.WeakPrice.IntegratedErrors.FinitePrograms
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.SuccPred

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open Set AffineMap

variable {n : ℕ}

def clippedCoord (x : Fin (n + 1) → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  max (x i.castSucc) (min y (x i.succ))

def lineInterp (x g : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  g 0 + ∑ i : Fin n, forwardSlope x g i * (clippedCoord x i y - x i.castSucc)

theorem continuous_lineInterp_apply {α : Type*} [TopologicalSpace α] (x : Fin (n + 1) → ℝ)
    {g : α → Fin (n + 1) → ℝ} {y : α → ℝ} (hg : ∀ i, Continuous fun a => g a i)
    (hy : Continuous y) : Continuous fun a => lineInterp x (g a) (y a) := by
  unfold lineInterp forwardSlope clippedCoord
  fun_prop

theorem continuous_lineInterp (x g : Fin (n + 1) → ℝ) : Continuous (lineInterp x g) :=
  continuous_lineInterp_apply (g := fun _ => g) x (fun _ => continuous_const) continuous_id

variable {x : Fin (n + 1) → ℝ} {i : Fin n} {a b y : ℝ}

theorem lineInterp_sub_eq_sum (x g : Fin (n + 1) → ℝ) (b a : ℝ) :
    lineInterp x g b - lineInterp x g a =
      ∑ i : Fin n, forwardSlope x g i * (clippedCoord x i b - clippedCoord x i a) := by
  simp only [lineInterp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub,
    sub_sub_sub_cancel_right]

theorem lineInterp_sub_on (hx : StrictMono x) (g : Fin (n + 1) → ℝ)
    (ha : a ∈ Icc (x i.castSucc) (x i.succ)) (hb : b ∈ Icc (x i.castSucc) (x i.succ)) :
    lineInterp x g b - lineInterp x g a = forwardSlope x g i * (b - a) := by
  rw [lineInterp_sub_eq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [clippedCoord, clippedCoord, min_eq_left hb.2, min_eq_left ha.2,
      max_eq_right hb.1, max_eq_right ha.1]
  intro j _ hji
  rcases hji.lt_or_gt with h | h
  · have hj := hx.monotone (Fin.succ_le_castSucc_iff.mpr h)
    rw [clippedCoord, clippedCoord, min_eq_right (hj.trans hb.1), min_eq_right (hj.trans ha.1),
      sub_self, mul_zero]
  · have hj := hx.monotone (Fin.succ_le_castSucc_iff.mpr h)
    rw [clippedCoord, clippedCoord, max_eq_left (min_le_of_left_le (hb.2.trans hj)),
      max_eq_left (min_le_of_left_le (ha.2.trans hj)), sub_self, mul_zero]

theorem lineInterp_node (hx : StrictMono x) (g : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    lineInterp x g (x j) = g j := by
  induction j using Fin.induction with
  | zero =>
    have h (i : Fin n) : clippedCoord x i (x 0) = x i.castSucc :=
      max_eq_left (min_le_of_left_le (hx.monotone (Fin.zero_le _)))
    simp [lineInterp, h]
  | succ i ih =>
    have hi := hx i.castSucc_lt_succ
    have e := lineInterp_sub_on hx g (i := i) (left_mem_Icc.mpr hi.le) (right_mem_Icc.mpr hi.le)
    rw [ih, forwardSlope, div_mul_cancel₀ _ (sub_pos.mpr hi).ne'] at e
    exact sub_left_injective e

theorem lineInterp_eq (hx : StrictMono x) (hy : y ∈ Icc (x i.castSucc) (x i.succ))
    (g : Fin (n + 1) → ℝ) :
    lineInterp x g y = forwardSlope x g i * (y - x i.castSucc) + g i.castSucc := by
  have h := lineInterp_sub_on hx g (left_mem_Icc.mpr (hx i.castSucc_lt_succ).le) hy
  rwa [lineInterp_node hx, sub_eq_iff_eq_add] at h

def fraction (x : Fin (n + 1) → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  (y - x i.castSucc) / (x i.succ - x i.castSucc)

theorem fraction_mem (hx : StrictMono x) (hy : y ∈ Icc (x i.castSucc) (x i.succ)) :
    fraction x i y ∈ Icc 0 1 := by
  have hd := sub_pos.mpr (hx i.castSucc_lt_succ)
  exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le, (div_le_one hd).mpr (sub_le_sub hy.2 le_rfl)⟩

theorem lineInterp_eq_lineMap (hx : StrictMono x) (hy : y ∈ Icc (x i.castSucc) (x i.succ))
    (g : Fin (n + 1) → ℝ) :
    lineInterp x g y = lineMap (g i.castSucc) (g i.succ) (fraction x i y) := by
  rw [lineInterp_eq hx hy, forwardSlope, lineMap_apply_ring', fraction]
  ring

theorem forwardSlope_self (hx : StrictMono x) (i : Fin n) : forwardSlope x x i = 1 :=
  div_self (sub_pos.mpr (hx i.castSucc_lt_succ)).ne'

theorem lineInterp_self (hn : 0 < n) (hx : StrictMono x)
    (hy : y ∈ Icc (x 0) (x (Fin.last n))) : lineInterp x x y = y := by
  obtain ⟨i, hi⟩ := exists_interval hn hx.monotone y hy
  rw [lineInterp_eq hx hi, forwardSlope_self hx, one_mul, sub_add_cancel]

theorem secants_lineInterp (hn : 0 < n) (hx : StrictMono x) {g : Fin (n + 1) → ℝ}
    {lo hi : ℝ} (hs : ∀ i, forwardSlope x g i ∈ Icc lo hi) :
    Secants (lineInterp x g) (x 0) (x (Fin.last n)) lo hi := by
  intro a b ha hb hab
  have hd (i : Fin n) : 0 ≤ clippedCoord x i b - clippedCoord x i a :=
    sub_nonneg.mpr (max_le_max_left _ (min_le_min_right _ hab))
  have hsum := lineInterp_sub_eq_sum x x b a
  simp only [lineInterp_self hn hx ha, lineInterp_self hn hx hb, forwardSlope_self hx,
    one_mul] at hsum
  rw [lineInterp_sub_eq_sum, mem_Icc, hsum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i).1 (hd i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i).2 (hd i)⟩

@[simp] theorem lineInterp_const (x : Fin (n + 1) → ℝ) (r y : ℝ) :
    lineInterp x (fun _ => r) y = r := by
  simp [lineInterp, forwardSlope]

theorem lineInterp_add (x g h : Fin (n + 1) → ℝ) (y : ℝ) :
    lineInterp x (fun j => g j + h j) y = lineInterp x g y + lineInterp x h y := by
  simp only [lineInterp, forwardSlope, add_sub_add_comm, add_div, add_mul, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem lineInterp_sub (x g h : Fin (n + 1) → ℝ) (y : ℝ) :
    lineInterp x (fun j => g j - h j) y = lineInterp x g y - lineInterp x h y := by
  rw [eq_sub_iff_add_eq, ← lineInterp_add]
  simp only [sub_add_cancel]

theorem lineInterp_mul (x g : Fin (n + 1) → ℝ) (r y : ℝ) :
    lineInterp x (fun j => r * g j) y = r * lineInterp x g y := by
  simp only [lineInterp, forwardSlope, ← mul_sub, mul_div_assoc, mul_assoc, mul_add, Finset.mul_sum]

theorem lineInterp_mem (hn : 0 < n) (hx : StrictMono x) (hy : y ∈ Icc (x 0) (x (Fin.last n)))
    {g : Fin (n + 1) → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hg : ∀ i, g i ∈ s) :
    lineInterp x g y ∈ s := by
  obtain ⟨i, hi⟩ := exists_interval hn hx.monotone y hy
  rw [lineInterp_eq_lineMap hx hi]
  exact hs.lineMap_mem (hg _) (hg _) (fraction_mem hx hi)

theorem secants_lineInterp_family (hn : 0 < n) (hx : StrictMono x)
    (hy : y ∈ Icc (x 0) (x (Fin.last n))) {g : Fin (n + 1) → ℝ → ℝ} {lo hi : ℝ}
    (hg : ∀ i, Secants (g i) a b lo hi) :
    Secants (fun u => lineInterp x (fun i => g i u) y) a b lo hi := by
  intro u v hu hv huv
  rw [← lineInterp_sub]
  exact lineInterp_mem hn hx hy (convex_Icc _ _) fun i => hg i hu hv huv

theorem lineInterp_comm {m : ℕ} {z : Fin (m + 1) → ℝ} (hm : 0 < m) (hz : StrictMono z)
    (hb : b ∈ Icc (z 0) (z (Fin.last m))) (x : Fin (n + 1) → ℝ)
    (g : Fin (n + 1) → Fin (m + 1) → ℝ) (a : ℝ) :
    lineInterp x (fun i => lineInterp z (g i) b) a =
      lineInterp z (fun j => lineInterp x (fun i => g i j) a) b := by
  obtain ⟨j, hj⟩ := exists_interval hm hz.monotone b hb
  simp only [lineInterp_eq_lineMap hz hj, lineMap_apply_ring, lineInterp_add, lineInterp_mul]

theorem lineInterp_reflect (hn : 0 < n) (hx : StrictMono x) {d : ℝ}
    (hr : ∀ j, x j.rev = d - x j) (hy : y ∈ Icc (x 0) (x (Fin.last n)))
    (g : Fin (n + 1) → ℝ) :
    lineInterp x g (d - y) = lineInterp x (fun j => g j.rev) y := by
  obtain ⟨i, hi⟩ := exists_interval hn hx.monotone y hy
  have hi' : d - y ∈ Icc (x i.rev.castSucc) (x i.rev.succ) := by
    rw [← Fin.rev_succ, ← Fin.rev_castSucc, hr, hr]
    exact ⟨sub_le_sub_left hi.2 d, sub_le_sub_left hi.1 d⟩
  have he : fraction x i.rev (d - y) = 1 - fraction x i y := by
    rw [fraction, fraction, ← Fin.rev_succ, ← Fin.rev_castSucc, hr, hr,
      sub_sub_sub_cancel_left, sub_sub_sub_cancel_left,
      one_sub_div (sub_pos.mpr (hx i.castSucc_lt_succ)).ne', sub_sub_sub_cancel_right]
  rw [lineInterp_eq_lineMap hx hi', lineInterp_eq_lineMap hx hi, he, lineMap_apply_one_sub,
    ← Fin.rev_succ, ← Fin.rev_castSucc]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
