module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set AffineMap

variable {S : Finset Pt} {G : SimpleGraph S} {u v w : S}

def walkPoint : {u v : S} → G.Walk u v → ℝ → Pt
  | u, _, .nil, _ => u.val
  | u, _, .cons (v := v) _ p, t =>
    if t < dist u v then lineMap u.val v.val (t / dist u v)
    else walkPoint p (t - dist u v)

theorem walkCost_dist_nonneg (p : G.Walk u v) : 0 ≤ walkCost dist p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => rw [walkCost_cons]; exact add_nonneg dist_nonneg ih

@[simp] theorem walkPoint_zero (p : G.Walk u v) : walkPoint p 0 = u.val := by
  cases p with
  | nil => rfl
  | cons h p => rw [walkPoint, ite_eq_left (dist_pos.mpr h.ne), zero_div, lineMap_apply_zero]

theorem walkPoint_stop (p : G.Walk u v) {t : ℝ} (ht : walkCost dist p ≤ t) :
    walkPoint p t = v.val := by
  induction p generalizing t with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [walkCost_cons] at ht
    have hd := (le_add_of_nonneg_right (walkCost_dist_nonneg q)).trans ht
    rw [walkPoint, ite_eq_right hd.not_gt]
    exact ih (le_sub_iff_add_le'.mpr ht)

theorem walkPoint_first (h : G.Adj u v) (p : G.Walk v w) {t : ℝ}
    (ht : t ≤ dist u v) :
    walkPoint (.cons h p) t = lineMap u.val v.val (t / dist u v) := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [walkPoint, ite_eq_right (lt_irrefl _), sub_self, walkPoint_zero,
      div_self (dist_pos.mpr h.ne).ne', lineMap_apply_one]
  · rw [walkPoint, ite_eq_left hlt]

theorem walkPoint_rest (h : G.Adj u v) (p : G.Walk v w) {t : ℝ}
    (ht : dist u v ≤ t) : walkPoint (.cons h p) t = walkPoint p (t - dist u v) := by
  rw [walkPoint, ite_eq_right ht.not_gt]

private theorem speed_at_join {γ : ℝ → Pt} {d : ℝ}
    (left : ∀ x ≤ d, ∀ y ≤ d, dist (γ x) (γ y) ≤ dist x y)
    (right : ∀ x ≥ d, ∀ y ≥ d, dist (γ x) (γ y) ≤ dist x y) : LipschitzWith 1 γ := by
  have ordered (x y : ℝ) (hxy : x ≤ y) : dist (γ x) (γ y) ≤ dist x y := by
    rcases le_total y d with hy | hy
    · exact left x (hxy.trans hy) y hy
    rcases le_total d x with hx | hx
    · exact right x hx y hy
    refine (dist_triangle _ (γ d) _).trans ((add_le_add (left x hx d le_rfl)
      (right d le_rfl y hy)).trans ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  refine LipschitzWith.mk_one fun x y => ?_
  rcases le_total x y with h | h
  · exact ordered x y h
  · rw [dist_comm, dist_comm x]; exact ordered y x h

theorem walkPoint_speed (p : G.Walk u v) : LipschitzWith 1 (walkPoint p) := by
  induction p with
  | nil => exact LipschitzWith.mk_one fun _ _ => by simp [walkPoint]
  | @cons a b c h q ih =>
    apply speed_at_join (d := dist a b)
    · intro x hx y hy
      rw [walkPoint_first h q hx, walkPoint_first h q hy, dist_lineMap_lineMap]
      change dist (x / dist a b) (y / dist a b) * dist a b ≤ dist x y
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg dist_nonneg,
        div_mul_cancel₀ _ (dist_pos.mpr h.ne).ne', Real.dist_eq]
    · intro x hx y hy
      rw [walkPoint_rest h q hx, walkPoint_rest h q hy]
      simpa only [NNReal.coe_one, one_mul, dist_sub_right] using
        ih.dist_le_mul (x - dist a b) (y - dist a b)

theorem walkPoint_mem {Q : Set Pt} (hQ : Convex ℝ Q) (hS : (S : Set Pt) ⊆ Q)
    (p : G.Walk u v) {t : ℝ} (ht : 0 ≤ t) : walkPoint p t ∈ Q := by
  induction p generalizing t with
  | @nil a => exact hS a.property
  | @cons a b c h q ih =>
    rcases le_total t (dist a b) with hle | hle
    · rw [walkPoint_first h q hle]
      exact hQ.lineMap_mem (hS a.property) (hS b.property)
        ⟨div_nonneg ht dist_nonneg, (div_le_one (dist_pos.mpr h.ne)).mpr hle⟩
    · rw [walkPoint_rest h q hle]
      exact ih (sub_nonneg.mpr hle)

theorem walkPoint_edge (p : G.Walk u v) {t : ℝ} (ht : t ∈ Ico 0 (walkCost dist p)) :
    ∃ a b : S, G.Adj a b ∧ ∃ r : ℝ, 0 ≤ r ∧ t ∈ Ico r (r + dist a b) ∧
      r + dist a b ≤ walkCost dist p ∧ ∀ s ∈ Icc r (r + dist a b),
        walkPoint p s = lineMap a.val b.val ((s - r) / dist a b) := by
  induction p generalizing t with
  | nil => exact (ht.2.not_ge ht.1).elim
  | @cons a b c h q ih =>
    rw [walkCost_cons] at ht ⊢
    rcases lt_or_ge t (dist a b) with hlt | hle
    · refine ⟨a, b, h, 0, le_rfl, ?_, ?_, ?_⟩
      · exact ⟨ht.1, by simpa using hlt⟩
      · simpa using le_add_of_nonneg_right (a := dist a b) (walkCost_dist_nonneg q)
      · intro s hs
        rw [sub_zero]
        exact walkPoint_first h q (by simpa using hs.2)
    · obtain ⟨i, j, hij, r, hr, htr, hend, hline⟩ :=
        ih (t := t - dist a b) ⟨sub_nonneg.mpr hle, sub_lt_iff_lt_add'.mpr ht.2⟩
      refine ⟨i, j, hij, dist a b + r, add_nonneg dist_nonneg hr,
        ⟨by linarith [htr.1], by linarith [htr.2]⟩, by linarith, ?_⟩
      intro s hs
      rw [walkPoint_rest h q (by linarith [hs.1]), ← sub_sub]
      exact hline _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

end DelaunayChains.MeshLimit
