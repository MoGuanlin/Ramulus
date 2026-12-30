module

public import DelaunayStretch.LowerBound.HexNeighborhoods
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open AffineMap Set

variable {S : Finset Pt} {a b c : S} {s t : ℝ}

def walkPoint : {a b : S} → (sideGraph S).Walk a b → ℝ → Pt
  | _, _, .nil' a, _ => a.val
  | _, _, .cons' a b _ _ w, t =>
    if t < dist a b then lineMap a.val b.val (max t 0 / dist a b)
    else walkPoint w (t - dist a b)

@[simp] theorem walkPoint_nil (a : S) (t : ℝ) :
    walkPoint (.nil : (sideGraph S).Walk a a) t = a.val := rfl

@[simp] theorem walkPoint_zero (w : (sideGraph S).Walk a b) : walkPoint w 0 = a.val := by
  cases w with
  | nil => rfl
  | cons hab w => simp [walkPoint, dist_pos.mpr hab.ne]

theorem walkPoint_cons_of_ge (hab : (sideGraph S).Adj a b) (w : (sideGraph S).Walk b c)
    (ht : dist a b ≤ t) :
    walkPoint (.cons hab w) t = walkPoint w (t - dist a b) := by
  rw [walkPoint, ite_eq_right ht.not_gt]

theorem walkPoint_cons_of_le (hab : (sideGraph S).Adj a b) (w : (sideGraph S).Walk b c)
    (ht : 0 ≤ t) (hle : t ≤ dist a b) :
    walkPoint (.cons hab w) t = lineMap a.val b.val (t / dist a b) := by
  rcases hle.eq_or_lt with rfl | hlt
  · rw [walkPoint_cons_of_ge hab w le_rfl, sub_self, walkPoint_zero,
      div_self (dist_pos.mpr hab.ne).ne', lineMap_apply_one]
  · rw [walkPoint, ite_eq_left hlt, max_eq_left ht]

theorem walkPoint_cons_mem_segment (hab : (sideGraph S).Adj a b) (w : (sideGraph S).Walk b c)
    (ht : 0 ≤ t) (hle : t ≤ dist a b) :
    walkPoint (.cons hab w) t ∈ segment ℝ a.val b.val := by
  rw [walkPoint_cons_of_le hab w ht hle, segment_eq_image_lineMap]
  exact ⟨_, ⟨div_nonneg ht dist_nonneg, (div_le_one (dist_pos.mpr hab.ne)).mpr hle⟩, rfl⟩

theorem dist_walkPoint_cons_of_le (hab : (sideGraph S).Adj a b) (w : (sideGraph S).Walk b c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ dist a b) :
    dist (walkPoint (.cons hab w) s) (walkPoint (.cons hab w) t) = t - s := by
  rw [walkPoint_cons_of_le hab w hs (hst.trans ht), walkPoint_cons_of_le hab w (hs.trans hst) ht,
    dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm, ← sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) dist_nonneg)]
  exact div_mul_cancel₀ _ (dist_pos.mpr hab.ne).ne'

theorem walkCost_dist_nonneg (w : (sideGraph S).Walk a b) : 0 ≤ walkCost dist w := by
  simpa using label_le_walkCost dist (fun _ => 0) (fun _ _ _ => by simp) w

theorem walkPoint_of_cost_le (w : (sideGraph S).Walk a b) (ht : walkCost dist w ≤ t) :
    walkPoint w t = b.val := by
  induction w generalizing t with
  | nil => rfl
  | cons hab w ih =>
    rw [walkCost_cons] at ht
    rw [walkPoint_cons_of_ge hab w ((le_add_of_nonneg_right (walkCost_dist_nonneg w)).trans ht)]
    exact ih (le_sub_iff_add_le'.mpr ht)

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set ParabolicLift Calibration

variable {R : ODERootData} {m : ℕ} {S : Finset Pt} {a b c : S} {p q x y : Pt} {s t : ℝ}

theorem IsHexSide.dist_le_railK_mul {z : Pt} (hxy : IsHexSide R m x y)
    (hyz : IsHexSide R m y z) (hm : 0 < m) :
    dist x z ≤ railK * (dist x y + dist y z) := by
  refine (hxy.dist_le_of_two hyz hm).trans_eq ?_
  rw [hxy.dist_eq hm, hyz.dist_eq hm, railK]
  ring

theorem dist_le_railK_mul_walkCost_add_mod (hm : 0 < m) {a d : S} (w : (sideGraph S).Walk a d)
    (hw : ∀ e ∈ w.darts, IsHexSide R m e.fst.val e.snd.val) :
    dist a.val d.val ≤ railK * walkCost dist w + (w.length % 2 : ℕ) / (m : ℝ) := by
  match w with
  | .nil => simp
  | .cons' _ b _ _ w =>
    rw [SimpleGraph.Walk.darts_cons, List.forall_mem_cons] at hw
    have hab' : IsHexSide R m a.val b.val := hw.1
    match w with
    | .nil =>
      simp only [walkCost_cons, walkCost_nil, add_zero, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, Nat.zero_add, show (1 : ℕ) % 2 = 1 from rfl, Nat.cast_one]
      rw [hab'.dist_eq hm]
      exact le_add_of_nonneg_left (mul_nonneg (by unfold railK; positivity) dist_nonneg)
    | .cons' _ c _ _ w =>
      have hw' := hw.2
      rw [SimpleGraph.Walk.darts_cons, List.forall_mem_cons] at hw'
      have hbc' : IsHexSide R m b.val c.val := hw'.1
      have ih := dist_le_railK_mul_walkCost_add_mod hm w hw'.2
      rw [walkCost_cons, walkCost_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
        show (w.length + 1 + 1) % 2 = w.length % 2 by omega]
      refine (dist_triangle a.val c.val d.val).trans
        ((add_le_add (hab'.dist_le_railK_mul hbc' hm) ih).trans_eq ?_)
      rw [← add_assoc, ← mul_add, add_assoc, Subtype.dist_eq, Subtype.dist_eq]
termination_by structural w

theorem dist_le_railK_mul_walkCost_add (hm : 0 < m) (w : (sideGraph S).Walk a b)
    (hw : ∀ e ∈ w.darts, IsHexSide R m e.fst.val e.snd.val) :
    dist a.val b.val ≤ railK * walkCost dist w + 1 / (m : ℝ) := by
  refine (dist_le_railK_mul_walkCost_add_mod hm w hw).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)))
  exact_mod_cast (show w.length % 2 ≤ 1 by omega)

theorem IsHexSide.dist_le_of_mem_segment (h : IsHexSide R m x y) (hm : 0 < m)
    (hp : p ∈ segment ℝ x y) (hq : q ∈ segment ℝ x y) : dist p q ≤ 1 / (m : ℝ) := by
  have hx := dist_triangle p x q
  have hy := dist_triangle p y q
  rw [dist_comm p x] at hx
  rw [dist_comm y q] at hy
  linarith only [hx, hy, dist_add_dist_of_mem_segment hp, dist_add_dist_of_mem_segment hq,
    h.dist_eq hm]

theorem dist_le_of_hexSubwalk (hm : 0 < m) (w : (sideGraph S).Walk a b)
    (hw : ∀ e ∈ w.darts, IsHexSide R m e.fst.val e.snd.val)
    (hp : dist p a.val ≤ 1 / (m : ℝ)) (hq : dist b.val q ≤ 1 / (m : ℝ))
    (hs : walkCost dist w ≤ s) : dist p q ≤ railK * s + 3 / (m : ℝ) := by
  have h := dist_le_railK_mul_walkCost_add hm w hw
  have hk : 0 ≤ railK := by unfold railK; positivity
  calc
    dist p q ≤ 1 / (m : ℝ) + (railK * s + 1 / m) + 1 / m :=
      (dist_triangle4 p a.val b.val q).trans (add_le_add (add_le_add hp
        (h.trans (add_le_add (mul_le_mul_of_nonneg_left hs hk) le_rfl))) hq)
    _ = _ := by ring

def HasHexSidesOn (R : ODERootData) (m : ℕ) (w : (sideGraph S).Walk a b) (s t : ℝ) : Prop :=
  ∀ e ∈ w.darts, ∀ ⦃r⦄, r ∈ Icc s t →
    walkPoint w r ∈ segment ℝ e.fst.val e.snd.val → IsHexSide R m e.fst.val e.snd.val

namespace HasHexSidesOn

variable {hab : (sideGraph S).Adj a b} {w : (sideGraph S).Walk b c}

theorem of_edges (h : ∀ ⦃u v : S⦄, (sideGraph S).Adj u v → ∀ ⦃r⦄, r ∈ Icc s t →
    walkPoint w r ∈ segment ℝ u.val v.val → IsHexSide R m u.val v.val) :
    HasHexSidesOn R m w s t :=
  fun e _ _ hr => h e.adj hr

theorem first (h : HasHexSidesOn R m (.cons hab w) s t)
    (hs : 0 ≤ s) (hst : s ≤ t) (hle : s ≤ dist a b) : IsHexSide R m a.val b.val :=
  h ⟨(a, b), hab⟩ (by simp) (left_mem_Icc.mpr hst) (walkPoint_cons_mem_segment hab w hs hle)

theorem tail (h : HasHexSidesOn R m (.cons hab w) s t) {u : ℝ} (hu : 0 ≤ u)
    (hs : s ≤ u + dist a b) : HasHexSidesOn R m w u (t - dist a b) := by
  intro e he r hr hseg
  apply h e (List.mem_cons_of_mem _ he) (r := r + dist a b)
    ⟨hs.trans (add_le_add hr.1 le_rfl), le_sub_iff_add_le.mp hr.2⟩
  rwa [walkPoint_cons_of_ge hab w (le_add_of_nonneg_left (hu.trans hr.1)), add_sub_cancel_right]

theorem exists_prefix {w : (sideGraph S).Walk a b} (h : HasHexSidesOn R m w 0 t)
    (hm : 0 < m) (ht : 0 ≤ t) :
    ∃ (u : S) (v : (sideGraph S).Walk a u) (z : (sideGraph S).Walk u b),
      w = v.append z ∧
      (∀ e ∈ v.darts, IsHexSide R m e.fst.val e.snd.val) ∧
      walkCost dist v + dist u.val (walkPoint w t) = min t (walkCost dist w) ∧
      dist u.val (walkPoint w t) ≤ 1 / (m : ℝ) := by
  induction w generalizing t with
  | @nil a =>
    exact ⟨a, .nil, .nil, rfl, by simp, by simp [min_eq_right ht], by simp⟩
  | @cons a b c hab w ih =>
    have he := h.first le_rfl ht dist_nonneg
    rcases lt_or_ge t (dist a b) with hlt | hle
    · refine ⟨a, .nil, .cons hab w, rfl, by simp, ?_, ?_⟩
      · rw [walkCost_cons, min_eq_left (hlt.le.trans (le_add_of_nonneg_right
          (walkCost_dist_nonneg w)))]
        simpa using dist_walkPoint_cons_of_le hab w le_rfl ht hlt.le
      · exact he.dist_le_of_mem_segment hm (left_mem_segment ..)
          (walkPoint_cons_mem_segment hab w ht hlt.le)
    · obtain ⟨u, v, z, hz, hv, hc, hd⟩ := ih (h.tail le_rfl (by simp)) (sub_nonneg.mpr hle)
      rw [walkPoint_cons_of_ge hab w hle]
      refine ⟨u, .cons hab v, z, by rw [hz]; rfl, ?_, ?_, hd⟩
      · rw [SimpleGraph.Walk.darts_cons, List.forall_mem_cons]
        exact ⟨he, hv⟩
      · rw [walkCost_cons, walkCost_cons, add_assoc, hc, add_min, add_sub_cancel]

theorem dist_le {w : (sideGraph S).Walk a b} (h : HasHexSidesOn R m w s t)
    (hm : 0 < m) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (walkPoint w s) (walkPoint w t) ≤ railK * (t - s) + 3 / (m : ℝ) := by
  induction w generalizing s t with
  | nil =>
    rw [walkPoint_nil, walkPoint_nil, dist_self]
    exact add_nonneg (mul_nonneg (by unfold railK; positivity) (sub_nonneg.mpr hst))
      (by positivity)
  | @cons a b c hab w ih =>
    rcases lt_or_ge s (dist a b) with hlt | hle
    · have he := h.first hs hst hlt.le
      have hp := walkPoint_cons_mem_segment hab w hs hlt.le
      rcases le_total t (dist a b) with ht | ht
      · have hq := walkPoint_cons_mem_segment hab w (hs.trans hst) ht
        refine (he.dist_le_of_mem_segment hm hp hq).trans ?_
        exact le_add_of_nonneg_of_le (mul_nonneg (by unfold railK; positivity) (sub_nonneg.mpr hst))
          (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m))
      · obtain ⟨u, v, _, _, hv, hc, hd⟩ :=
          (h.tail le_rfl (by simpa using hlt.le)).exists_prefix hm (sub_nonneg.mpr ht)
        rw [walkPoint_cons_of_ge hab w ht]
        refine dist_le_of_hexSubwalk hm v hv
          (he.dist_le_of_mem_segment hm hp (right_mem_segment ..)) hd ?_
        exact (le_add_of_nonneg_right dist_nonneg).trans
          (hc.trans_le ((min_le_left ..).trans (sub_le_sub_left hlt.le t)))
    · rw [walkPoint_cons_of_ge hab w hle, walkPoint_cons_of_ge hab w (hle.trans hst)]
      have htail := h.tail (sub_nonneg.mpr hle) (sub_add_cancel s (dist a b)).ge
      simpa only [sub_sub_sub_cancel_right] using
        ih htail (sub_nonneg.mpr hle) (sub_le_sub_right hst (dist a b))

end HasHexSidesOn

end DelaunayStretch.LowerBound.TwoWingChain
