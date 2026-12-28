module

public import DelaunayDirect.Basic
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

open Set

variable {S : Finset Point} {x : Point} {b : S → ℝ}

def feasible (S : Finset Point) (x : Point) : Set (S → ℝ) :=
  {b | (∀ v, 0 ≤ b v) ∧ ∑ v, b v = 1 ∧ ∑ v, b v • (v : Point) = x}

theorem feasible_nonempty_iff :
    (feasible S x).Nonempty ↔ x ∈ convexHull ℝ (S : Set Point) := by
  constructor
  · rintro ⟨b, hb, hs, hx⟩
    exact mem_convexHull_of_exists_fintype b (fun v => (v : Point)) hb hs (fun v => v.2) hx
  · intro hx
    obtain ⟨w, hw, hs, he⟩ := Finset.mem_convexHull'.mp hx
    exact ⟨fun v => w v, fun v => hw v v.2, (S.sum_coe_sort w).trans hs,
      (S.sum_coe_sort fun v => w v • v).trans he⟩

theorem feasible_subset_Icc (S : Finset Point) (x : Point) :
    feasible S x ⊆ Icc (0 : S → ℝ) 1 := by
  rintro b ⟨hb, hs, -⟩
  exact ⟨hb, fun v => (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ v)).trans_eq hs⟩

theorem isClosed_feasible (S : Finset Point) (x : Point) : IsClosed (feasible S x) := by
  rw [feasible, ofPred_and, ofPred_forall, ofPred_and]
  refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter ?_
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_feasible (S : Finset Point) (x : Point) : IsCompact (feasible S x) :=
  isCompact_Icc.of_isClosed_subset (isClosed_feasible S x) (feasible_subset_Icc S x)

def cost (b : S → ℝ) : ℝ := ∑ v, b v * ‖(v : Point)‖ ^ 2

theorem continuous_cost (S : Finset Point) : Continuous (cost (S := S)) := by
  unfold cost
  fun_prop

def positiveSites (b : S → ℝ) : Finset S := Finset.univ.filter fun v => 0 < b v

@[simp] theorem mem_positiveSites {v : S} : v ∈ positiveSites b ↔ 0 < b v := by
  simp [positiveSites]

theorem eq_zero_of_notMem_positiveSites (hb : b ∈ feasible S x) {v : S}
    (hv : v ∉ positiveSites b) : b v = 0 :=
  le_antisymm (not_lt.mp (mt mem_positiveSites.mpr hv)) (hb.1 v)

theorem sum_positiveSites_eq_sum (hb : b ∈ feasible S x) {E : Type*} [AddCommMonoid E]
    (f : S → E) (hf : ∀ v, b v = 0 → f v = 0) :
    ∑ v ∈ positiveSites b, f v = ∑ v, f v :=
  Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
    hf v (eq_zero_of_notMem_positiveSites hb hv)

theorem sum_positiveSites (hb : b ∈ feasible S x) : ∑ v ∈ positiveSites b, b v = 1 :=
  (sum_positiveSites_eq_sum hb b fun _ h => h).trans hb.2.1

theorem positiveSites_nonempty (hb : b ∈ feasible S x) : (positiveSites b).Nonempty := by
  by_contra! he
  simpa [he] using sum_positiveSites hb

theorem barycenter_positiveSites (hb : b ∈ feasible S x) :
    ∑ v ∈ positiveSites b, b v • (v : Point) = x := by
  rw [sum_positiveSites_eq_sum hb _ (fun v h => by rw [h, zero_smul])]
  exact hb.2.2

theorem cost_eq_sum_positiveSites (hb : b ∈ feasible S x) :
    cost b = ∑ v ∈ positiveSites b, b v * ‖(v : Point)‖ ^ 2 :=
  (sum_positiveSites_eq_sum hb _ fun v h => by rw [h, zero_mul]).symm

theorem mem_convexHull_of_positiveSites (hb : b ∈ feasible S x) {t : Set Point}
    (ht : ∀ v ∈ positiveSites b, (v : Point) ∈ t) : x ∈ convexHull ℝ t := by
  rw [← barycenter_positiveSites hb]
  exact (convex_convexHull ℝ t).sum_mem (fun v _ => hb.1 v) (sum_positiveSites hb)
    fun v hv => subset_convexHull ℝ t (ht v hv)

theorem exists_isMinOn (hx : x ∈ convexHull ℝ (S : Set Point)) :
    ∃ b ∈ feasible S x, IsMinOn cost (feasible S x) b :=
  (isCompact_feasible S x).exists_isMinOn (feasible_nonempty_iff.mpr hx)
    (continuous_cost S).continuousOn

def height (S : Finset Point) (x : Point) : ℝ := sInf (cost '' feasible S x)

theorem isLeast_height (hx : x ∈ convexHull ℝ (S : Set Point)) :
    IsLeast (cost '' feasible S x) (height S x) := by
  obtain ⟨b, hb, hmin⟩ := exists_isMinOn hx
  have hl : IsLeast (cost '' feasible S x) (cost b) :=
    ⟨mem_image_of_mem cost hb, forall_mem_image.mpr (isMinOn_iff.mp hmin)⟩
  rwa [height, hl.csInf_eq]

theorem height_le_cost (hb : b ∈ feasible S x) : height S x ≤ cost b :=
  (isLeast_height (feasible_nonempty_iff.mp ⟨b, hb⟩)).2 (mem_image_of_mem cost hb)

def minimizers (S : Finset Point) (x : Point) : Set (S → ℝ) :=
  {b ∈ feasible S x | cost b = height S x}

theorem minimizers_nonempty (hx : x ∈ convexHull ℝ (S : Set Point)) :
    (minimizers S x).Nonempty :=
  (isLeast_height hx).1

theorem mem_minimizers_iff :
    b ∈ minimizers S x ↔ b ∈ feasible S x ∧ IsMinOn cost (feasible S x) b := by
  refine ⟨fun h => ⟨h.1, isMinOn_iff.mpr fun _ hc => h.2.trans_le (height_le_cost hc)⟩, ?_⟩
  rintro ⟨hb, hmin⟩
  obtain ⟨c, hc, he⟩ := minimizers_nonempty (feasible_nonempty_iff.mp ⟨b, hb⟩)
  exact ⟨hb, le_antisymm ((hmin hc).trans_eq he) (height_le_cost hb)⟩

def weights (hx : x ∈ convexHull ℝ (S : Set Point)) : S → ℝ :=
  Function.argminOn (fun b => (positiveSites b).card) (minimizers S x) (minimizers_nonempty hx)

theorem weights_mem_minimizers (hx : x ∈ convexHull ℝ (S : Set Point)) :
    weights hx ∈ minimizers S x :=
  Function.argminOn_mem _ _ _

theorem weights_mem_feasible (hx : x ∈ convexHull ℝ (S : Set Point)) :
    weights hx ∈ feasible S x :=
  (weights_mem_minimizers hx).1

theorem cost_weights (hx : x ∈ convexHull ℝ (S : Set Point)) : cost (weights hx) = height S x :=
  (weights_mem_minimizers hx).2

theorem card_positiveSites_weights_le (hx : x ∈ convexHull ℝ (S : Set Point))
    (hb : b ∈ feasible S x) (hc : cost b ≤ cost (weights hx)) :
    (positiveSites (weights hx)).card ≤ (positiveSites b).card := by
  have hm : b ∈ minimizers S x :=
    ⟨hb, le_antisymm (hc.trans_eq (cost_weights hx)) (height_le_cost hb)⟩
  exact Function.argminOn_le (fun c => (positiveSites c).card) (minimizers S x) hm

theorem cost_weights_lt_of_ssubset (hx : x ∈ convexHull ℝ (S : Set Point))
    (hb : b ∈ feasible S x) (hs : positiveSites b ⊂ positiveSites (weights hx)) :
    cost (weights hx) < cost b :=
  lt_of_not_ge fun hc => (Finset.card_lt_card hs).not_ge (card_positiveSites_weights_le hx hb hc)

end DelaunayDirect.LowerGP.LiftMinimum
