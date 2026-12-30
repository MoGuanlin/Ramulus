module

public import DelaunayStretch.LowerBound.RailCenterIndex
public import DelaunayStretch.LowerBound.RailSamples
public import Mathlib.Order.SetAccumulate
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public noncomputable section

namespace DelaunayStretch
open Set

namespace PathArgument

variable {s t : Set Pt} {p a b : Pt}

theorem exists_liftOn_convex (hs : Convex ℝ s) (hp : p ∉ s) (ha : a ∈ s)
    {r : ℝ} (hr : Circle.exp r = direction p a) :
    ∃ θ : Pt → ℝ, ContinuousOn θ s ∧ EqOn (Circle.exp ∘ θ) (direction p) s ∧ θ a = r := by
  classical
  have := hs.contractibleSpace ⟨a, ha⟩
  have := hs.locallyPathConnectedSpace
  let d : C(s, Circle) := ⟨fun q => direction p q,
    continuous_direction continuous_const continuous_subtypeVal
      (fun q => ne_of_mem_of_not_mem q.property hp)⟩
  obtain ⟨φ, hφ, he⟩ :=
    (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts d ⟨a, ha⟩ r hr).exists
  let θ : Pt → ℝ := fun q => if hq : q ∈ s then φ ⟨q, hq⟩ else 0
  have hθ (q : Pt) (hq : q ∈ s) : θ q = φ ⟨q, hq⟩ := dite_eq_left hq
  refine ⟨θ, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, (hθ a ha).trans hφ⟩
  · rw [domRestrict_eq_iff.mpr hθ]
    exact φ.continuous
  · intro q hq
    rw [Function.comp_apply, hθ q hq]
    exact congrFun he ⟨q, hq⟩

theorem extend_liftOn_convex (hs : IsClosed s) (ht : IsClosed t) (hc : Convex ℝ t)
    (hp : p ∉ t) (hconn : IsConnected (s ∩ t)) {θ : Pt → ℝ}
    (hθ : ContinuousOn θ s) (he : EqOn (Circle.exp ∘ θ) (direction p) s) :
    ∃ ψ : Pt → ℝ, ContinuousOn ψ (s ∪ t) ∧ EqOn (Circle.exp ∘ ψ) (direction p) (s ∪ t) ∧
      EqOn ψ θ s := by
  classical
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨φ, hφ, hf, hstart⟩ := exists_liftOn_convex hc hp ha.2 (he ha.1)
  have hagree : EqOn θ φ (s ∩ t) :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hconn.isPreconnected
      (hθ.mono inter_subset_left) (hφ.mono inter_subset_right)
      ((he.mono inter_subset_left).trans (hf.mono inter_subset_right).symm) ha hstart.symm
  have h₁ := s.piecewise_eqOn θ φ
  have h₂ : EqOn (s.piecewise θ φ) φ t := by
    rw [eqOn_piecewise, inter_comm]
    exact ⟨hagree, eqOn_refl _ _⟩
  exact ⟨_, (hθ.congr h₁).union_of_isClosed (hφ.congr h₂) hs ht,
    (h₁.comp_left.trans he).union (h₂.comp_left.trans hf), h₁⟩

private theorem accumulate_fin_succ {m : ℕ} (A : Fin (m + 1) → Set Pt) (k : Fin m) :
    accumulate A k.succ = accumulate A k.castSucc ∪ A k.succ := by
  refine Subset.antisymm ?_ (union_subset (monotone_accumulate k.castSucc_lt_succ.le)
    subset_accumulate)
  intro q hq
  obtain ⟨i, hi, hq⟩ := mem_accumulate.mp hq
  rcases hi.lt_or_eq with h | rfl
  · exact Or.inl (mem_accumulate.mpr ⟨i, Fin.le_castSucc_iff.mpr h, hq⟩)
  · exact Or.inr hq

theorem exists_liftOn_iUnion {m : ℕ} (A : Fin (m + 1) → Set Pt)
    (h₀ : (A 0).Nonempty) (hs : ∀ i, IsClosed (A i)) (hc : ∀ i, Convex ℝ (A i))
    (hconn : ∀ k : Fin m, IsConnected (accumulate A k.castSucc ∩ A k.succ))
    (hp : p ∉ ⋃ i, A i) :
    ∃ θ : Pt → ℝ, ContinuousOn θ (⋃ i, A i) ∧ EqOn (Circle.exp ∘ θ) (direction p) (⋃ i, A i) := by
  have hmiss (i) : p ∉ A i := fun h => hp (mem_iUnion.mpr ⟨i, h⟩)
  have liftPrefix (i : Fin (m + 1)) :
      ∃ θ : Pt → ℝ, ContinuousOn θ (accumulate A i) ∧
        EqOn (Circle.exp ∘ θ) (direction p) (accumulate A i) := by
    induction i using Fin.induction with
    | zero =>
      rw [show accumulate A 0 = A 0 from accumulate_bot A]
      obtain ⟨a, ha⟩ := h₀
      obtain ⟨θ, hθ, he, _⟩ := exists_liftOn_convex (hc 0) (hmiss 0) ha (Circle.exp_arg _)
      exact ⟨θ, hθ, he⟩
    | succ k ih =>
      rw [accumulate_fin_succ]
      obtain ⟨θ, hθ, he⟩ := ih
      have hclosed : IsClosed (accumulate A k.castSucc) :=
        isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hs i
      obtain ⟨ψ, hψ, hf, _⟩ :=
        extend_liftOn_convex hclosed (hs _) (hc _) (hmiss _) (hconn k) hθ he
      exact ⟨ψ, hψ, hf⟩
  have hlast : accumulate A (Fin.last m) = ⋃ i, A i :=
    Subset.antisymm (accumulate_subset_iUnion _) (iUnion_subset fun i =>
      subset_accumulate.trans (monotone_accumulate i.le_last))
  rw [← hlast]
  exact liftPrefix _

theorem change_eq_of_liftOn (γ : Path a b) (hp : p ∉ s) (hγ : range γ ⊆ s)
    {θ : Pt → ℝ} (hθ : ContinuousOn θ s) (he : EqOn (Circle.exp ∘ θ) (direction p) s) :
    change γ p = θ b - θ a := by
  have h (u) := hγ (mem_range_self u)
  rw [change_eq_of_lift γ (fun h => hp (hγ h)) (hθ.comp_continuous γ.continuous h)
    (fun u => he (h u)), Function.comp_apply, Function.comp_apply, γ.target, γ.source]

end PathArgument

namespace LowerBound.TwoWingChain
open Ladder Side PathArgument

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {i j : Fin (wingCount R n + wingCount R n + 1)} {p : Pt}

include hn

theorem powerCell_inter_railCurve (i : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).powerCell i ∩ railCurve C n = ⋃ s, arc C n i s := by
  let Q := twoWingChain C n
  refine Subset.antisymm ?_ (iUnion_subset fun s => subset_inter (arc_subset_powerCell C i s)
    ((arc_subset_fullRail C i s).trans (fullRail_subset_railCurve C n s)))
  rintro p ⟨hi, hΓ⟩
  rw [← circle_inter_railCurve C hn]
  have hd : p ∈ (Q.disk i).closedDisk \ (Q.disk i).openDisk :=
    ⟨Q.powerCell_subset_closedDisk i hi,
      (disjoint_openDisk_railCurve C hn i).notMem_of_mem_right hΓ⟩
  exact ⟨Metric.closedBall_sdiff_ball.subset hd, hΓ⟩

theorem mem_powerCell_inter_iff_of_gap (hij : i.succ < j.castSucc) :
    p ∈ (twoWingChain C n).powerCell i ∩ (twoWingChain C n).powerCell j ↔
      ∃ s, p = (twoWingChain C n).pos (tag i.succ s) ∧
        p = (twoWingChain C n).pos (tag j.castSucc s) := by
  let Q := twoWingChain C n
  constructor
  · rintro ⟨hi, hj⟩
    have hΓ := nonadjacentOverlap_subset_railCurve C hn
      (Q.mem_nonadjacentOverlap_iff.mpr ⟨i, j, hij, hi, hj⟩)
    obtain ⟨s, hs⟩ := mem_iUnion.mp ((powerCell_inter_railCurve C hn i).subset ⟨hi, hΓ⟩)
    obtain ⟨t, ht⟩ := mem_iUnion.mp ((powerCell_inter_railCurve C hn j).subset ⟨hj, hΓ⟩)
    have hlt := Fin.succ_le_castSucc_iff.mp hij.le
    have opposite {u v : Fin (wingCount R n + wingCount R n + 1)}
        (hu : p ∈ arc C n u upper) (hv : p ∈ arc C n v lower) : u = v := by
      rcases (opposite_arc_eq_iff C hn hu hv).mp rfl with h | h <;> exact h.1.trans h.2.1.symm
    have hst : s = t := by
      cases s <;> cases t
      · rfl
      · exact (hlt.ne (opposite hs ht)).elim
      · exact (hlt.ne' (opposite ht hs)).elim
      · rfl
    subst t
    obtain ⟨he, hf, _⟩ := shared_arc C hlt hs ht
    exact ⟨s, he, hf⟩
  · rintro ⟨s, he, hf⟩
    exact ⟨he.symm ▸ arc_subset_powerCell C i s (exit_mem_arc C i s),
      hf.symm ▸ arc_subset_powerCell C j s (entrance_mem_arc C j s)⟩

theorem accumulate_powerCell_inter_eq_gate (k : Fin (wingCount R n + wingCount R n)) :
    accumulate (twoWingChain C n).powerCell k.castSucc ∩ (twoWingChain C n).powerCell k.succ =
      (twoWingChain C n).G k.castSucc.succ := by
  let Q := twoWingChain C n
  refine Subset.antisymm ?_ ((powerCell_inter_eq_gate C k).symm.subset.trans
    (inter_subset_inter_left _ subset_accumulate))
  rintro p ⟨hp, hj⟩
  obtain ⟨i, hi, hpi⟩ := mem_accumulate.mp hp
  rcases hi.lt_or_eq with hlt | rfl
  · have hgap : i.succ < k.succ.castSucc := by
      rw [Fin.castSucc_succ, Fin.succ_lt_succ_iff]
      exact hlt
    obtain ⟨s, _, he⟩ := (mem_powerCell_inter_iff_of_gap C hn hgap).mp ⟨hpi, hj⟩
    exact Q.mem_G_iff_endpoint_or_openGate.mpr (Or.inl ⟨s, he⟩)
  · exact Q.powerCell_inter_subset_gate k ⟨hpi, hj⟩

theorem exists_liftOn_diskUnion (hp : p ∉ (twoWingChain C n).diskUnion) :
    ∃ θ : Pt → ℝ, ContinuousOn θ (twoWingChain C n).diskUnion ∧
      EqOn (Circle.exp ∘ θ) (direction p) (twoWingChain C n).diskUnion := by
  let Q := twoWingChain C n
  rw [Q.diskUnion_eq_iUnion_powerCell] at hp ⊢
  refine exists_liftOn_iUnion Q.powerCell ((Q.interior_powerCell_nonempty 0).mono interior_subset)
    Q.isClosed_powerCell Q.convex_powerCell (fun k => ?_) hp
  rw [accumulate_powerCell_inter_eq_gate C hn]
  exact ⟨⟨_, Q.contact_mem_G _⟩, (convex_segment _ _).isPreconnected⟩

theorem index_eq_zero_of_range_subset_diskUnion {a : Pt} (γ : Path a a)
    (hγ : range γ ⊆ (twoWingChain C n).diskUnion) (hp : p ∉ (twoWingChain C n).diskUnion) :
    index γ p = 0 := by
  obtain ⟨θ, hθ, he⟩ := exists_liftOn_diskUnion C hn hp
  rw [index_eq_iff, change_eq_of_liftOn γ hp hγ hθ he, sub_self, Int.cast_zero, zero_mul]

theorem index_railLoop_of_notMem_diskUnion (hp : p ∉ (twoWingChain C n).diskUnion) :
    index (railLoop C hn) p = 0 :=
  index_eq_zero_of_range_subset_diskUnion C hn _
    ((range_railLoop C hn).subset.trans (railCurve_subset_diskUnion C n)) hp

theorem sum_relativeIndex_of_notMem_diskUnion (hb : p ∈ pathBox R)
    (hf : p ∉ excursionSet C hn) (hp : p ∉ (twoWingChain C n).diskUnion) :
    ∑ i, relativeIndex C hn p i = -1 := by
  rw [sum_relativeIndex_eq_railLoop_index_sub_one C hn hb hf,
    index_railLoop_of_notMem_diskUnion C hn hp, zero_sub]

end LowerBound.TwoWingChain
end DelaunayStretch
