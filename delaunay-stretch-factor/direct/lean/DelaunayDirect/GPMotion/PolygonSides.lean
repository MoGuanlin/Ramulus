module

public import DelaunayDirect.GPMotion.ContactFaces
public import DelaunayDirect.GPMotion.ForcedGraph
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open Filter
open scoped Topology

namespace LiftPlane

variable {S : Set Pt} {L M : LiftPlane} {a b : Pt}

def tilt (L : LiftPlane) (f : StrongDual ℝ Pt) (a : Pt) (t : ℝ) : LiftPlane :=
  ⟨L.c + (t / 2) • (InnerProductSpace.toDual ℝ Pt).symm f, L.a - t * f a⟩

theorem eval_tilt (L : LiftPlane) (f : StrongDual ℝ Pt) (a : Pt) (t : ℝ) (x : Pt) :
    (L.tilt f a t).eval x = L.eval x + t * (f x - f a) := by
  simp only [tilt, eval, inner_add_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  ring

theorem eventually_tilt_strict (hS : S.Finite) (hL : L.Below S) (f : StrongDual ℝ Pt) (a : Pt) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S \ L.contacts S, (L.tilt f a t).eval x < height x := by
  refine hS.sdiff.eventually_all.mpr fun x hx => ?_
  have hg := (hL x hx.1).lt_of_ne fun he => hx.2 ⟨hx.1, he⟩
  have hc : Continuous (fun t : ℝ => (L.tilt f a t).eval x) := by
    simp only [eval_tilt]
    exact continuous_const.add (continuous_id.mul continuous_const)
  exact (hc.tendsto 0).eventually_lt tendsto_const_nhds (by simpa [eval_tilt] using hg)

theorem IsSide.exists_exposing (h : L.IsSide S a b) :
    ∃ f : StrongDual ℝ Pt, (∀ x ∈ segment ℝ a b, f x = f a) ∧
      ∀ x ∈ L.contacts S \ {a, b}, f x < f a := by
  obtain ⟨f, hf⟩ := h.exposed ⟨a, left_mem_segment ℝ a b⟩
  have ha := hf.subset (left_mem_segment ℝ a b)
  refine ⟨f, fun x hx => ?_, fun x hx => ?_⟩
  · have hm := hf.subset hx
    exact (ha.2 x hm.1).antisymm (hm.2 a ha.1)
  · have hx' : x ∈ L.contactHull S := subset_convexHull ℝ _ hx.1
    refine (ha.2 x hx').lt_of_ne fun he => hx.2 ?_
    have hseg := hf.symm.subset ⟨hx', fun y hy => (ha.2 y hy).trans_eq he.symm⟩
    rw [← convexHull_pair] at hseg
    exact (site_mem_convexHull_iff h.polygon.1 (Set.pair_subset h.left h.right) hx.1.1).mp hseg

theorem IsSide.eventually_two_contacts (h : L.IsSide S a b) (hS : S.Finite) :
    ∃ f : StrongDual ℝ Pt, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (L.tilt f a t).Below S ∧ (L.tilt f a t).contacts S = {a, b} := by
  obtain ⟨f, heq, hlt⟩ := h.exists_exposing
  refine ⟨f, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_tilt_strict hS h.polygon.1 f a).filter_mono nhdsWithin_le_nhds] with t ht hg
  have keep : ({a, b} : Set Pt) ⊆ (L.tilt f a t).contacts S := by
    intro x hx
    have hc := Set.pair_subset h.left h.right hx
    have hseg := subset_convexHull ℝ _ hx
    rw [convexHull_pair] at hseg
    exact ⟨hc.1, by rw [eval_tilt, heq x hseg, sub_self, mul_zero, add_zero, hc.2]⟩
  have gap (x) (hx : x ∈ S) (hne : x ∉ ({a, b} : Set Pt)) :
      (L.tilt f a t).eval x < height x := by
    by_cases hc : x ∈ L.contacts S
    · rw [eval_tilt, hc.2, add_lt_iff_neg_left]
      exact mul_neg_of_pos_of_neg ht (sub_neg.mpr (hlt x ⟨hc, hne⟩))
    exact hg x ⟨hx, hc⟩
  refine ⟨fun x hx => ?_, Set.Subset.antisymm ?_ keep⟩
  · by_cases hmem : x ∈ ({a, b} : Set Pt)
    · exact (keep hmem).2.le
    exact (gap x hx hmem).le
  · exact fun x hx => by_contra fun hn => (gap x hx.1 hn).ne hx.2

theorem IsSide.exists_two_contacts (h : L.IsSide S a b) (hS : S.Finite) :
    ∃ M : LiftPlane, M.Below S ∧ M.contacts S = {a, b} := by
  obtain ⟨f, hf⟩ := h.eventually_two_contacts hS
  obtain ⟨t, ht⟩ := hf.exists
  exact ⟨L.tilt f a t, ht⟩

theorem lowerEnvelope_eq_on_segment {ι : Type*} [Fintype ι] {p : ι → Pt}
    (hM : M.Below (Set.range p)) (hpair : M.contacts (Set.range p) = {a, b}) :
    Set.EqOn (lowerEnvelope p) M.eval (segment ℝ a b) := by
  rw [← convexHull_pair, ← hpair]
  exact fun _ hx => lowerEnvelope_eq_of_mem hM hx

theorem positiveSupport_midpoint {ι : Type*} [Fintype ι] {p : ι → Pt} {i j : ι} {w : ι → ℝ}
    (hp : Function.Injective p) (hij : i ≠ j) (hL : L.Below (Set.range p))
    (hM : M.Below (Set.range p)) (hpair : M.contacts (Set.range p) = {p i, p j})
    (hw : w ∈ feasibleWeights p (midpoint ℝ (p i) (p j)))
    (hrep : ∀ k, 0 < w k → p k ∈ L.contacts (Set.range p)) :
    (positiveSupport w : Set ι) = {i, j} := by
  let A := p '' (positiveSupport w : Set ι)
  have hA : A ⊆ L.contacts (Set.range p) :=
    Set.image_subset_iff.mpr fun k hk => hrep k (mem_positiveSupport.mp hk)
  have hm : midpoint ℝ (p i) (p j) ∈ convexHull ℝ A :=
    mem_convexHull_of_feasibleWeights hw fun k hk => ⟨k, mem_positiveSupport.mpr hk, rfl⟩
  have heL := lowerEnvelope_eq_of_mem hL (convexHull_mono hA hm)
  have heM := lowerEnvelope_eq_on_segment hM hpair (midpoint_mem_segment _ _)
  have hc := (compare_liftCost hL hw).2.mpr hrep
  have hs := (compare_liftCost hM hw).2.mp (heM.symm.trans (heL.trans hc))
  have hA' : A ⊆ M.contacts (Set.range p) :=
    Set.image_subset_iff.mpr fun k hk => hs k (mem_positiveSupport.mp hk)
  have he := inter_contacts_eq_pair_of_midpoint hL hM hA (hp.ne hij) hpair hm
  rw [Set.inter_eq_left.mpr hA'] at he
  apply hp.image_injective
  rwa [Set.image_insert_eq, Set.image_singleton]

theorem isSide_of_midpoint_mem (hL : L ∈ polygonPlanes S) (hM : M.Below S)
    (hab : a ≠ b) (hpair : M.contacts S = {a, b}) (hm : midpoint ℝ a b ∈ L.contactHull S) :
    L.IsSide S a b :=
  isSide_of_common_pair hL hM hab
    (inter_contacts_eq_pair_of_midpoint hL.1 hM (Set.Subset.refl _) hab hpair hm)

theorem exists_isSide_of_two_contacts (hS : S.Finite) (hnc : ¬Collinear ℝ S)
    (hM : M.Below S) (hab : a ≠ b) (hpair : M.contacts S = {a, b}) :
    ∃ L : LiftPlane, L.IsSide S a b := by
  have hm := midpoint_mem_of_two_contacts hpair
  obtain ⟨L, hL, hmL⟩ := exists_polygonPlane hS hnc (convexHull_mono (M.contacts_subset S) hm)
  exact ⟨L, isSide_of_midpoint_mem hL hM hab hpair hmL⟩

end LiftPlane

open LiftPlane

variable {ι : Type*} {p : ι → Pt} {i j : ι} {L : LiftPlane}

theorem exactTie_of_two_contacts (hp : Function.Injective p) (hne : p i ≠ p j)
    (hL : L.Below (Set.range p)) (hpair : L.contacts (Set.range p) = {p i, p j}) :
    ExactTie p i j L.c := by
  obtain ⟨hi, hj⟩ := Set.pair_subset_iff.mp hpair.symm.subset
  refine ⟨fun he => hne (congrArg p he), ((nearest hL hi hj.1).2.mp hj).symm, ?_⟩
  intro k hki hkj
  obtain ⟨hle, hmem⟩ := nearest hL hi (Set.mem_range_self k)
  refine hle.lt_of_ne fun he => ?_
  rcases Set.mem_insert_iff.mp (hpair.subset (hmem.mpr he.symm)) with h | h
  · exact hki (hp h)
  · exact hkj (hp (Set.mem_singleton_iff.mp h))

variable [Finite ι]

theorem LiftPlane.IsSide.forcedGraph_adj (h : L.IsSide (Set.range p) (p i) (p j))
    (hp : Function.Injective p) : (forcedGraph p).Adj i j := by
  obtain ⟨M, hM, hpair⟩ := h.exists_two_contacts (Set.finite_range p)
  exact (forcedGraph_adj_iff hp).mpr ⟨M.c, exactTie_of_two_contacts hp h.ne hM hpair⟩

theorem forcedGraph_adj_iff_isSide (hp : Function.Injective p)
    (hnc : ¬Collinear ℝ (Set.range p)) :
    (forcedGraph p).Adj i j ↔ ∃ L : LiftPlane, L.IsSide (Set.range p) (p i) (p j) := by
  refine ⟨fun hij => ?_, fun ⟨_, h⟩ => h.forcedGraph_adj hp⟩
  obtain ⟨_, ht⟩ := (forcedGraph_adj_iff hp).mp hij
  obtain ⟨hM, hpair⟩ := ht.two_contacts
  exact exists_isSide_of_two_contacts (Set.finite_range p) hnc hM (hp.ne ht.ne) hpair

end DelaunayDirect.GPMotion
