module

public import DelaunayChains.ChainReduction.RigidMotion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort

@[expose] public noncomputable section

namespace DelaunayChains
open AffineMap Set

variable {S : Finset Pt} {u v : S} {n : ℕ} {U : ℝ}

namespace ChainReduction

structure SiteOrder (u v : S) (n : ℕ) where
  ne : u ≠ v
  t : Fin (n + 2) ↪o ℝ
  range_t : range t = Icc 0 1 ∩ lineMap u.val v.val ⁻¹' (S : Set Pt)

theorem exists_siteOrder (huv : u ≠ v) : ∃ n, Nonempty (SiteOrder u v n) := by
  have hi := lineMap_injective ℝ (Subtype.coe_ne_coe.mpr huv)
  have hf : (Icc (0 : ℝ) 1 ∩ lineMap u.val v.val ⁻¹' (S : Set Pt)).Finite :=
    (S.finite_toSet.preimage hi.injOn).inter_of_right _
  have hc : 1 < hf.toFinset.card :=
    Finset.one_lt_card.mpr ⟨0, by simp, 1, by simp, zero_ne_one⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hc
  exact ⟨n, ⟨⟨huv, hf.toFinset.orderEmbOfFin hn,
    (hf.toFinset.range_orderEmbOfFin hn).trans hf.coe_toFinset⟩⟩⟩

namespace SiteOrder

variable (P : SiteOrder u v n)

theorem t_mem (i) :
    P.t i ∈ Icc (0 : ℝ) 1 ∧ lineMap u.val v.val (P.t i) ∈ S := by
  have h : P.t i ∈ range P.t := mem_range_self i
  rw [P.range_t] at h
  exact h

@[simp] theorem t_zero : P.t 0 = 0 := by
  obtain ⟨i, hi⟩ : (0 : ℝ) ∈ range P.t := by rw [P.range_t]; simp
  exact ((P.t.monotone (Fin.zero_le i)).trans hi.le).antisymm (P.t_mem 0).1.1

@[simp] theorem t_last : P.t (Fin.last (n + 1)) = 1 := by
  obtain ⟨i, hi⟩ : (1 : ℝ) ∈ range P.t := by rw [P.range_t]; simp
  exact (P.t_mem _).1.2.antisymm (hi.ge.trans (P.t.monotone (Fin.le_last i)))

def site (i : Fin (n + 2)) : S := ⟨lineMap u.val v.val (P.t i), (P.t_mem i).2⟩

theorem site_val (i) : (P.site i).val = lineMap u.val v.val (P.t i) := rfl

@[simp] theorem site_zero : P.site 0 = u := by
  apply Subtype.ext
  rw [site_val, t_zero, lineMap_apply_zero]

@[simp] theorem site_last : P.site (Fin.last (n + 1)) = v := by
  apply Subtype.ext
  rw [site_val, t_last, lineMap_apply_one]

theorem site_injective : Function.Injective P.site := by
  intro i j h
  exact P.t.injective (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr P.ne)
    (congrArg Subtype.val h))

theorem range_site :
    range (fun i => (P.site i).val) = segment ℝ u.val v.val ∩ (S : Set Pt) := by
  simp only [site_val, range_comp', P.range_t, image_inter_preimage, segment_eq_image_lineMap]

theorem disjoint_openSegment (i : Fin (n + 1)) :
    Disjoint (openSegment ℝ (P.site i.castSucc).val (P.site i.succ).val) (S : Set Pt) := by
  rw [site_val, site_val, ← image_openSegment,
    openSegment_eq_Ioo (P.t.strictMono i.castSucc_lt_succ)]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, ha, rfl⟩ hs
  have h : a ∈ range P.t := by
    rw [P.range_t]
    exact ⟨⟨(P.t_mem _).1.1.trans ha.1.le, ha.2.le.trans (P.t_mem _).1.2⟩, hs⟩
  obtain ⟨j, rfl⟩ := h
  rcases j.succ_le_or_le_castSucc i with hj | hj
  · exact ha.2.not_ge (P.t.monotone hj)
  · exact ha.1.not_ge (P.t.monotone hj)

theorem dist_add_dist {i j k : Fin (n + 2)} (hij : i ≤ j) (hjk : j ≤ k) :
    dist (P.site i) (P.site j) + dist (P.site j) (P.site k) = dist (P.site i) (P.site k) := by
  have h : (P.site j).val ∈ segment ℝ (P.site i).val (P.site k).val := by
    simp only [site_val]
    rw [← image_segment, segment_eq_Icc (P.t.monotone (hij.trans hjk))]
    exact mem_image_of_mem _ ⟨P.t.monotone hij, P.t.monotone hjk⟩
  exact dist_add_dist_of_mem_segment h

theorem sum_sub (f : S → ℝ) :
    ∑ i : Fin (n + 1), (f (P.site i.succ) - f (P.site i.castSucc)) = f v - f u := by
  have hall : Finset.Iic (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr (Fin.le_last i)
  have h := Fin.sum_Iic_sub (Fin.last n) (fun i => f (P.site i))
  rwa [hall, Fin.succ_last, site_last, site_zero] at h

theorem sum_dist :
    ∑ i : Fin (n + 1), dist (P.site i.castSucc) (P.site i.succ) = dist u v := by
  have step (i : Fin (n + 1)) : dist (P.site i.castSucc) (P.site i.succ) =
      dist u (P.site i.succ) - dist u (P.site i.castSucc) := by
    have h := P.dist_add_dist (Fin.zero_le _) i.castSucc_lt_succ.le
    rw [site_zero] at h
    exact eq_sub_of_add_eq' h
  simp_rw [step]
  rw [P.sum_sub (dist u), dist_self, sub_zero]

variable (D : DelaunayTriangulation S)

theorem d_D_le_sum :
    d_D D u v ≤ ∑ i : Fin (n + 1), d_D D (P.site i.castSucc) (P.site i.succ) := by
  have h := P.sum_sub (d_D D u)
  rw [d_D_self, sub_zero] at h
  rw [← h]
  exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mpr (d_D_triangle D u _ _)

theorem d_D_le_of_consecutive (h : ∀ i : Fin (n + 1),
    d_D D (P.site i.castSucc) (P.site i.succ) ≤ U * dist (P.site i.castSucc) (P.site i.succ)) :
    d_D D u v ≤ U * dist u v := by
  refine (P.d_D_le_sum D).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [← Finset.mul_sum, P.sum_dist]

end SiteOrder
end ChainReduction

theorem DelaunayTriangulation.d_D_le_of_chainInequality (D : DelaunayTriangulation S)
    (hU : ChainInequality U) (u v : S) : d_D D u v ≤ U * dist u v := by
  by_cases huv : u = v
  · subst v
    rw [d_D_self, dist_self, mul_zero]
  obtain ⟨n, ⟨P⟩⟩ := ChainReduction.exists_siteOrder huv
  exact P.d_D_le_of_consecutive D fun i =>
    D.d_D_le_of_no_intervening_site hU (P.disjoint_openSegment i)

theorem ChainInequality.delaunayUpperBound (hU : ChainInequality U) : DelaunayUpperBound U :=
  fun _ D => D.d_D_le_of_chainInequality hU

end DelaunayChains
